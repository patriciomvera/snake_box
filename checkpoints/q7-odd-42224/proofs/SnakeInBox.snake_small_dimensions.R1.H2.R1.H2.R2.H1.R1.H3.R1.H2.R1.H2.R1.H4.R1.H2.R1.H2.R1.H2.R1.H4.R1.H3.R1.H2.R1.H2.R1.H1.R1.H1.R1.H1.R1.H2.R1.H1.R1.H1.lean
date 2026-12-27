import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2331741 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123159530176596) (lf 286725) (lf 286725)) (lf 129205167038635) (lf 68725718605853) (lf 3391797)) (node (lf 1433759) (lf 9076626847213796245654) (lf 59930430971941) (lf 3424627)) (node (lf 100615985504407) (lf 8412634141899923931268) (lf 1067481769849749676) (lf 102264782405656)) (node (lf 794649) (lf 6510223437) (lf 16980598971) (lf 123157382692916))) (node (node (lf 2483200005) (lf 12819226795) (lf 121510733455517) (lf 3547567)) (node (lf 14161207443) (lf 1531963) (lf 9076870068535266394278) (lf 3473789)) (node (lf 7969822186296669536392) (lf 110514274869385) (lf 1007667) (lf 102265050841116)) (node (lf 55528894275589) (lf 1531274456545771540) (lf 25636585582) (lf 138550679928886))) (node (node (lf 319495) (lf 12282405043) (lf 6510338079) (lf 3490125)) (node (lf 46732801187861) (lf 105015844126878) (lf 136904835899593) (lf 1409031)) (node (lf 120409073868947) (lf 1925327) (lf 16712130791) (lf 1376323)) (node (lf 125906229502117) (lf 188022797254678) (lf 3416479) (lf 14227767363))) (node (node (lf 7379382255801213173892) (lf 101167217918116) (lf 1859683) (lf 3375457)) (node (lf 117108525670533) (lf 46734143692805) (lf 9224444023324234498218) (lf 14228185172)) (node (lf 120956816359564) (lf 13758931085) (lf 1153058410315186392) (lf 13423181896)) (node (lf 101716168335497) (lf 1794139) (lf 3178773) (lf 125357748158536)))) (node (node (node (node (lf 1204357) (lf 138552693194836) (lf 1204357) (lf 1204357)) (lf 1053944579064422562) (lf 68725987057693) (lf 3522869)) (node (lf 14026940553) (lf 101717107974297) (lf 13134568226422339960868) (lf 3375481)) (node (lf 1677910037) (lf 12027628456416746422278) (lf 131407411994799) (lf 10201194520)) (node (lf 2885984291) (lf 1728595) (lf 1711436586065690716) (lf 138550545711156))) (node (node (lf 11074084997) (lf 16040583343) (lf 123709890928797) (lf 3260743)) (node (lf 29138736029715) (lf 11585104749883086422042) (lf 9076870067985174806694) (lf 3383707)) (node (lf 32437539397651) (lf 8560262142083443769540) (lf 1666398938913718322) (lf 10469629980)) (node (lf 99517145063587) (lf 119311307530437) (lf 17249042680) (lf 12482895930))) (node (node (lf 1368199) (lf 12550856883) (lf 122610177917086) (lf 3473749)) (node (lf 99516071190675) (lf 581699) (lf 1049465172316979368) (lf 12214255623)) (node (lf 1946378261) (lf 1053962173398220994) (lf 2039929) (lf 1695912)) (node (lf 161630826807302) (lf 136904298930389) (lf 3383707) (lf 15301640259))) (node (node (lf 95118293082253) (lf 101167217803412) (lf 15504023779) (lf 3195235)) (node (lf 7822230220957683957892) (lf 97926090784102505085681668) (lf 68726792478821) (lf 15301927012)) (node (lf 778271) (lf 8707854109071898083468) (lf 1153058409375531192) (lf 15302230116)) (node (lf 828755251310133384) (lf 6376087579) (lf 3522841) (lf 14227767375)))) (node (node (node (node (lf 1335431) (lf 138553498501216) (lf 1335431) (lf 1335431)) (lf 130303739076749) (lf 68725718491165) (lf 3473719)) (node (lf 1812111379) (lf 136901614297241) (lf 130307497435301) (lf 3506553)) (node (lf 101715094462613) (lf 1646665) (lf 909421) (lf 125354526933016)) (node (lf 6644097059) (lf 679955) (lf 208915598770268) (lf 109963377180726))) (node (node (lf 13221601413) (lf 3959857203) (lf 139103053717709) (lf 3490121)) (node (lf 46732801122323) (lf 1126004372998078634) (lf 66527500738633) (lf 3506559)) (node (lf 10404368998033204142098) (lf 8560262142083443753096) (lf 2023603) (lf 125354795368476)) (node (lf 125906229436579) (lf 990910679573217476) (lf 3187075) (lf 125356808634426))) (node (node (lf 1188963496369373188) (lf 12550824083) (lf 141302345490649) (lf 3408215)) (node (lf 117110136283283) (lf 1630403) (lf 7449960547) (lf 1105987)) (node (lf 6241361941) (lf 7315497029) (lf 25233924200) (lf 1884328)) (node (lf 100617059377319) (lf 136903762026649) (lf 3195149) (lf 16643981379))) (node (node (lf 918828891648401540) (lf 1396146124410372118) (lf 15504007331) (lf 3457381)) (node (lf 30238650343447) (lf 125908377215173) (lf 68726792429645) (lf 16644104312)) (node (lf 14966579355) (lf 778319) (lf 8389615707) (lf 100067638165556)) (node (lf 1044936279962468488) (lf 14832853147) (lf 3178789) (lf 15301640271)))) (node (node (node (node (lf 873787397950718084) (lf 16644882552) (lf 873787397950718084) (lf 873787397950718084)) (lf 129753983303820) (lf 123709890978005) (lf 3391803)) (node (lf 10134659219) (lf 136901614182553) (lf 1044961022799544484) (lf 3375485)) (node (lf 101715094446217) (lf 12101532526851584983048) (lf 893009) (lf 11275567132)) (node (lf 11476983971) (lf 981901281160872082) (lf 140754468946140) (lf 123157516910646))) (node (node (lf 7231862348606289805445) (lf 3691405347) (lf 9298167940976811344076) (lf 3260747)) (node (lf 46730922074117) (lf 105015911309487) (lf 128108608659625) (lf 10469212167)) (node (lf 120407060603027) (lf 1679555) (lf 1859795) (lf 1409192)) (node (lf 99517145063557) (lf 990910679573102740) (lf 3285391) (lf 13422362691))) (node (node (lf 92919001391241) (lf 1387137825643986964) (lf 1013431976714764496) (lf 3178845)) (node (lf 99516071190661) (lf 46734412161093) (lf 15906726115) (lf 1695751)) (node (lf 86321998758028) (lf 14832771277) (lf 141303956185305) (lf 12215222326)) (node (lf 127005875364007) (lf 136903761928345) (lf 3260687) (lf 13422420040))) (node (node (lf 1433745) (lf 105015642742935) (lf 57731139264549) (lf 3457393)) (node (lf 3691241495) (lf 117111747289221) (lf 139104127590605) (lf 11275534360)) (node (lf 253977) (lf 1827023) (lf 1007675) (lf 109963242962996)) (node (lf 96218878664867) (lf 1810525) (lf 3309863) (lf 16643981391))))) (node (node (node (node (node (lf 286739) (lf 125358553464916) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 53332555767885) (lf 3424565)) (node (lf 1695903) (lf 9076653869361651826838) (lf 13134568226422340206660) (lf 3506547)) (node (lf 711652314142883974) (lf 8412670170696942895236) (lf 1135037413930401964) (lf 10201096216)) (node (lf 1297089471254331416) (lf 6510223433) (lf 16846250171) (lf 125356405981236))) (node (node (lf 4630683653) (lf 16040452267) (lf 139103053766813) (lf 3178821)) (node (lf 14161240211) (lf 1414162721943142426) (lf 8781695141208057757862) (lf 3506557)) (node (lf 972878684850667656) (lf 128107132035271) (lf 811091) (lf 10469531676)) (node (lf 1315079680977813508) (lf 1531270608053633044) (lf 25636585566) (lf 12482797626))) (node (node (lf 581639) (lf 12550840499) (lf 6510338079) (lf 3375445)) (node (lf 46732801122309) (lf 105015575691422) (lf 136904835899561) (lf 1409159)) (node (lf 981871590655615122) (lf 1794243) (lf 16712130743) (lf 1597608)) (node (lf 125905692565637) (lf 188021991850006) (lf 3449251) (lf 14228676692))) (node (node (lf 7379454317793297612932) (lf 101167217918100) (lf 7181475939) (lf 3408225)) (node (lf 117110136348821) (lf 55530236715013) (lf 1941613) (lf 15033171975)) (node (lf 1302559) (lf 15906611405) (lf 1153058410315186360) (lf 1695916)) (node (lf 128104447402121) (lf 6376104027) (lf 3277079) (lf 15436677192)))) (node (node (node (node (lf 1335429) (lf 125359358771296) (lf 1335429) (lf 1335429)) (lf 95119232770189) (lf 68725718556749) (lf 3359031)) (node (lf 114358941221000) (lf 136901614297269) (lf 130307766132933) (lf 3408249)) (node (lf 1677893641) (lf 927851487757353094) (lf 131407344681134) (lf 13892780056)) (node (lf 3422855203) (lf 696403) (lf 208915598884972) (lf 102266795671606))) (node (node (lf 13221568645) (lf 1071961176664260774) (lf 139103322218701) (lf 3375433)) (node (lf 46730922074131) (lf 105015911211163) (lf 1908841) (lf 3408255)) (node (lf 50031738724379) (lf 7969930299079227113608) (lf 2056439) (lf 13892812828)) (node (lf 125905424130211) (lf 117112149942421) (lf 17249042656) (lf 13893058618))) (node (node (lf 1630343) (lf 12282388643) (lf 1843297) (lf 3490133)) (node (lf 117108257235091) (lf 680003) (lf 1117020815994978472) (lf 12214919222)) (node (lf 1946378253) (lf 1679437) (lf 25233924200) (lf 14228455508)) (node (lf 96218610196643) (lf 123709622493337) (lf 3178761) (lf 15302418532))) (node (node (lf 95118293049477) (lf 1499191) (lf 15772459235) (lf 3375461)) (node (lf 1237015) (lf 97926681079912863791333380) (lf 8389501029) (lf 1884167)) (node (lf 6375596055) (lf 1695823) (lf 2056315) (lf 1884332)) (node (lf 1044936279962468516) (lf 104576584825608357357961242) (lf 3195163) (lf 14228774996)))) (node (node (node (node (lf 1335443) (lf 15436906596) (lf 1335443) (lf 1335443)) (lf 95119165653132) (lf 105180088500219139439820828) (lf 3506487)) (node (lf 1812127763) (lf 101716973658265) (lf 1062977070778040516) (lf 3539321)) (node (lf 119307280507029) (lf 44535120453701) (lf 909417) (lf 15436283928)) (node (lf 11208532131) (lf 14698586323) (lf 141304224653533) (lf 12214460470))) (node (node (lf 11074183301) (lf 3557187619) (lf 121510330736797) (lf 3162443)) (node (lf 29139004497941) (lf 1126004372998078618) (lf 8121032777) (lf 3539327)) (node (lf 87421711769747) (lf 745539) (lf 2056419) (lf 15436316700)) (node (lf 99517413531813) (lf 990910679573217428) (lf 3195139) (lf 15436562490))) (node (node (lf 92918464454789) (lf 1482805) (lf 141302345474257) (lf 3424599)) (node (lf 86321931657349) (lf 1728707) (lf 7449960491) (lf 1597575)) (node (lf 86322065875085) (lf 7315628109) (lf 25233924200) (lf 16644374648)) (node (lf 127005338443943) (lf 136904298930377) (lf 3162383) (lf 16644595832))) (node (node (lf 148439304486918) (lf 170427993604118) (lf 15772442787) (lf 3539301)) (node (lf 2080579607) (lf 117111478853765) (lf 139104127639781) (lf 16912449543)) (node (lf 12819095703) (lf 909391) (lf 8389615675) (lf 102266661453876)) (node (lf 1044936279962452104) (lf 14967070931) (lf 3309861) (lf 15302516836)))) (node (node (node (node (lf 1089541) (lf 16913318012) (lf 1089541) (lf 1089541)) (lf 1062944631225090188) (lf 139103322218715) (lf 3440955)) (node (lf 10403094675) (lf 833265998702641304) (lf 1062975421309026468) (lf 3391869)) (node (lf 828746454143238280) (lf 12101532530700077023240) (lf 1657385143260479568) (lf 11544002588)) (node (lf 8338730055520019054755) (lf 1744981) (lf 139105000063196) (lf 125356540198966))) (node (node (lf 1105927) (lf 3691405331) (lf 1826911) (lf 3342667)) (node (lf 46732801155093) (lf 105015911309471) (lf 136904835915977) (lf 10470088732)) (node (lf 120409073885339) (lf 1794253) (lf 1859763) (lf 12080971828)) (node (lf 125906229469349) (lf 6376022039) (lf 3293443) (lf 13423370312))) (node (node (lf 110511187435657) (lf 1387137825643986964) (lf 1153045214564942040) (lf 3195229)) (node (lf 117108257235077) (lf 55530505183301) (lf 15906726059) (lf 1105999)) (node (lf 120956816408724) (lf 15906513101) (lf 141303956185273) (lf 12483657786)) (node (lf 6715398561535624495238) (lf 1117015867454554312) (lf 3293455) (lf 13893173320))) (node (node (lf 1695889) (lf 7010591510958326464662) (lf 59930162520133) (lf 3482023)) (node (lf 84022336846697872777953286) (lf 125908377182341) (lf 139104127590573) (lf 11543969816)) (node (lf 794655) (lf 1958095) (lf 8255135803) (lf 12080242740)) (node (lf 102816082665643) (lf 53332555817045) (lf 3195179) (lf 16644694136))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436775508) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 68725987057749) (lf 3473717)) (node (lf 1695919) (lf 9076653868811560468630) (lf 13134568226422340206628) (lf 3539315)) (node (lf 819742003734659206) (lf 8412670172895966150788) (lf 1957999) (lf 13087473688)) (node (lf 1335331) (lf 123709085524113) (lf 16846119099) (lf 15436513332))) (node (node (lf 4630814725) (lf 12819226791) (lf 123709890928845) (lf 3211591)) (node (lf 7748434236364146507923) (lf 1414197357163462698) (lf 9076843046387410583718) (lf 3539325)) (node (lf 972878684850651272) (lf 119310502125705) (lf 811059) (lf 13087506460)) (node (lf 1315106069256880132) (lf 12544200348022960848916) (lf 25636487262) (lf 13087752250))) (node (node (lf 1122439) (lf 12148170915) (lf 778331) (lf 3391829)) (node (lf 83418980732527781374738436) (lf 1597507) (lf 128108474212521) (lf 12080021511)) (node (lf 981886983952621714) (lf 1925315) (lf 16577781943) (lf 13423149128)) (node (lf 125906229436549) (lf 188022797156374) (lf 3514795) (lf 15033172035))) (node (node (lf 147336437276676) (lf 828761849185206420) (lf 6778806307) (lf 3490145)) (node (lf 117110136283269) (lf 55531042086981) (lf 7315742821) (lf 15033491552)) (node (lf 253979) (lf 14832738445) (lf 1153058410315055288) (lf 14228488276)) (node (lf 101716168319113) (lf 6241869907) (lf 3326231) (lf 136352864600136)))) (node (node (node (node (lf 1597573) (lf 15436873824) (lf 1597573) (lf 1597573)) (lf 130303739125925) (lf 51132995575837) (lf 3408183)) (node (lf 1204243) (lf 101717107875993) (lf 130307766132901) (lf 3424633)) (node (lf 1261021641035644936) (lf 8486430125394151096454) (lf 131407076245678) (lf 116558433779736)) (node (lf 6644080675) (lf 6107603027) (lf 208915598884956) (lf 12214362166))) (node (node (lf 10000375941) (lf 1466419) (lf 123709890863261) (lf 3424585)) (node (lf 29139004465171) (lf 138001528610971) (lf 8121032805) (lf 3441023)) (node (lf 50031738707987) (lf 8560262138234951729288) (lf 2023651) (lf 116558702215196)) (node (lf 99517413499043) (lf 119311307415701) (lf 17249009888) (lf 116560715481146))) (node (node (lf 1122313) (lf 12282388627) (lf 6510338141) (lf 3539285)) (node (lf 99516339626131) (lf 811075) (lf 7449976939) (lf 12482723847)) (node (lf 6241361947) (lf 5436448837) (lf 25233924200) (lf 15033761888)) (node (lf 100616656707747) (lf 136903762026697) (lf 3211529) (lf 1884227))) (node (node (lf 112711552966797) (lf 170427993702438) (lf 15369789603) (lf 3391845)) (node (lf 30238247673875) (lf 117111747322053) (lf 7315693645) (lf 1884295)) (node (lf 10671579287) (lf 663631) (lf 1024123) (lf 16644407416)) (node (lf 1044928033423917192) (lf 14832853203) (lf 3277083) (lf 15033172047)))) (node (node (node (node (lf 1597587) (lf 136354743648356) (lf 1597587) (lf 1597587)) (lf 129753983303844) (lf 105181121531399715726983196) (lf 3522871)) (node (lf 3422740499) (lf 136901614280873) (lf 1062977070778040484) (lf 3187075)) (node (lf 119307280507017) (lf 44535120453641) (lf 909393) (lf 136349643374616)) (node (lf 11476967587) (lf 14295916691) (lf 1153060609606910172) (lf 13893025846))) (node (node (lf 13221666949) (lf 3557187603) (lf 139103053717661) (lf 3195211)) (node (lf 46731190542357) (lf 1126004372998013082) (lf 136904835916005) (lf 10200743943)) (node (lf 102815008792731) (lf 12175328519692063703106) (lf 2056403) (lf 136349911810076)) (node (lf 95119098552453) (lf 972894631594852500) (lf 3227907) (lf 136351925076026))) (node (node (lf 92919001325701) (lf 169328347856932) (lf 141302345441489) (lf 3490135)) (node (lf 99516339658901) (lf 1859779) (lf 7181459499) (lf 13422362631)) (node (lf 121506572230805) (lf 100344827939109294114897932) (lf 141303956299993) (lf 16912810108)) (node (lf 127005875314855) (lf 123709622395033) (lf 3211535) (lf 16912449603))) (node (node (lf 1187975) (lf 1396146124410372118) (lf 1876069) (lf 3285391)) (node (lf 3691192343) (lf 125907571875973) (lf 130307900350637) (lf 16912539772)) (node (lf 14966841503) (lf 1712335) (lf 1007723) (lf 12080144436)) (node (lf 1400875) (lf 14698569883) (lf 3211559) (lf 1884239)))) (node (node (node (node (lf 1409359877) (lf 138555109113976) (lf 1409359877) (lf 1409359877)) (lf 129753983254668) (lf 123709890977949) (lf 3522875)) (node (lf 12013707411) (lf 1116994424628641944) (lf 1062977070777794724) (lf 3416479)) (node (lf 972861642219094152) (lf 12101532530700077006856) (lf 1007715) (lf 98966515908636)) (node (lf 1351717) (lf 46734814781461) (lf 140754468831452) (lf 15436529718))) (node (node (lf 73735) (lf 3959840803) (lf 6510338139) (lf 3440973)) (node (lf 29139004465157) (lf 105015844192430) (lf 136904835915945) (lf 1376263)) (node (lf 102815008776339) (lf 1925325) (lf 1728691) (lf 12215189558)) (node (lf 125905424130181) (lf 6375923735) (lf 3326211) (lf 1695811))) (node (node (lf 110512261243017) (lf 169328347742228) (lf 1153045214564942032) (lf 3277149)) (node (lf 117110136316053) (lf 42336097181701) (lf 16846282987) (lf 1695879)) (node (lf 120956816408716) (lf 14832738501) (lf 141303956054201) (lf 1409091)) (node (lf 8486322024707295297670) (lf 1008925627771322520) (lf 3326223) (lf 116561655005256))) (node (node (lf 1302663) (lf 9076653869361651925158) (lf 59930162520101) (lf 3359091)) (node (lf 87421443301523) (lf 8412670172896167502018) (lf 130307497500845) (lf 98966247473176)) (node (lf 237593) (lf 1712209) (lf 16980599019) (lf 13893009460)) (node (lf 102815948431523) (lf 68725987057755) (lf 3309867) (lf 16912449615))))) (node (node (node (node (node (lf 1106053) (lf 136353669906516) (lf 1106053) (lf 1106053)) (lf 1053937981860438178) (lf 53332555767837) (lf 3506485)) (node (lf 927837191354318982) (lf 101717107974313) (lf 13134550210374361710628) (lf 3252619)) (node (lf 1253401) (lf 1630279) (lf 909419) (lf 109961363914776)) (node (lf 2617548835) (lf 1008921229322190992) (lf 2072701) (lf 136351522422836))) (node (node (lf 10000343173) (lf 16040452263) (lf 139103322218709) (lf 3227975)) (node (lf 1220629) (lf 1414197357163462682) (lf 9076870068535266164902) (lf 3359103)) (node (lf 1269787) (lf 128106595147913) (lf 679987) (lf 109961632350236)) (node (lf 95119098552483) (lf 121510599237843) (lf 141304224751841) (lf 109963645616186))) (node (node (lf 1237127) (lf 12148170899) (lf 778271) (lf 3424597)) (node (lf 86321931657363) (lf 565315) (lf 136904835670185) (lf 12080701492)) (node (lf 1286173) (lf 1925339) (lf 136356019617974) (lf 1376335)) (node (lf 1368103) (lf 123709622493385) (lf 3547567) (lf 15033983072))) (node (node (lf 86321394720901) (lf 99517749035156) (lf 13060772240729089523746) (lf 3514795)) (node (lf 7822230218758660702340) (lf 55531042021381) (lf 8389501035) (lf 15301640199)) (node (lf 253975) (lf 15906480269) (lf 1121531562716496056) (lf 15033794656)) (node (lf 128104447385737) (lf 6241869851) (lf 3490073) (lf 138551887888456)))) (node (node (node (node (lf 1204359) (lf 136354475212896) (lf 1204359) (lf 1204359)) (lf 130303739125901) (lf 68725718556701) (lf 3424567)) (node (lf 1543675923) (lf 136901614297257) (lf 128108474179749) (lf 3449251)) (node (lf 84122774184073) (lf 1035941177349128326) (lf 7449976937) (lf 123155503644696)) (node (lf 2886000675) (lf 5704933395) (lf 1711436586065690716) (lf 13087719478))) (node (node (lf 11074117765) (lf 3691421747) (lf 139103322218653) (lf 3457353)) (node (lf 46731190509587) (lf 855786745484361882) (lf 7047258185) (lf 3473791)) (node (lf 10404224882845128286226) (lf 8560262142083443769480) (lf 2023635) (lf 123155772080156)) (node (lf 125905692565667) (lf 121510330671253) (lf 3162371) (lf 123157785346106))) (node (node (lf 40133852209157) (lf 12550824099) (lf 1585320401457348688) (lf 3359063)) (node (lf 117108525670547) (lf 1614019) (lf 7315742763) (lf 12483354682)) (node (lf 51129237069845) (lf 6241755205) (lf 3080313) (lf 15302197348)) (node (lf 127004935774371) (lf 119311307448473) (lf 3227913) (lf 1884355))) (node (node (lf 918820095555379332) (lf 170427993702422) (lf 15772475619) (lf 3424613)) (node (lf 1677910035) (lf 112713432342661) (lf 8389501005) (lf 16643981319)) (node (lf 12819095707) (lf 647239) (lf 8389615723) (lf 16912842876)) (node (lf 8560118005452542083208) (lf 16846135515) (lf 3178785) (lf 15034081376)))) (node (node (node (node (lf 1597603) (lf 138553766936676) (lf 1597603) (lf 1597603)) (lf 1062944631225090188) (lf 105181121531399715726917660) (lf 3359035)) (node (lf 82814444134824463330082835) (lf 136901614280857) (lf 8707908163813707907236) (lf 3219847)) (node (lf 119309428007063) (lf 12101532530700077023300) (lf 893033) (lf 138548666662936)) (node (lf 15235063971) (lf 14698569875) (lf 140754468946156) (lf 116560447045686))) (node (node (lf 13221798021) (lf 3959873587) (lf 139103053652125) (lf 3244363)) (node (lf 29138736029701) (lf 1126002723126591642) (lf 128108608659657) (lf 10201653272)) (node (lf 102814874558611) (lf 1695949) (lf 2056371) (lf 138548935098396)) (node (lf 125905692598437) (lf 990909030104334484) (lf 3252619) (lf 138550948364346))) (node (node (lf 110512261111941) (lf 169328347856916) (lf 9445746397716005191888) (lf 3359067)) (node (lf 117108525703317) (lf 1613893) (lf 16040960235) (lf 13422878792)) (node (lf 121506572230797) (lf 14027432133) (lf 136905775325369) (lf 12081004596)) (node (lf 127005875298467) (lf 136904298930329) (lf 3244303) (lf 16913031292))) (node (node (lf 1302673) (lf 135802102669463) (lf 59930430972003) (lf 3375473)) (node (lf 3691175955) (lf 125908377247941) (lf 139104127639725) (lf 85772107743256)) (node (lf 253981) (lf 1695943) (lf 1007707) (lf 13087703092)) (node (lf 163834346430498) (lf 9224371956933029675162) (lf 3227943) (lf 1884367)))) (node (node (node (lf 2483101701) (lf 11745452199) (lf 139103053766869) (lf 3350935)) (node (lf 10403111059) (lf 1116994424494424216) (lf 9076870068535266394310) (lf 3441021)) (node (lf 972878684850667668) (lf 128106595147973) (lf 1007699) (lf 100066027552796)) (node (lf 55528894275619) (lf 1531274456545771588) (lf 210014909087838) (lf 136351656640566))) (node (node (lf 188423) (lf 3959840787) (lf 794719) (lf 3457357)) (node (lf 46731190509573) (lf 105015844192414) (lf 128108608430249) (lf 1376391)) (node (lf 120409073901723) (lf 1794255) (lf 1126035161941164210) (lf 12483625018)) (node (lf 99517413499013) (lf 188022797254726) (lf 3350935) (lf 1695939))) (node (node (lf 6198790635083801870468) (lf 101716973625493) (lf 1153045214564909264) (lf 3318163)) (node (lf 99516339626117) (lf 55531042054213) (lf 16040943787) (lf 14227767303)) (node (lf 990878240020267148) (lf 15906480325) (lf 136904835801273) (lf 1597612)) (node (lf 101716168335525) (lf 1117015867454455960) (lf 3358995) (lf 123158724870216))) (node (node (lf 1433735) (lf 9076653869361651925142) (lf 55531981545509) (lf 3391859)) (node (lf 100615582834835) (lf 7822338331541218279556) (lf 139104127393965) (lf 100065759117336)) (node (lf 794653) (lf 5436448841) (lf 16980599003) (lf 116560312827956)) (node (lf 129204227498147) (lf 68725718605909) (lf 3375413) (lf 16913129596))))))
set_option maxRecDepth 524288 in
private def p2331741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x243e3d5890e936709242c18201056126c62588550935f111c222887c8bdf17bc0394313889e0c4c1df49ad814e04722f7c5d30d2a17ba4c9c1b7093919d606089928bb315b42c643f18cea176215ac4e304390abe15a8537055d0fbe1f783f1056526ae21f87ae935301a40ac49a781761bda449c38b1126153a4d2c06b036a086a1cec523073a121a24bc1b708d2125a4d1c38b0741238613f827d020223824bec97d0149180e2b68602934312cc3f1499f8a0a16824cec0eb0781266e024804b094d26660538256932f193c344499587160f0a2f0c469093d015e02b85e09327180c12b49898a9e20b44c449918ada17062e0858c921f1b3c04346038c06243c2c6498f834e07f4109498d83fa066a4c5c13702b526264828826930f15b42d1498580d205824c1c6950b5e00124c0c4ad0a9525fe0ea805d03e1173e34385ce9127224c1cf497d82b605641f68365087125ee14a826892f3095c4bbc859074125d62a7868b0d3a1914060895b104d18ee1ef83b8866b18ec19a4973852a159a4b8c24304cd25be2d5856492db08bc138496b886a0eca4b4c41f07ed1a6e21483c7077117062e0869a92cf0ed44b2c53d04cd258e132853d076919c61c582df074619c4241496187b2131c02e832c92bf147c1d0495d845e0952078c0f101da16da4adc5270741256632383a092af073443d495581ea09ba2f4c4eb0b15171e2e385e88bab1754039484585322112495c92b0aa120a607182628b93172407a882892a712ec2b0495180da086a41cc4ff1071253e0ea827c86b30d6c1ac859c929b0e2c2a888930741252e0e082668c6f18dc19a49198afa14cc295891892930f642b3494785be12bc244494585be227a4a1c1b709292506148893f87ae159249ec0bb0745209e413854e9277073413e4939904e154a49bc2f7093518e632e85b9866a16e431c483980da08722f3c6670bcd1656299846b1072165249ac201043524ce48d81bd03de125424c835f00560bfa413c82704ad24c625c81ea925f00fc0208270925b121428e858a9257209c12a491f883e247a494c42707920ee2493c0bb04b9193e354864e924b026c1f88142924712b4275882e924320b42c545e1837a07ba062c005018a16bc34a85e0923f0e4c1db491d88d20bc425b8498923706f417d84989233127c25282270a15245e1c983b08d4f1a9c35485fe89bb137429f491581b60ed2319c2ed076116c62d886330669244e118825492230c3c25f830a921f1a3c34f490d89ae142c11482230561242e1c583c0921302ec12b8527074522fe2bc82a48c9714842d145c38b86096c29085270b1a0e94323c69f0b8b1a3c32345c38c06181c2e185c50d3e192c45f490787aa0472482c5210b19240e47b8087120304d415d82b291ef07ec47b48ff85e2124a47ec137110d18d631a833491f7138c47cc56d0b1523de15c82b091eb16b42cc48f38af20a9a478c1fd056d22e61248135057622e2477c43f0b4523b62e486a70b4523ae0e882b904f5236614c84c711b123a629c83b291cf033413148e590d61a62471c1f1032607ca470c1d1010d237e42c83a291bb150c2b348db83fa085246cc3d90ad1235e0d581ee917b012c45e48d5904e1532469c469092522c62a68827116123460d68266919f0704466c4fb0929232e0d682608b831704345854e91930d7c1ae8594918f07540f748c583660982461c3d7111918a62f186750c5123062b9858c917f0e9428f858c917b159c45dc541061d22e613f852b056522de1788498916b069c0e581ec916707341258280916308bc12c48af803222b616782d1065922ae109821506ce01ba338c6710cf61922141c531050522a60e6824b04f520ae1ba8377065d19b6415866c914f1a7433648a583520982451c24504c122861c983b2860b0cbc19683570609222629c846d11120ed244fc38b0745227634b85ea9137091c44cc0c904c5198e3318644912f13ec2cb48958d2e17ea449c83b0d1522460d987688f871f0c00c488f85320a4c3c3488d8b4e15a2445c6e10fd6021a444c0cb0031221e1ca80a48cdf1a3c33747a58f4a1b3c00c4885852e0a4c3a948838a8212d42b04881852a130c2b4487f887e0f0243ec073066a175434b863490f709f41408173020521e621483b290eb0f2443a4877886a166243ac427076521ce2a084b50ac51996333866490e30f442b346638d3a198a33bc86b0ced21be12380d104c518562e3861490db130c24a486b8d521a9a434c5810a7d1a36347868c90cf11a425c84a090cb10d42cd48638d5a183e347860e90c309040ea827d094a129c23782290a15217e1e0885d8d5a194e347865290b7171c304467d8a52163433e86a90d312166426860690af032c1ca83b290ab103c2c648538cfa14a22eec0e304cd16fe03985bf0bb921460348086909f20cc34f484d8b8a192a425c23104ad212634e869a908f0a44422c3d10ac9182e354860a8b6f001403985b30d2e17522dac0050b6e16d2421c4851083181441fc67b0ce120f6117825690771a743224839883610ac1a44837800a0cd42da86870c6d20d621385949067170c30148318ae6162a417c58b0a9a20b634d882b8d3a1a2a414c60b04dd209e34586018d3a18021a2c3450031209607a83c2888303e422088238782149c137482185e20ec240fc4ad1025) (q (ReplayFast.packedGroup 6 0x10f41f54a3b8af205ac2d14a3982d2168a51bc37306e2167a512c2cb059a1912224c5790886168a1acca2109120b9431a41718eaa1d4c51286f9030205f43a687190b3a16642be857f144e0d641b3845d02ba05c42244a278e92289a51ac0bb146703d445e4a25944a1be2518c74902b60584468806d00d6199c123813904ce0054108857d0b3528be28284a0945b18f43564a2b82fa1c62514c4ed0c6d289e0068017002a199a512c5a7144706043a64a0187a62802510c4e508c6121250fc57d09e6166a50ec54510311ba600686e8943712a43fb49d7801a275a50cc03f007a04324fdc77d13f5285e13e828102e6040e04c8102942b06040be872e94271e5400b800d002a1a02508c86b13c9283e23484b50929267e4cf849e941b0a2c2b34a0b851628261208260940f14cc2be8a05893e1294113850a94070fec2018334940312ec2b349ff8b76189c18449d9801a27624f0c4bb0941275600689d48bfb1fec4f589e08bdb01cc1f885fd0bda07dc09882a893fb10f4221887c93cf00344f349fb802e0054006867e93f3218c2d049f781be033434149db8f56276a4fac0bb04ad26ee1538257024e26ea4f9c44b0b55276e4f589da93e30064473c24711cd27be1c0887c93db00142fe81f693d716642ce857d0afe13fc00649e98a82254a4f3c015002e197a4f2c57911dd278e11b895493c316642ce857d0afe13fc4ea49df90d623ba4eec017002a1a124edc5990b3a15f42bf84ff13b3005c00a87a493af005c00a86788dd3005c37449d5802e005434149d38af2168a4e8c4b508d2126424a89cf86be0bfa0b6c7470e8216da04fc16d013e04124e6c0690425272e29a83b29393202c0cf89c78f8a1fb437185b684e3139c43e41e1838e09c4075811d03c2047a4d6c22f0d121a4c305885b0eee095c07589ac938b09240fe81a7039a066c296828104fa040415c808712d301640f440fd819603fc07e811b11d60164043493383fa0af400b43ef84a20fbc2198137002a160c1594911870a022a45ec22f0eee095c300860c917716141fb488788d614fa430c251049e0d0a106c20f041a00e23ebc233046a16d23e9c36306be0eda3e7c5850e0a0aca3e5c13505760aba029c05301151f1e23286448f870944443413d89d61d3a07ec251072a03f409e80a48e871d0c3dfc24f056d1eee29a83b48f1f14f41db4777845e09ba3afc22f04d91d0e2c283430e0a1c9612882b68947128c29684a68e0b05041a146e9802a1aa2370c2cf076d1b5e0fd81fd0c3e021a2f8c9830b6a17c431b84f103491b4e2a288608d770ddc45e40198dca0062343c6f50d0d1a1635b86848d071bc434146818d961a0233fc6c70cfd1aa637087c28cf71bb433d46798d7619e2334c6e90cd1199e35f86668cbf1b0c32f465b8dae196a34ec57f12d11a5e1bb891086931b741a442d180960b42162c6d105891a5611489328d1f0ddc45d430f86ee0c3a185c37706150c361bb830c8c3f1b7430f430986de0b2418443498da60d2200bc017069100360068348802b00541a440198f8e0062343c7d700311a1638280188d071f4c00c46818f1e006233fc777003119ee3e780188cf31c9400c46698f960062333c7430031197e3af80188cb71eec00c461f8f7e00621a1c34300310b461688018858b0b1400c42d385a6006219cc33900310b3e167801885ab0b5400c45bd8c3e16f22f2c61f0bc901ce32f8072800b197c00245f78d0e17da313c6870c4d119e34b84668c6b1a5c31a45b38d2e16ca32bc6970cb5174634b85d08ba71a542e9463d8d1e18f2316c68f0c59177e34e85de8c331a7430c45d78cce175a32ac6670ca918c633386308bb719ec2ed46418cf619e2317c67b0c5d0fae35483ea812f1aa404b45298d0614a231fc6850a5118f634085288bbf19fc29444678cd2119a1f5c65707d50d5631e83548bb718fc1aa45d78c820d5204bc5df012d01ce2ed80728ba7174c03945bb8bae01ca002c5bb000916f62de80049267135c2854861850e2182470c28d11c103c601f80f0921b003449949038492240a456c37b1219222616a8888860b22b4182459585aa165245ec2d11179125e25c849692d30e4c4b4493589ee24d2488c2d1122123de12488f691d7092447548d1848a23424e1c23704dd03ee01f80fa839301040e44467859a119a175c2c705d50ba616382e880a300f4028430980860c22465c245119522ee16888ba85ff0b3c17f405f808a017a030c04500c10e1e1ba83868207011c0814105808e04120edc04903b5077602481dc87330b4c1cc42fd859e0bf2180c2cf06010c0e16783028a170dec285450d86f61432224c37908910c3e168830e86170b44185430d85a20c32031c04500c524960aa892493730de41ba89b893830e2c07a83c087e30fc40394675881e19d20e9c1d3045516ce2d98004937f014c0f449bd8c321a7435549bb814e056a4dcc4590fdd18862a2853e8c3b188430e49b7854e17fc30bc6a90c2d26d629284848b5f00140d285af0d2a17c2476c43b11d9214e29282588c8b1aa442945fb838e09c215fc1fd05610af62c182b083ff07fc0cd4081857e020415e45eb90d61a22001c6970bd617ec098800303ed1826349868b0c421a74304864512b7256c12b436586c60d9410c40e9801e011c003804501d2046a4acc9590b19) (ReplayFast.packedGroup 6 0x2af258ac5710b192c4e2c6858b06a60ff431b4b118ada183430788490d5a2c3e2c68b0d889a261a351c3d707a21a8c3d64b0b89d61222584c541096a159a583c04d02352c1628e8482908f150c4234aed814e0fe41d94ae984ba095456bc0b70fad2b3e2ea85bb0b661f5c0548256936b26d412a4acb8a860a3c4f9c4c30ac5156e2ad873f0f6625de1478ad292b702ec4bb86a50d3e216c2e2895a92ef02ec482858d13ea147c4bb455b93e61ebc56587a7159e156c5764acf93e61ebc56587a707a6150c5678566919f11a44678493033a0b5c46f825c959700743db873f15d21eb41c58acb0e021b343d18b050ee62b5c47c86a50d3e216c2e2892713ea24f4119823505be0b842d74ad7803a1edc27184eb0eb61ec40db8ad6960b1cfc56486cf06220c2c3d586d30f652ba656789f30f5e0f242a18ae89607067412e4b0185e224741dc819d014e097257dc4c715f52bf62738afc95ff09c443e8afd8ade162a57dc3cd0acd2be6283887c95ef11bc28541ef805600dc0f74af5898606dc0f54209836a01ac10e821309b60822253c4bd094d2bae11482c0958f2b1c3ad4acb8f662bac148854307ae2b2c2b349ab811e03ea351c38b0f5e10144d5856d0b1a1a6434f86a30c9e1714579c66506260e7a576c54314021eca4f9c01d13e52bae00e85aa92930a5c4a44ad981c60eca56bca0f0f652b5620485d8958f06bc0e187a490bf092c2a281d705091abe17f84f906ba198e2cd85330929007656389ab003a198c14c873e8cc71ebc380873f052a0a3c3b9878b045e03d44aa86418c26183c32a86ad15b5173e14080eb10be169228dca0f15ae124a1f5c0dd076500765758ac70f5e00743d383d903021c0200ec01d095e1ec43d9873f0eb6024e27d8aec803b2b545758559158e1ebc36687a30f522b640bd818102fe1c041ec83d10f4e1eb41c1838b05b216ec2ea85cf113a0074049863485b3100c16c8381025f198c1cf40938aee0fec22786610c9e0fac4858093025d00761c583830aea141c2cf86ab0d621abc41d86310c82146c18e83a3003a0142573c57515cd2bc61c583be95df071c0ea878b0c9609b228dc73f05ae0b7c3d8851b09c6264c3ad4aed836e283a514c4e514512bae55d8ae9959a159a573c57710f92b9606a826295c711bc29f4ae1883e0eca48ac2f312292b7e07a89550a4e0f0256ec64f10d62b6e1e0851f11dd2b5e01b82fe95ab1cfc56b8ad495b32b1c4d54ad78e7e0a643808ac703021eba56ac7b315a7150425e856295a315fc20f859892a715041e68952959f0a3c39f4acd8f662b2e25e873e958f2b1c2d389db93b61d6a563cac70f5610ac20d89d909ee1d6a564c4bd0f652b1e2d387ab0b2e16742bf857d08562762562c0bb11792b0e14a81bb098609942988562927f0a5c49f4ac1884e169c2cc4ab3835e070c1a2496384ca258c123824515652afe23484a4957b159c55dc5410f652ae629e83b2956f0edc248859a956b0f3c1da4ab385f60b3a558c63d0d3d25ce2638972843f0a545534199843e0662557c1a104b10afe12782be955b094409b82b2950f255454389c09557030445e41998332081a554c5790f6d2a9e0d98aa584860982484c60110762422551c43b08b5189e313863695430f2c29e8a9f8852035c1d94a9d87622a6e1d98a99806a0c023ddc7bb06ba272a54bc5210b412a561208289050108ee102819a81e7092c12682ce81df03cc07785b6847308e411d85b2952703744b84a9185e21264547c539076919de33b851a8d4320fc350858a8b3f10fc2cf4a8d8382282a545c541094a127c113c22703b52a262418523073d2a1e32a8612950b071432f4a738e66037c5394a838e3e037c3404a0d8a862832540c0cd04cd29fe145824104c929f612382450d0529ee11b89e510c7218c4aa4a79814e0e8a53bc40f13212486490854e94eb10142e04a5f8fda297a539c733019a19ea1c7c38f074529c62f585a294df037c06686a8847b08f423285de94db05941534a6b8c6e11942da4a69824e056a533c06b02c129962a2847103ae1282525c26104d2091c1228a4a94c7091c3424a61899a21f252fc6e30f8a21f252ec18d0c8918e628385a0882718e42094a5b8e5e033406f801894b3102c277858894af0db41b8844e9463091c34048cf88d212dc24a41718e7e05c437c874b0eaa28c4467873f0e7608c405d8826919f12ac256874f0ea211a44678738947f15fc5134a3194621d542ce85990afa15fc51384ff0e7128c63a586f90aa61a4c42d8755087a1cec51f80a7016a1c645188738947f154c345883b0d1221ac35e87470a9215e451f817d0b5a168c225865894ab193c1e14a5388da126a51fc68910d628fa0fbc4d303ed0d66510835909da18d2528c7ff002e003400a86868dd31fac37449dd8afe15f4385800d13b9293e2be857f13f529363eb86369497037c3d249dd8e1615f42bf89dc949308c4153438d871a0e8420bc5b9082d291e06680df0d091f1e51282370f191976133826904820a722d8c2d305aa14fa175c3350b6216f4311823d0f8e0baa1c0c3810806113a2dcc3a1069e0e8a20bc5b90cba105a32cc38d0ba619641c5889f07420d3c20b4a458b6617d2521c2cb058e0e8a520c4fb0b3528fe2bc8a38871b0e341f183a0947b112c2d6443d8176212a1f5c38d07f6))) (q (ReplayFast.packedGroup 6 0x14bc54f4b2d89ee16723e7c43f150d05060a08251002600241a387cf165a0ada5aec52d09292d6e126868296b320645abc1d50a8a2afa5aac0e10d0519de33b85a4937f06d44df4057898a015a5a9c24b049a19fa561c4c509252afe25c8abe90f72d1443d451b88d2127c502833d09ae146a185c04b061527ce12481d1057209f24e7c47105a92206275879b09c6283c0db8758804f130c44089f303762b0c2968027093212541d689ce804f009c0f94b5188e2073c25049578026255a5a7c301076d2cee53f8b3b14e52d3609b815e962713a45894b4b85b60b8c41b4b37887e23bc28f83be82e70a040b9827c95131cc406f8b368b1f163c34f85c50cde2a225a4c395168e14f41324b47835206e41694b4192360bec5a0846b08661084006435d876a0ecc1ae8300968b011c02482809687091c0668264805307ac01481f092af092c4ab493b849624ea5a0c91b01c22cfe29c83b689bb075425084dd04f9167e355859e911b0f4c4464a6392f6098c0d481b914c5229612288a4967b037c59a4b3b816a103c4ac4b3985ae227a59bc669019a1cc259ac1b912f528b62bc89e5046e28b2599c3f90b312cc628284a2965f0ecc1d880d1059d2cb611082069657011402481f09653136c1034b2788762672471c8e303b909d611b827496470a940c485b6962b035c1e783b8960b092c0eb828095df047c01381229337092c16844dd850205cc575432583aa12f42b384dd133609f413d853b008e0c942524acd818202cc386499b897a159c4cd81d504522bdc252804b0649266e0ea84bd094e12844cd830b0a760f6443d44dd897a159c0ea800f09ba129c192c32503e113760ea80a1849a09f4114828101422bdc26e850a94e311a40de81ab05a21292192c3250615275e39589d694d716742cd8559123104be097844e8507150425e856684f70a0c13d49d994e2153a4d6c7fb09e613e44ea49838b0216145284225844208940cd48a38362228a4bac9550e250e5e1cb809b07ed2356179896689d315bc274858a918f0e8c429c523090511e629284790aa120b61c1844e8cdb044c140446388c629aa311c4011629156e1d883b305ae029c429848685d3260c31182e888f720b447c44798cda1212056c7b3015a1cfa0c6c8d504b902b623c80ad00ba12fc0c687ad0182156c23d82568d9f101c4ba418d831a00743da819d0e7e1ecc05684bf02fa1c0402e88af0f160f3c36789ad0a9922be14688c6831b063423dc47b0d9f007425687b48ab708bc3c5828d03aa07c20c6c0ad0622063400e87b50d9a1e8c12a825d046608d405e89830c4612b41cd801d0f6a153434588a7090e12141a882e888f71804345855a815b02b400e87b50f4e12c40c6855b0d261a2c42d88a704aa097424380a7018202cc16b87ad0e02156c345884908f60f2c1dc83f9084e24143db45cd8bee16ea23bc511090502b60d0819f003a1ed43d384b10d9a1e8c3d48477015a16cc0bb85d488ef156c349885b0d9a1e8c12b87d708ed11e60be870088ef1b343d4837d82ee16ea0c6c01d0f6a1b343d1852508ca06341be87a709621534349869110b618c412b8255015a02cc05e847f0b661734028831c86fb1ecc1be84bf0e7d0df63d98525003a1ed436687a30f5212b42a686890d26182c435885b159a095c12a80b3033a1c0439f805d0b7607b42238aee831b00743da84ad06fa11dc3db87b30a4a118400e87b50a9a1a4c42d825704aa029c06080b3033a1eb4380873f0eb606343d383cf097e017419882ed05e611e41d9842708f705fc3d74479897e1eac367853d072a0e4c45789d9039e07fa0c6c4770f6e00743da85250a9a1a4c42d825701821eb40598701014e0e0c3d78427079606341dc44778a3a00743da84790b1611dc23d8b0488f31494352869f10b61a3412a84790a992c16292855b0d261a2c42d88a71092095423e88e495b3067c0d087d70b6602b412b4acd8a4a119412b80ad017a16d20c6c01d0f6a1b343d187a902ee0632564c2550a4a121a0c6c2d7096206342ea4ac5833e16d20c6c5190aa61a2c4538483091214940c681a1127202b42d94a4b81822512472cb050b15156e00e854d0f69078647285a0803b00740f0855b0f1603d439f875b158a1dcc14a81b3149605f4390401d96461eb43d78b2707922b342b3852f0ab61e2c0f087ad0f5e2c9c07a801d0f6e15b41e4873f0f461ea4592877315b2182c13981c7159207ac0d9875a95b3078400e87b70d3216340be83f915b21c82593c55b0f161cfc0f0801d0f6e1e8c3d482950ee62c96117856d01ea255445e860d0c1e02cc42486ad11f216344c385a107c60d4c2668412964706040f04b21833e0952138c4ef04e12bb612b8aed0b192c7e12282470f492c7629383c29637038c43c4b19914e120a55ec0ab017216ca55dc3ff10f92596071896510f127e6290858a83c3078439f4949894a127c0e3850513f21d7a351c0d70771078635187a70e020f640f086a30f4e1c042638abb12911a8e380873f05321a8c55e41e18ee60a642ad878b003a1edc36687a30f522b24117856d1632163447c8353163a17fc12a8257033a029c0f581e10c1e1ab458d4b1d86a615b44358b1b930e168451c83e314c12c6611786990d4a182c42d875f04aa071c0ce81ea962f130c2b346a3803a1a8c3db4abd9592) (q (ReplayFast.packedGroup 6 0x816238824f0a6a166c1f68437002e08143df84e10a120ac409a82c2864722145724213852a2292045c69503fa084c246808b06450cc62a68818842706b4109432781aa09a208cc605106620fc34f892c82230f4c25d83308117167c0458011001623c40fe869506b6214439e859f030a04f4117856d11f21a64352860b10d6216c3bb8a39107a0954047802102d9022e0fe8695043215140eb847110a2161c0318011001623c404583650872005c2c184d7120629942548111064e2442088c011001623c40fe86950b3e075c238806310a2161c045843906ca005c2c189030432135c2a284a90222132c08c874b01761be2265c1fd049e11c40eb819b035a0c8e2cf873a8233167c008800b11e207f434a835b0116093c23881d70336018c42883f9033a1d3c3a5874505be170a088c30b00b62442045c011001623c40fe824f08e2075c0cd81ad0b3e1a5410c85450f96018c1ad801302ba0584073811105720ab404388ad14ca12a408c8281021e022c185411985220464265808b8646022a088c54503ae217c088827c926f15044f0443986ca10e2486c69f0a4a19bc24248b5894212a425d830a904b0e2c412431f863e12a2428c011001623c40fe8695131e0864420875480c71a54246859f00c51a56008800b11e201b45c8890c8b3f073c4c640638022002c47881fd06b625d403187530eaa1d3c09e84ad0aab11ec2a6448d8022002c478859f121a01b42464155902a13ac40e41538b0221da031c24f03fa155403183cd02a614e429a82b1172205540c9821910a212ec34a84a090a3093c03183cd02a614d40fe82b10b3f2e44246c98f0ea10abe4358b9682ab018c1e68153049e07f429a82b11722084a031c1fd049e018c1e481550a6a0ac45c8898f03fa093c03183c902aa14d41588b910a721554157875086b706bc428821a855f07f412782190426064c5c9406392ea155412781fd0022002c478806307a2055429c853505622e4445a8219042621440c983d1172613242d58560845706bc27e893680c7093c4a88975091a0afc0fe82af0022002c478890d026a01b42b5898f0432084c031885106b606740c9808b010e08ac282874d0eaa1d1c3a0873b0e9e1af437c8ad70b3d2e5e2b688ee972b12bc3a7485189ea21422b1c22f12a912365c88555049e07f4008800b11e2158c45a8219042612340c9819709922e5400b843317260ab40ae4b93915a2e4a5cac4d717270c2c2544b9183fa004400588f1049e01b4034801708e61efc2c1816f12060b0c11282290422138245ac1fd0022002c478824f034e263c4e6806d002e11cc3df82251721158e0fe8011001623c42b181a7131e27340368061002e22d43df8b9182de021a2b1c55503fa00442b187cb0572021c4e68193032e0c2c25287508ac725d412789510536158a4bac011001623c42c084350b36210627f84f7002d158e2aa85ab0ac5155612789510a5e14ac0a983c907a2155443b884092a306b42ee485189fa005a420c541101a15042a1843f10361e743c28987045e1acc30a897482a707f4008800b11e2093c0aa8b91002e11cc3df85830a7e054c4c787bb8a821d420abc8ef0f31054e0ab8153076505560fe8011001623c412787bb02aa06bc236822510820bdc00b84f50f7e086c0b78850908311b40d783b1093610cc27a801682ab07f4008800b11e20d7442083b1086605543df8016908307f4005830106be0d8410c47bb83fa004400588f1057e24342c087bb0866029c07183b105ae0d7c17b8951033a069c3aa873b0e8a1d3c2578b0b108209725c8c2ed08660ec25c7c3d906152e3614a8ad286c7165c1b1859897171804424890504ad2e261218262817b02f43eb4b8789f615fc2cd48f18276161443088f0970b0f344104a8384d209841228a8297070bec3c74b81840a1efa5bfc13b02b92df611888269463091451847bf8b061efa0fdc1fb04252dee2c2813b05650af626d82bc80cf019c0b04b138192262a56bc6011092097412a8ad716252de6207838b12b117be0b9827d0336088416041838bde060a5bbc5a10a0e0e325bac1ad037e1a1a4c6c24f08e2069c4c646738c2a19ca517c1c7145d2d2e09d88ba95f314e4249438d94860e3228dc5410a3503f600780fc926700444994027852a009a0a0c00f02810c962a28324847711cc11d49fd86ee0dec25149df880a15b42c689df0d310bae16382ea919f12dc467465986e219621c6c37107191abe1638b4a8143151405043038d5e0c0a4f7c37315f10db61b689ee81df00fc07749af86e226ba07ec28d01f927161b889fc85d30b1c174420980160822499c28d138905b635e816c921b093c499405780ae2432538c4b914e1255e0088956828316140a04b1f851e0a0a192c28f0649129e2a084a68477093c11d4a81848e2a02500c54114012a7e1e58a9e94df038c5374a4781aa291a4f3c76313cd27563fd89d49307160c4c1469784862c7a025c04b0d2d1a3e025868e861f012c187430d80960c323dac01d0f692dce295852d044208a4270491180d224425b8c9550c2a18fa5b7c5bf14052db602a81f2860b0c145b5c0d9037209925b4c3d101b6015414c812496cf080415b405f8112017a5b2c531052a09925b1c2f107692d8627b859696bf138c2c8410580ee0164082812285c70b8c0d08486953f) (ReplayFast.packedGroup 6 0x115a042c06f0ffe020c3f785a70e92021404187ef01361c2c3a4828f052a1e5451a877c813701bc3ff85a70e920a64042cad30fed020e03787ff0e920ddc042808306820cdc1bd843f0fee17841ad84a70a8212f424f87f30f2a0b0c0e784610a6614ec0cc870b0136081c3ed82fd0fd60e0c16f838b025e28b41fc84070f561cac556859b0562187c280805501a608320ccc7f706b61e5407a8198840f12f42a0829910e106663fb835b0f2a1d241bb837b094e071c0f7819904ea1eaa0f7c43f0c81077614788dc81371d2426383d90f7d01ee3a4837706f61a24305807b0ff6026c3d587f706b6129c0e381998f2a01bc19b89830ffe1d24042808305861d7c3be8295043e0774103859a82a30f5c098c5a70ac9026e03d87fb0d12182c3a4837706f61fdc1ad84a7124a1e5203dc1310efa054403d879501361eac3b186890c1608dc13681c704de21ac3a4837706f615e43fb85a312aa0eec38586450526118446285310951026e03d806f0ffe1d2419f808501060cdc4c182430b3606640d9897105860ac415982bf041e026c34a81428333090c19b83410a0201bc19b8983010a020c1a082c3056206643fb82ff0e910776121874906820cdc55381dc80f701bc3ff874906820cdc1438241118a01ec3d589830b36077613081bb0a0101ee3a48287054201ea0a8c1510ec501ee042808305821fdc2a2807a82a304c43be86890c160ddc1bd81510a7608b429882410f2a09b40e38a1a82a304c43be8749036605443f583f90d1620ec13380a71345054603787ff086a1cac213817f0fdd04c6098806f0ffe077439584350ec61d240a8879503de1c2c0bc81810fde26e41e387db09660dac3fb81d510bd0dae34588a70d26216c03787ff0e921ef436c837706d60dec2cd8a4109c61fcc3fb81d50a8a12a4230848506570b8c151c19f159d07be0a887950d2604c403787ff03ba1cac21a87630a92216c344886b0c2e1d2414680d702c201ac0f783cb0fde11242d6887683df01bc3ff8749066e04944e583b900ba290418041dd80de1ffc0be817f0e161fbc1e584271371068e060884a831711dc2d041518d26216c344860b08bd04c63f581310f561a2c41d838b0316030439581a3073e1d8c1fc80a70e9205440b0806b0c3e167c3fb41a383160304395806f066e04c43d589830a921a4c42d876303ba068c3f941dd85ae02ec38580b101861d243de86d906ee0dac1ba82df0fb6017419583d50fde05ec2ea85bb0b661f5c59041a380de1ffc5208897085e16b20c5c38b0d1620ec1d1869310b61a2443587bd0db20dac12b825d0a42062c11a80250b6a28e42dd41318d26216c48982311096008405380c101621cac344861700de1ffc09887ef085e056c09388f282631ef436c836b02f61754591889d0b6615ec0988189054501ee3a4837706f6075413e853b095101be3b181dd0e9201ec3fd81ef0f2a01bc3f984eb06ee0dec10f87ab0ae6162c34c860b13f9001600285f3034501ee03787f309d612b441785210ade15c4472406f8ec62b5c3fd806f0f56117428b807a80df1b5c34588490e9207740dd897111f601ba36bcad70a9e1fea03dcad70ff615cc490406f8e921b74041807b066e087410a802d0dae2a04037445d83de1e542a6868b10921a2430b87bd0db20dac2b9823714da20bc22e858c961f153441786890d1613bc30b8849054e29b42c683e715fd27f63fb84a7124b071c41548e589d607bc3ca87bd0db20dac25689810d121a2c30588a7109209bc472859102ce0d3c43e445d854e0f9c13841dd83ba1df21adc74903aa12f44fe41dd83ba1e540f7c74903de13ac3f987f703aa0bfe25c89fc83df1d241bb837b0fee07544fe84a7095615543fd41dd8ada1d24042833704d624943f78b0f0ff61174588858b0b1a138c27583f90fe61d8c4dc81b7098617841ad855d07a60f2424e81dd03de0bfa588c6990d4a182c42d845f92ba2eb441e445d86ea0de422f845d07ae0f241fc8b9d0e152c3e2c3837506f215242d4845d07f22642492c56d16221d7c0e38baf0ff62494344868b10d621245874baf8e920ddc1bd84a70fed0546053833f06820cdc1fc81511316275a5d6c0210f7a1b641b587770ebe023c0b385b7830e16da492c54d095624925d5c0df02bf01ac0af4ba985ca120a5d3c19d174b0b5c2444ba389de10442c840bd817a09725d0c06b01a605825cfc5810b352e764ad87ea97370fe42ec4b99836207145c8c39505a52b5e2f087f693c3090c414498f81b209a24bac0d51221178625a85e0925b03fc140492593fa1fda488c2410512098a224c5810f561ef436c836b04621124489884b0af20a9c01080911645081e121808501060d0415882b3040e24940ca826691e307044b8486d88122642016c1b5005a087242fc37706f614cc29584a8905708dc1364457884e115a3e5c85b12251efe02e882a8bc30ddc1bd85410bc11a560ae8161026e037c30f4205840a132a1adc46d06b5132e3fb84ca8b8706ac0d385008a13169c21785988997022c3b5443983021c4a1adc1ab10d90816238859f0a82073c25e89fd09420d6c147876f0a8211c412785810a7e1604127820486b7150423881cf097a129425089fd049e004c1ad85810d7614fc5c7887b040b22b410243ed82e627cc043436587a60c2a1adc59f0edd)))) (q (q (ReplayFast.packedGroup 6 0x2eee203817f1775267620382f9051a07542a28bdd087e267414681d50a922ef25f0c0d30cfd26761e7877906162afc3c184b10a961a24327886b13ca23bc3b9851f133a02125efc6890a9d2f760a3840705f22eee2a7869310b626ac34588a70d1221ac32781d50a92151408383db06160e6c55f8bbb087e279436687b10f4e1e8c25888ef0a42147428f882704aa0b8c1e0819f011e03125ddc54503aa21ac1468085022a07a40ce82550a4223ba4d5c28d03aa2eea17cc2f90e9918a6536818285f31cec17c83cf0e96101c2a7817b0d12193c188826b020e10fc578890b061218a404ac9ab01f602544134af1887e2bc25edc36f13fd2f4627f8b9e966f21ac32782c9166d189e01f804313290d3634886650d1221ac327843f11de2cdc449844f0aea15dc184834d0c4d2f1e28d8736961b05fc57140bd817a095217cc2f916dd2b8e4f2872094a305fc39642f9880e2f4417c854f0d1221ac5288b0d132129464f287b6874f1e24157c54f055e1a2217cc24917a22f1c20385450a9e1a24435874b074e1ce406b88fd00c62614528856f0a6a160c2c283b7059e0be40064a51972e1bd21d3c3f9086610841d3899113062b8c5284bd98aa62846508868897a32f442038bd78a9e2f56344886b13ca1cfa5e8c4070a922f425e9cbb10e952f465d883da979f035c5d94bc7880e15245e54b7d8cfe2c165be87a494eb151458249218b5a167228dc56d14e9101e2a2851b04820a2420381d512422a5407f8113173a0992203c51b080e203c5e38bc0979b03741314bcb87360f6a5e4c0c901b21a0a5e3c9750a352f164ef881c880f25d41448241080e098c5e1c54501920364089801903ae2a52203c3d9080e05fc393440787a21d2c1448241080e098a5dfc43f13ca21744854407851215141208b45019203640898a9503ae16c433c856b080e10fc50988ee8a37151428d81d51242203c5df83cf06162afc5e080d70bfb205440785ad0bfa13ac47c82af0d3117f640e81470736083443b85fd0b3a14d42be87d30a012f060bf8734977f248414681d5177b0f6c5ddc05d097e07c2490c28d03aa15145c784bd1241146e28d8752977305fc38e451b8a362dbc3a64bb782fe1cc25b7c17f0e312bce4ef874a8a371d3428d873a94270e2c35586b110761954579451b87a20f643a5816513be1d520b2c74b071610fc3a286bd0e821d1c14883830a3600742bc823113ca1acc35586b10c3a177c33282a5054e1354227816516dd146e2a28249168a284c39c42ad8956146c5ca41d9826a15141248b450ade021c15681d904f9284e2c082490a8a022c2b78bb7018e284a5dbc069011616044c28159084610dc09b83990b622d540064bb5818e034c3434bb3818e034c3544a6993ca1acc30e8a69054d2ec62d6815296970e4c5a548fd849203fc47e4959818215b433a852712b12ebe0b08039086e0bf25d6c54503b20ae414248978b5a225a5cec1a903721a0a5b0c26503720d725adc28703aa090423881a90bdd2d562be8ae293fb11c44fe47bd80261ef2421c0d101ca16c202bc53b03aa015c4214b4193720952599c09113712be6006801715f12cc63be868303ae09f2591c2fb0386126a590c2ef13a923360db88cc962313f427a89d495f300543424af788421fca56bc0d3018e1a0a54cc28d05022bbc3be46a3886a1a8a535c42513a9286e24d84fd09ea275420c89169427034c2d849fd83ae12924f5c4f70dae0054006868491af073446b4887910e1fca02dc05b024926e60bd8b229337016c0434933851a07543fd828080af12e402b430d897a131c1864921894a128c29d827d04522bda48cc1c7060e2cc2481c4a9009612822dec19f0b7923ee0678b5491e7003c003867a91cb108c21b8a1291c3108c21b89d491bb13fc4ea47fb8a76075425280290ff522762718495036e1db242fc4b908d2246c421853e90b310c43fb4851896612b43f0484383aa1fec55f41998736026c0cc484183a2021a3ffc19d12251fee126899a8fef0054006801700311fce17d82f70fdf0d243f5c015002e0b3a3edc015002e003433d47bf814e043208cc11904a91ef60eb887a8f570bcc1dc4795802e196a3bec24b16b51d8e023804904f501ee42c807a8e932004217872c8e57166427b84230dd11c2e27b8a268dbb0b5c36e41db8326076a36ec3f907711b6629c84e309290fb61788af9170901be03783ec811701bc045448d80de123236bc06f10811b4e037885080c701bc031469580de2d02320c06f14d50036037800c802b01bc00a461f80de27aa1f7c06f07dd03f603780fc8c0701bc499401780de005a2f0c06f11c1165603789188af701bc2ca456f80de240a278c06f0da5021e037808689cb210c12a447788d2125222fc2f90771117621a809b04021c6a22bc9bf0d0511262788412877716b45994035876200d41d9437b87620ecc4648a9886f320fc24143778b562b4a1bac4e510f9022604481f0813b0274127868086d712f425a874e86b712f425d87448683180c12a433f8afa15fc4ea43378bfa10ac20d89d50afa2d8217fc4b50a3509d617883b8841b201c39a843510390666404873708661084528409b886a107c21889d6810b0924140407b85be24f2037c06f0ff601ec2a740838966154a037c06f0ffe0dd41bc80830fde169c04287eb0792) (q (ReplayFast.packedGroup 6 0x15b440c854503aa277c47788070d56212447c85d915aa0fe439a80d707721394025830b064207c2272cabf02a909ee0cb813300ce09ec27288fd11d607542a2828d14ea0a04577824d0d52277c343427b82661794475827a8bcb065c2f248fd91d6235e06b828d023d065e0cb84e517811e9621f8adc8b9f07542a284b914e222ba203c471080d13965dc843f00ce04cc146854f0d12193c43588ef0a42147c41384e5078109f6075811e832f019c0998197051a151425d81d50b0e051c3d28a9901d603fc08085cf100e083406b8841176223a429e890315d609f22e7c43f03aa1514146838b0782194c35689e50f6a092403785cf00b21414092890301a6273a3d2c1d50a8a0a342a786890c9e21ac21f88ef13ca147c1e080eb11660a040428aef049a1e9217ac05d05e21314196419797ba065c297806710820bd440c813311ae01741468067100a265c075812291af2064099828d00ce153c345883b100a1f8c16f8997113e139607580a7023d0bd61878133051a019c272805d04fe204c262832d11ae0bd433d44e580ce065c297884109ca2062420c0d712d513960cb854f0d12193c34886650a5620143f1843f0625065e5ee8133051a019c25d88190a9e1a24327886b032e0a3412489f30b0224040438059024603ac21f8ada8977011c024807d00fe1d8c04282c084ff03fc0638120832f10fc5f6413382661d320b2c5210a3a1392099c1330a860a4403385650b5604cc0b28197052209045e641978266019c0b28975141a065c25d8bdc832f04cc0338165032e00742bc829112ea2f7458488ef0d5620ec0bf89750e5a1cc4393838b12220b7c53c41978482150c47e85810026282c0cb827e8c370e4c54e41658266059442385ab0266150c148816510e21cec21f875106b6186c00e85790462279435986b10c3a1994153882d024e05fc1fc871901ae056a30dc06702662dbc2a182910492160443884bb1612035c21a86a3076623a45cf811f07260d7c5c9830104f20af400643f581ae0d420b2c06702660594148854312dd059609985430522019c2b3873b0ea212ec0b28b6e826704cc3a643bb81ae10d44e588f4873325d45e0427f832a14fc15b83f5073104ce3a983bb026603545b74133877604cc3aa851b04fd04ce1dd813304ff09fc3a541338e761af43a087470776029c2a786890d161354435883b02661cfa2f2cbc71009178e349854c877710fc2a7868910d60eec4c3875487772f5c1dd8bb116dd0eee5eb85810a9e1a243278249087e1d44033874b16de242c0758901175a0eec3a2899b02390eee21f854f0d12193c348866506270eec1c5831311251356349885b09a902562f1809489ab212c59989128997161429f4351886a272c2cd432386a20ba213fc0d716dd058e04d872c826716045be85a3089a182208ac63d0c35044e0d381e880cf04544068841022a019c5ee824101f7152419140679082150c579828d022a019c08988b302fe2fcc39940a5818e19ea033c11517ba029408080ff008e03ac42083d107b2150c2a48af3051a045440287e3071610fc1e0864f0ca6198435689e50f6a27cc043882d09960fe4033867a814b2104579811517d62f741468543049a09fc14081d1011a003c1e883d904d6041c586808702c60aec099801d014a15e41c487850f9a1fd440287e304622efc21f89e501f61acc3558a130bca18742ef8a0309aa0a925f5caf3051a21042a188b3022a2faa571c1a903720062420c84115c52f2e0698bca97eb061c4e34be9804203125e5c0c7003123ce0d481b90d5121065f48840917305fc33c48419082045440c4841908204545e588b911d703ac5fa48b995e604541ed827b887e2fb45ee828d01ae2c34475827b0576021c00888f284f70a3458688b904f52fd621f854f17df1a24327886b0b46147c1e04bcb879e2012599c021046215e4344861716660a9a370c2d30dc12c3602c811a908321045e28841022a2f1a420c115103221040758997887e242c4cb854e9083045440c884117960c4408a87cd0fea153c1a683f916192df628f83bb074121065e5811510322bcc08a8bf517de0924125824d15e60174146811b014e034c5be427b8ec6210413d4bf580ba0a3414081cd17de046c5f9c0c717e3034c33d4bef8f0a1b3c3994bed90321ecc2bc89d897d719ec02a811a95c7045440645eb8a9e17ac5714be9822a2f9e4ba8bdc92b3103c4ac4be58b02165a5f1c73507a21cb25eec17f0e650b2616482cb087e0efa5e3c51b10350f1601f804307892f0e2c088f4977717ac2a74b0d8a5623d2579c1150ea1266e022899a9353003c09b89a9010d2676211815a931b0b54203c22912050456203811517862442314c1bf0031101e203854f022a18a44ce8115080e244406e898c933b26740898910933b1a2443582890a8a29d447e8b0c931b05fc5e3872c91fb0a241208b450b02244406480d90b6118a64ba811485f32bcc3aa411585f207542038545133a1e043f687c50dc6153c34486930c2e216c314872f022a1ebc0a4c2310af2212c0a482a6822b0a34042811503d20df40ce80bc8c53101c4ce87810a9e1a2430b86e30fda0be42a48107028e26ac1ed88fd0f5e08c42bc862891fb035c372828d03aa151412488fd00de1d9c4c689bf0031267617c899d17762ee25dec6890a95) (ReplayFast.packedGroup 6 0x30c05884628c830f645c7855f0b0e1b4c0ac868100aa034c035893500721e7447282fd09fe190212dc38b087e05fc38f83d90f221e4c3c686c9033a06dc0da81a70f361a040468159003a15e411889e50d661aac509885b0bbe100c1fd825b0186118a438c04b0f2e002c438804b0f3e1e4c3c686c90b0e002c367854f0e3e1d6426a878b0da6056434081b501a601ac49a88e502c125363b88293118a06cc4c78a3090e31dc4149817f10e124661498243114a098c5b580c90d0121c638f887111ce22d60d481b90d0121c638f88e7150518a6468826910de18a2420c841101920b63978a5b11ce18a4134400b80161d321ddc3f91299086621f882c80c714bc29c860b10d61d7c2d281c70a0a22d2005cb6f00961cf40318755077608641cd800b020e051c5cb86b310b618544b78871003a270c075891892df1af43a0873b045e25ae12a87770ebe20f40c380f717d121062a0896e81f71f542b68a2480c7012c10c83bb0016018c39d817f0e32210429e80fa80c72dbc39e822f01ae10d4031801d0af229a2031c0630e7111762c0853d07260e54351845d0402166c27f89d68d470ac44b582b68ce7279c50f876880c71a8c2c084350b360d7c420839300c613dc1a4406390820fd4031815907260b4c27f84f700190eee339821900160eec5b749f3837e0d124e8c079058523f61dd8734870307bc3bb42f98c16193c43588fc843305fc17c843f04310c4e4f78ae70b410866189871904321cec06a829704d2239c13182450cce06fc39c42198626012c39e874b02f61d4410c86bd0e821d1c4e886610702273c358865517b62bc24e8c64f13fe2bc24e7c5a50b4615dc4f742198d7a1d043a38383132e1acc3588665070220b439c83f907f60dd430a8219133b071c3af437593de12bc1ba8676843315043a7836b08d213ec50f8b870942124c513850b06c208624cbc5a30a3e0b64573498d95ce177a4b5c16f028524ee14b856484471acc4f2421984460862497c76b0116236c33d491981aa0a5c08f48fd8ebe2bc448c85a482b316040638251026e0adc100815902b601b4211801486df0dbc1b98af110ba1692475c251026e2d9c00a48db8b022904211843700d6070c49a800c90e3035443848b3848613ec4a588b30192036433348b3835a236a189c74b0ea6153c21f86730d121a444ec83090c9e19942b5831280e301dc03847a58f4a0cd2457c1b1038a1a0a44ccaa913b1057e069815e90b3107c42c414f829e0e7a005c00b0e9921c614b8b888017002c5b7440597c61cdc20287268f4b05ec2df4559807e0104139400b8e9a002c1e885590ce71d4c15787548ab3002c1e8839b0ea62f4c5eb453b826a056a203c53711e90de647a8a1f0a6a15fc156c7f3076d089e018830080171d342038b8f07b2002c025873d0e961d1420287550ea2150417f874f055a156439d80d504c609a429d853706f2089a2acc7450e9610143aa82ff0e9e0b7c2a082ad070610fc1c5812f07f2190427186770a0a19cc2ac85990a6615ac25488ef038e1acc30a875e8ce7127c2518461038e120c339875e8c9300fc0f7892e86f315641bc462593be1e822afc2ff0f39157606a8b888017002c3a6455785ca224c1a9848889cb04ec4ce4227894a127c0c982268017012c20383d9171e155c2ae855f0e96277c3aa875100161d3c3a28b9509c91796299856b1291101621f840514262e5a272ca0706f30b7c1c5843f0b32165c1fc84e314260e7c47786490a3a0de2005c46915161294005819313a112ee27d8be4880f1d2c3a9839986120c441ed436782c2166c1b38070869b14140e384a28613153c344864f10d62cdc57888ef06de0c242ba8577069a1894201863484f701ac5d741e38ed20b7c3b041978f3e1e5c28d87a082e707140d8866682670d7401b83b4818b00840c380c480cf08cc11a80c48097019c099804b02e62c7c0cb40a584820a3413f80a503cd05ce025824102660a340f1804500aa016413d854503aa178454a817300de03fc0438b5b131909fe02e8055008a037413281a903762e441ae427b8266078c0258241051a226402a828d114a19ea0f1c04b02660a3403380a503c609ec25f84f1115e06a40dc82d084f70a340ea80a504f62b8c0f4427b8a8a075418584f109562a5407583990f4a2ef20f3c0dd024209945b5804703522d1c16783b483c7012c0cbcbe71019029606480ff0241012e033813300962c7c052880c8247036c09240a597ba012c09980670246015402c80a500ba016402a828d0a8612ec58b887101ae235c1ae81e303ce03fc29c853d05a601bc2f740a580ce04cc146804b0a8612ec05280eb0202065c04340a58a860a3445980a5023d048e0338133051a048c06b81248247019c099804b051a150c091810101d609fc13d812501a619ec402893b13be0814160427b8a86065e4f9801d177e2012091c28d04fe150c09088b317e1012e099828d00ce012c407878104f6101c0cb854d024603fc2e784ad1015065e20381d50a8a0a34345883b09ca1cbc4d587df06162afc4058a4b1002048c07f812501b6065c00c44e583aa0a3419081971795101e0ea85450dca0a3402a805909ca03fc0808019010e101c49d44e58a8a29d4140824d00310c86146812484f7012c406419782261d9a025c19702660a34033827b103a))) (q (q (ReplayFast.packedGroup 6 0x5fc0448299040e0f442d58733108a15a406b852f16d2130c1ae4095813e00e402581330736041c04a80c50fa21bbc0cb881c818b0e6c08380c482670e9c3c34095812a1e7a04fc0390016012c04f815707a20a6410382d901121e1406e81e70a6214f458b813304d1079e06e827f03ce0e541844157844a00e406e800b05262e2404f815702fe17ac39a430d852609fc0f3430984ca06ec5b04225813e2ee401c800b013e055e2d6843501ae21dc2ce85370a6a15fc2be87d3073227ea04fc0390016012c0ab809f02fe081c399409f81ae10d4112809f02b5089614c83d101ae047a044c29907a201742638961065e0bb40444157844a055c01c839b020e03140bf88fc844b05fc0ab80390736041c062858717c6083406b83790bf9031611786490a9e209c34486930c162cdc42d875f0eee05fc4ae808f0189055e025879f020e0252097c5d50b762b6405e40958a9e05ec344886b0c9e10fc3c986c902ae147c1e083f1012900e6097800b131e04bc0258797007220243e086df020e065e117817f172e1acc42d861512d504be0058039032e08940bf89df0072065c025800b06120c3414c8737025e00741c080eb0ede1b4c5da811e861b012c312430982fe0c22112c9df04490c261ec8549080a18944ef8299044a04bc1c0876f003a03ac3698bb502362ed402a868704a204dc4be422585321e24109815f11361a1a0cbc0390096065a10cc2bf056e08940b782c2832f065c2208bc4820b223c39a878700b706cc1934039820a016c01c800b0532086417cc28310090b6618686ba843323cc3bf838101ee29441ec8b8f11e61dfc11787e90f821b7c40282ff10061d9410c86b10039096e42d861d137108661ec8587040a05640f186a881130e1c03c88e3011104be117864905f1016e01c800b0532016c109889b02be04bc45c415f81b22cd2097c2991136084c06a8b3d12f606cc32f405b82fe04140058039053204bc1418785001600e414c8283020a08bc32487330612002c01c829905060c3c082804b02be01742638961065e0d5c02d838682bf0a6410c830b0b02161c12d860d10760e040af80eb0da6056416c836e84b70a6410c830b0b02161c3bb875f01d6071c0af86d302b2096c1b7c8e50cb5096e14c825b0c860b6608f80a701a62514334425b887e21ac2d28505094e239433d42198616190412d412f87b22e3c10c812f0f0a12f42ca412f871610fc3bc877b0eea1b143c2838305fe1e0c16c82df095e04bc1fc83fb0b36138c33b85070f490866117864904320c2600e82f9887e0e2c1c089e506de28b407b86b3059a216c30e884b018626e210ccb8f07b20a6421f838101d608643938733070612f417f82f9176e18ac32182df095e251418e80a7160d08661c080f9087e0dbc1c58581045e19245c783d90b0e057c3698159061219841b881e3058a196c334838305b208641fd837486e3130c27d81b711b60c0e181849c8613161c369843f171e0f64305886b0ebe16940e38505094e24bc33d81e381a621c20afc38101ee10fc1b7838b045e19243b0825b0ed2078c184860b133a057a184c75d0bfe190c3358897073e0fe420183fb0b36118c27182fd895e120a12dc2ff0ed5057e21f886b0b4a1414253876a807300e400588f30016041412d8039100e1fa43e086df0b0e1dfc2a7838109aa03ac0bf87ad0e5a1d940ac86d30d522ecc02a811c8073041401c800b05261104470411586120b1c4494039820a00e43c38775061100e6082825b001608bc4cb87f90fa21bbc0bf873507160e0407b80f901d61db41b8881511be057c2ff864305fa0fe420183fb007204543da42fd87420e7c05382df0fca017408e415f80160dc440a838b087e1bbc3e8886b0b4627942ba85770f6a0db40af80390fca0fe416f812e822b15e42318115137100e61b8858702be1b4c0ac868300aa06d4069806b00722f4417e48df81860b9c46f8896937315e45a04997820a11062a78689166e0c262a7868910d609f430585590c9e10fc1848441132d225e0618aae84b7002c12d8897131f1dfc479c293114a226c35488f3131d25be0dc82689243161c36981590cfd23864528bc904d2098c1238b9c912f096c00583db06220c244478787178203544738b9d04d10e661498ae485df0a4c0dd826084b7161c005825b07321b7c3e087e9100e153c26a87ad02fe1cb4369815917661aa402a81b500d6236c01c893510e20bbc27286e890e306d402a827a871f02c41c7439984b60414117800b07b619241cc87f90fa205fc1c080f70e6a0dc440a815f0f6a1ac62bc89e50d4e1acc0d0861d1371057e02e85870da6056434181b500d624d4470815f0276034c59080388d4f244c1b9c6a713c90dc627d892111c215f444b427d86e60dc42d2425b8eca0e643b641058016012c4388299020a1dc43ac88c5036628c406c897a820b012c12d875880b7016c063810484b7012c12d817f0e3d096e025800b10e2096c3cb858704fa23943408205003a15e4118815707161aac35885df0caa1184578879d060e12f42a084a5839e1292472c29900aa034c092427d80160a640ac80c7003a09f45df4641962e130c27d855f836e2d7212dc7970f261e3436483d9171e1e4421f838b02fe1c7c12d855f0f36190400e8579046227943558a131076177c20183fb128a) (ReplayFast.packedGroup 6 0xe7c3a643d9886e0f62233c17b02fa119a266c157094b19642d14417882e257a233c39f101e05ec2a786890c160fec3b3846705531e6415489e30f5d0aa612182a888cf0e7c1fd876708061d32154c72f0dca160404588f5070e296c21182670fee23ac4f941f583ea0aa2066c7190e72022c06680df81be199a231c213052a25ec13181b90366091c32f444384fa0c4a220c241050e098a202c5990b02276a201c241050e23121fdc0c30f020e7e0c0817a873b22945234223873e088a0bdc0c302f6002c38786fd073a1be41bc839f8426291a1cec0c302f6002c37e86f904470a54531417b80161c3c35a87030b5a1c542a7868910d605ec1fc840307f616642b5822282f71c542a7868b1076268c38a854f02f61a2c453883b0d1221ac35a8703014e101438884ad073a28841cf82e5138a273a202c7150dfa1be40dd83db8df21bf41348287022a1bfa02bc46900ae13721ecc4f90b350d5e2c085988447168411185a28187030c1ab415f8c022e2c12b83ff1499030e061815f00160f640c0800b07b202ec2d588110ada1d341ed8799107a17fc419886b0d3e0fc62d0851111f10f6e4bb880c87b31c3c1d3c9df0e2d0e8e41e803912b9030e06183579002002c1ab437381ea0e02061c00b01861c3c05d86e30f8a1fb40af8a1506e61ebc21e8579046217fc30381790c2e21ac42682a70b460fa4406874d0ece0c4c049880b05ca227a1b9c1470ece1cbc2c083870dca0e8c211813b06060dcc2cd43a38e9a160404586e50fee23ac1d181b506890e8e2c0808b0dca1fdc475893500d60d121d0c4c703b90dce035820f0e850c0e2118b7e818706040614223888627ba061c00b06061c0406183731095030e35a87030e12030c058822304b708c412d430380160c0c1bcc17f0ded0c0e00583a10df20c0c1bc43a180161bea1c7c46b09290e1e21b838389fe166a1bcc5810b0e1b4c2cd84ff09ee2be409d815d00d6083c392868486eb16042c386d31482236c21b842311d61a121b8c5810b3613fc27b84e515f1057e005815f0e1a078e0c0880082bf057c00583710e1e1fb43e286e3101e204405d88270ada256c2a7852707fe102c34486930d1621ac42d883b1092097449e88f9004a1f5c0f1863686e3060438a851b0e2d0dbe2a281d510cd057e0af832f80161c54187c181101d057e005815f0e1e200405d854f0d26216c21e87af065e1822156c51f0aea0e320afc00b0a9e1a2c41d815f055a0c3c0c0854f00161c2426a832f0e010c3e005854f061e0d5c36789a70c110c3e005830f06af0604386430f8016153c30480bb02be1a2c41d82ad0d22199452b86f909aa1c042c0830f0df50cbe1fc8bc2861f0c0c47a43099352058403586848607161c3698581086e108c4758af90d0a13dc10089a4855b0b2c16387c1127a1c0a0f1c4cd0b41057e0c086b4811f14d42c28583055900e60108777011e00e2099c2f112ce2e641da409f81b62222025c4bd08e2129201cc5b70ebd002e0058039013e204402587810266057c40741338ada2eec4c385a1088e11142a789910d16212447c8353099a297a025c1330072027c0058303101e078c005803900961e6404f8303101e0a644088801108208bc2b686e30f8a1fb41ec8b8f0fbe0e2c40684bd0a82252423084690cfa18fc294863d10160ffc205885b109a1a7c27482df11be0cd44ae838f0b790c0e40088110ada1b8c3f681070a9e29dc16cc68904ff21ac112ca390305027e01c800b044a1e0404f829301ba18a43b34225813e04ce01c800b0266081c406421582ee04ba0f6c1a70317073c0f641338072203c0258799045e153c34486930c16216c3bb875f01ee03e4413895d00422fd204fc039001604cc04f8299050620320abc51f0b722b9a04fc0391002012c3cc800b101e027c3c0829302ae1ebc10a818b00ba153c344860b1056071c0f842158f32055c3d782370af21b8c3e287ed0a9e1a24345860b10d620ec453882b138627642d0838b01ee071c22285050616177c0c884d1101a072425185f5095618d42d984670b7200842ab41578526055a0c5c4bf1019027e01c880f009600e43cc822f10021b8c3f681070a9e1a24305809e826700e400581330316078e0af8780832f091c064826482bf0a64109815f113600620c5c04b007204cc005818b032e1eba0c5c799045e20041c5857903161cbc060897904ae05344db418b8af21e64117880107160f643ef8b8f0ece078c10a880b05be12bc40684bd0a82252423085df0c8a1aac335818a842b130c27d81b70605078e1ec81e3036a130c14c8b6c832f012c01c8799045e2004099838b07b21f7c37187c50fda065c39780c1155625e412b80f701f210342ff86070c1621343af83a305c2271c57381910c89065e005803902660f643b3815901160dc40f18018826700e4400804b0f32002c407854f0d12182c1ed81330f020a4c0cb80c901b2229400c4197852601745c487af138603ac08d4133807204ca0abc243114a226c5b580188267012c3cc854f0d12182c37187ed020e08bc04fc777104e059c0608182812b0e4c570408989ee080410a40398072002c04f808901ba0a4c04a81330a62098a099c5ab108903160dd8962812b025414982af11c10256149881d087e05fc39b855d1131022601c80950016081c04f830f0096)) (q (ReplayFast.packedGroup 6 0x150425e8b5116862cf432d42eb85be0bac085831c8b1f144c3b586c11402163c3b04523843e1da410f82950a4628043b54523843e1dbc121821f052a15b42918760847f037c08a85bd003a037c14a8115047e1c44409830587ae0a0a11fc57901be0a54129811508960e6c2ed83d7060a0a0c3f1881b0fea1bac3e684eb11f208fc36745db8af2037c14a8253022a112c38b86b50e061c242ed87130d9e280411f87068bb717a438b45bd852a0e6c2de83d3060a280438945bd8486087c14a85bd05061daa2dec3d70e2e1c1c388856d0a4716f40ce852281bf0e6c08a80df0bb6169c3d283d313d21d423d2c5a705fe1d422edc11501be176c08385a70b0e0e6c420817d02e31c6421781708bb7045406f85a70df21a3c39e83d70e9e1d1c3a086bd108a00743dd873b0ea227a43a282df0e72176c38c842f165a16643d28a3e8bb708dc2bc80c102ee212c2ff86050c2e21ac15385a10256052c0a683130a2214542ed47bb822a037c2d383d70f7624ea422c5a710831ce4416c58117ca1e9427b85990836289a3fdc63515491f3e27c89e68f2b005400687948f4b10ac27f859c8ec7106c57c42ff85fe220a202c75705421012372c42f06ad10165f284ff09ee101420d89fa8d1f150c4a0441d846e270c0b6cb710c1e1184356899e819b1c6439c816d019a084c20e84a1969a01b4324448d8e6612343b540df81be1d521adc1790b75037e2b6875106b61af43a0874701be1cec05d8763096a11a4347840b07fe128457e88f90c6e138c507819d0dca2ba23b1c7470e821af409e874f11f21a9442d89f5124e05e411981a1159d128623484b501761a9434f885b0b8a249c0ce8b390931037e08a817d0736037c2b3828b0e7a12842718a0f03821ce2250c469096a15b42a0858b0d32182c43587390b420704282816d0942249400e40df82fa1c643a386bd0ada04f43a7858b0d321a7c305861710d619bc2d0851302f2037c039828b0bf21cf4046816d003a20ac11b8743854a0b9e0c781c882db03344b8408d833a084c2428489011a1194173816c8e4b156436446b1858e0b3424145678a822c242b382ff86ca0bfa1adc7470ada1d4408a844b0d7a1be41ad86b10d9e23e4271813d141e18240ce82910e7a2574372c5ff10d614442d046cf8d3221ac4c386bb82d2060a358c56d0182103c33a88550a4e08cc11a86a50d3e05dc42d85c504ba0e94012816c86b704542b685410a921cec14b835b0c121d3c39d87410d7a037c11f87188d43022c0b0815b00d604dc33f468f8b1a1a9434f885b0b8a097412b819d0a4e126416b83a48cef20ec44f4661804a1f5a32cc56d14b2163457e8179157512362468a7312e206fc33d842d826e056c20ec41d085a19264758583002919064ae8777107a059c01c40df91ce084c1308269048a037a170c1c104d2228c539415f92b6102c05d890905c2212457e815e8acf0f4c26085668c7b10b40b045bd895e099405382ea8a4712bc2de42eb89d60b7c2c5869f0b8a19bc463423f895e13ac16f8855081e1a7c2de85c50cde120c2918465074a02fc0578004825315e41c589810d121a2c30b886b1076229c2d085a3029e141c22282e505ce0bac11f8129054d053e24188c70a4a148c0a782a68c73214c1d246359136084a2c7c2df0ada13ac22284470b1e102c4f74305898e25cc02e85310d1e0c12315c3d7162e14c417741d9930a07640ad4629818e2f82312c2410c4a15140ea828101fe13c43f28b9d097e07aa312c8190fc60f5c1d0460987ae2c222fec1bf035a1a0a2fac3d5023e0494080899a86b71d4c1ad83d70acd17b60538268899314cc2388b6b0b610dae188811506d60c2c2648b590b2b150c1eb8b168993090426488190a8a075414080ff173a24445528b5b179113262a183d703ba2c7c09884ab1026206c2b684c90b7a067453f436b86d604543a9854307ae04c42ca876e86d70dac3a981150bd70f5c2f0cb090ea1132605380d516f21cca1b5c753022a0c441eb8a0d0992282c0ce84ab0ada0dac2dec2df09d61a845854173954a226c0b945b783521a1a02dc73100b61da22caca0b11362dd22b4c1d5097a150c58f8365094e02843fd887a89e312f458f836509e106563aa86670b02065415845298e3206e433c4173837605ca233c7630bc2113602c8124880f15144a742a9895a1da2109c213036606a40dc865e84271ce40df81ad0ccd045608a874d0736030c3c0800b0e1e1d9c109880f0a9e1a2430584071022100c0be82a8880f0454109880f00161c3c2a7868b10921f1437187ed0ada05e44c8858b07fe09c2109c39b018604543c0874d0ece002c3878295042605f441643fb8c1621ac4158a2f0b410f6e26983e90bd90456005839b01860fec0c0811482f715d431c411588ce277c0bd819d0736030c00587170e2a04541ed826707f2101a08ac00b08ce1c544ef87170df205fc37b854f0d1221ac1ce82870dfe04541fc8bc30e0215e422685a288cf14a42b4828b052a119c39e4569801614a42aec2950df114a60c0817b033a002c1308269048a291c1bc451b8276289a268c08b148e25c21cfc76d073e1cd20bdc39b030205ea233c43f0f9e27041d3c85d0c9505ee0bd800b074d0fee0c086fc873f022c4fb417b82f605f4233839f07f61cbc26884dd84260a5459e89f089a3) (ReplayFast.packedGroup 6 0x1bbc3e886a50d3e216c2e289f5124e0cc4012889e866308cc56740ed81da063e2a7868b109215b4344886b0b42102c28788f881db0cc40be83f1003a1f4437787f90f0e1db40d9836b0f6a10743cf823702f20f6c305861701da20ac0c788be87b71a6432c40ed846e15b4305861710d6270c15388bf130e168407683da883b0a1c504436b803a1db43c3833102fa0fc40d9839f12e10ac60458b7b05622ab4100868313aa01ac31e43318ada0fc400e833106ca0daa20bc69910d6103e28985a0881715b42a6868910d61684288882e880b06cc26843098a760c221b5c715020b04143b643318ada007420788550d321a7c0bb860b10d61a3451b85a10a26153419886ef0f0e1c543b685bb0bee0dac3cf84050f6a20ac11b838b0392064433e440583660a4c2cf8bc904d10dae149811506d618921ffc5750aee147c20b43f18eaa15b400e875306cb153c17fc6890d1621ac42483f085c312b4417415f82c2037e0358682803b037c00e84c3022a0e6c0af85a706ca2b2c1ff82e10bca0c4417f864c85c3009c2d3840505c21e121ffc5a7083a1c4c170c31105fd057e0af811501be157c083881b0ad21e8451a82e082bf157c17080bb003a037c2b6815f07fe08bc41e88bd0bfe20cc01f886b01f61a7c51b865887ff130c3ce8469110223e4352885b13ea249c293819d0af5057e170856d0abe041c06f8115074215a43f187f50dd61f340af895b0d56102c1ff85958b4205e44f742e181be045400e855f05c20a543c4878508d215041cd85950c56130c1c580f50eae06dc50784e309ea23e45028699060e2952170c39b0ace1e140be82e10ed518ae3ce8771052a159a2cac1070a860a3c2b4881b0f0a255c2b681bb07162cea2afc01d01be04541cd855f0e2e19dc40d455f8736045406f801d0b2a18ac11784c3089615b433a855f0ace11a414c86b50e121b3c47c86fb09c6250a2afc4c308961fd437587130d9e0f5c14c88f9162e1dac271855e8c570ab43dd862b0c8d16562ca879d0dfe19de14c85668b2b0a3c2ca86478ace1c4a2bdc4950932138c16b88f90c8e24f22b2c4fb0af623321b2c2991185009e2d38295104a009a0f5c6770d5505b62618295037607aa00ec01d1026007408a816d0b4e037c5c68ad30f060a641478711146a1e6a00ec36502da037c08a801d0aca179608a80df0bca10742d387a507a627a4326ca350f3917962d383d70532236414187e2883b169c389841d0e0d15962d383a10d1e15a43f1401d803a0b7c48486ab017612bc4a2864d10b627d429085250b421444338401d822a037c00e8845062204542d380df0616214c2f283d70532159429585088bcb1c4c2a084bd0bca1422429c85d07ae0a6414187f50dd61f3439980c110a521761cd86b50e061c2437b8acd10a7118c3268944908b1bfc3ce8299097a230a00ec5a70d1e15a438987f50dd61f3405d89450c9a216c21e801d0dca2106231873286cb04540b680df06ca10162d384050ef21e1420ec3d313d110162d38295171a20943f14365822a037c42281070b4e21043c28541097a15a42b0877106ca03d41c58405003a15e420e4841822a169c06f8b8d0fea1bac3e6838b10a61e7407a885d003a15e44e188410c1a119441d8945157a02aa42ec5a7171a087c3b54853971a100c3b548458b4e0ab43dd8b8d0e2624fc29888c5047d210611b8b70904b131c44647bb85320a5437e47a5946a1e42393c60b10d609cc2d081c70a0a129a321c0d30cd1176e2b684eb11f21a644358a370d4a1ad438183048b1f15b427588f90d3221ac51b86a50dd61f34182c4630d9d0ab637e878507ae0a64141416d82da037c08a82ad102e1b9c3e487f10f060c1408380bb102615a43cd838d907a20cc34f8658860b037c08a871107ae0a64175c28310250ab606f8115060a041c1758789103615a43d0822f055a08bc431822f0176045422585a10b46141c1c580f512aa2aac306883b071915a61478568855b2a1c08a844b045e02ec07a89551556183441d82ac87430f4c1d042eb860a037c2c7828f05d502ae0bc85d4800b0b7c4a3831d0906231c027846501560012175c4eb0ada23e434c86a50d3e21ac42d862d0cde28dc2d085130a2a05e435882eb0bb602ec493883d0342067c3648ace8bb7193c362877117b620922c7c58f060916f632185250b91163e275856d020e037c08a88f90d321a9434f886b10b618b451b85a1130e144c28a816905d6163c50085690ef21e4411789f48b1f1bac3e68785124e0a8e0d082a2860b037c08a844b060a0a6414787170d6a1c2437e86ff0ada13ac11788f90cea1b3a182c0df022a0c1438b83d70a470a0c40d446390b60852182c4eb0ada037c08a844b11f21a64327886b146e0c1414183d70c4e1bf44ac86ce860b15b427588f90d3221ac51b869f0b8a037c08a844b0e261bac3c283d70d9e103c33a80c10a4e08bc1d2879d05be0e843f1423f8ed60c1437d41e183c223e20b6c23f01be0a5408a852302da05f4409854105060d940258a8908c505b600e857901be0a5408a858f1036150425e84f105061e841b28237071605b44aa458f803a15e406f8295022a13ac0be85e90d321a7c305886b0c5a19bc2d089870a0a144c28a86b10b1e06cc17585bd098e0f4c50081eb0742071c415879c8b7b06cc14a87e30e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x11a41ea8087143e0f6429f8385144e0fcc22c4057817e068c14680af025604a425584b3062606940db81f300ae053602e89a082530a342a6869310b604a4060884b015a1ec402b87b282531534344886b04fa1a2c453883b0c2e052c20187730af216843c285050a2215140ea88670f0604a416f814e82531b14094414b8eae09043b584650bbe2444064865e825702bc0bb81a3003a1ed437787d10eda15e420187870462030412b88190bfe181c2a281d50c2e21ac15385a1029a04ac0a585050a2214544f788670bae0b9440a41a3817e02bc0b481a30e7e17fc300857910d61a2c2d085130a99068e39f82d903461cea16cc289048218d41304169803a1d4a05fc1150896007438a8169017e153c38085790e121ad416c40bf809a11dc05f86f882d3007438a804d022a02bc37b842f02d212ac25686f90a1e0f6c38882b9143e142a0b4c04d015e1bdc08a842f0b02007438a844b0df215340b486890d261bf4435885b0df623dc045830880af151402b455f8a8a157a037c24900dd13862a284e08bdb28d459243ff8ada0ffa2f2c24b0bdd119e146846680af12e402b41e78526079a2efc54516b517162a28b308b73151442f455f897224ca037cb4500dd016e149805a8a1b0a4c47044e184961ef2266c04317b513061248900893b0f3c48a446585262daa1f6c4c107d9108e2118b86845711b4115445781aa18a2025c54100950eee2138858873b15144fe409d849202721b0c24512a1089e1b0822686131bec37b87090d6a060c1848a39014e148412b4169850e0e745c440b1815e02c402640a38b02161c051842f0da629040b4856f130a031c3214169801e1332051c58111ee092425287310856106c27d89d7040211ac15b86a309c2028c310850c8163045400e86f90ea6153434986bd0d1221ac13e868b114e216c2c0844b0e821c6439c8183085e25d45208a3902d21cec3a785210a3a15d42bb85a50162095444b8511033e16d424182e50c6d02f637886d30ade2b5c4c240af815e013400e8115017a02fc22b83a589660a342558581165606943018313148213ec0db842b08361274044800d002a0b3a189c28d0956207c4bf8850834b0a343b5897f0ec105ce3c18785025f11a446640bf8956007438a84ad0e261c4423488cd0df502f61248581003a1be43a984ad09661d443a787450a8a11a429f8389017a1cec060873909f6233a05ec28902e502be02684770abe160400e811508ae153434486930d161a44327886b10b620ec453863104fa05dc05780c104ae14842d085050a22145405f862710b6030412b82330a4e09740bb807306fa17cc09781a5003e02f401283a4817b1f2440980bd13560c743f0412f8d62118a05fc6c10eba1dac09781d50a8a219c3b440af8a9a1a24435827d0d2218c434588a7051a160429d87750d8a1d5c2e985d511ee172c18980a7017e02bc2fa85b300a21de41dd8783148206dc215841b011227ea1ddc46505be120c28c831c8627153434588a710761a2443583bb0b0229043c1859b0d8a1dd413e84e309fe13dc4fd83e1062615ee20682e50c71115e3b688190c061bc4146824903aa1514042806f01fe115a2afc04d0b0200743a9854d0d121a4c345886b10b620ec13e86bd0e821ce41be853b0e76030423180bd04ae1d3c29383a594820fe41d2453b85121fea23bc6f9003a1c5438486b502ee1bec2dd847708061bf228dcba10d01143e12485810dee1c4c1ed8711085e2ab40ea8545115a29c433144d184920a342038732899b001c33444c98ce60f643b444a58e62290438d42b38b0212b438c874f085e0acc1ec8a1f0a3502c60588497846a095a23bc6b50e0603042a686930d16216c41d80bd113d0fc62158762817b02f43308256809b007408a844b01da1bcc3ea87fd103a07ac2a786890d1621ac41d804d017605f4198c3ff02f21292026c0ed03d61e2402687a10de61f543fe801d103a153c344860b02fa0cc405c838d815604241b5c23904dd0cc608a844b02f2153c345883b0d1221ac266404d87e203b40f5801d103a153c34985c704820a1c40d81d50a8a0a04075876f036607a4134804d0f7d07ae07683f103d61e2400e881d0ffa1f5437983310f42153c1b2c6890d26182c42d864086631bcc3fe801d103a206c38b87d5022a112c2a786890d26193c4d5830b16ae205c2318327830605a40b3890a83d70fc407681eb0f421c5c149801d103a1ff4379854f0d121a2c305876f03660c9c39b837d0bee1c5c40d83310f6e15e44158237071607240c885de86631dbc0d982930b3e09a406c80c90d0d07ae38b8293003a20743fe87d50de60e2c2a786890d1621ac41d876f03660c9c39b817703d6168457385ed0b7107ae12082930dea141440d81d50a8a2a5448180ff099103b62b6836501da00743e886ef0ff20dac05d81eb071a1e7a0f5c01d01da0dac40c80bb0eda15b41f881d50a8a0cc447c84e302aa125c43382d70a0a07ac2d04331803a1a64435898702d20cc21b5c01d0ff21bbc076856d07e2045422584770f3e08bc33a86cf11f205541b5881888ef007438a876d01da0fc408a844b051a0dbc47c8155036e20640ea893086df1fe437787d10ada1a6435286cf10d6118c2d08815103214141b7441d897211da1edc71306de1c421b5c4b908d22272198c0bb0ff2) (q (ReplayFast.packedGroup 6 0x161c19840e986b6182c30b814a81a706cc4b8400581d200743cf81150896015c3a987d10dde094c02680f501a604a439a842f029e1ed411b89c3150e183430886130c1e1114223883b114e18bc32a86ad132a1db40578443099a2054276837f095e00120a7c7350b0e090c2c0859b09c622b40a7826703662e740d48137155a0adc1108b28829f1cd407a838b0ff21f4405389f7039e053c25f84a3060e0f0c328865310761ab41ff8b770b45053e3f2830b094612ac25c88150ce216f44a2412982fa015a082c60b10d62a5c4aa40e9803a1d4c201876c81a7007440c40c7801a005c2d840c1899a0efa051c8730c1216aa046c4f10b562e3202bc0c1011a0454225804d003a034c2178129017e041402b80c7029e03a411780a30af2055c09a86b30bfe18744dd40a381461d6a0abc579081d053e08a80c100ae0074225808d017e1534344813590d609f43058559025703640c140c7873203541498247042609a202bc01d022a112c02b808d018202fc36487930a9e031c3c54105803a0454225808d018202fc5ef873f0af21af43a3827e817f041405f4129809a007438a86f90df604a42568713015e1c42094c0c10e02015c37f8237003a1c5402686fb0df21534344868b0c1621ac41589c314761c4c057815f0e21034e39487350d72153c39080c78d1215e413f40c182ce045400e804d011a031c2c0812b085e030425584ad096604a409a85810ed61da43b084c900ba13940a080d30cbe06ac0c540c1809a04ac08a842f02ce053c00e8057011a031c2c0839b0a9a1a24345860b10d6156413e80c1045e1ddc3af80eb0252055c0ac808b1482065416281730cd1055e2a686890c161ddc07c875d0a9a1a24305822f10d609f42ac868b0b0201cc0ab85f9099213940e480a7030e22c2094c73902b2022c5d08666818304a406082430731065602a80d3036a241c13d40c1885e161c39d824301aa0304589816104ce00bc0ca412b822a0074026808d018e1c6438d812b095a1ccc05787308257053c08a801d009a0234063854f0d12182c38c816702561c743af8777045e1c6c2c081a3094a1cc4215841b036e02244eb41a38a9e1a2c39186b90e5205ce07c8157914e055a0b3c08d0dee1be40a78115003a013406386fb06ea1c444c086890d16182c20286fd045e1ddc3af80f902bf229c25687030e121ad40abc0730bf20e2c0e481870322155c4c6414f822a013402b808d0e3e1bfc217875902b2022c28d40c78e2a1cd421780c70ed904d60ac808b14822e8433441298e3a1d5c217892101a61a8206cc1671472148413740c782b2022c56b815e8183160412180d50b360584133815b005e084409a89d106cd0236060808d009a031c39f87a90eb6036405181290ee5031e06380c117be0536305861710d6156413e837d029717dc09740d98e021cfc3ad82930366231413480d90d2d04be11b85790e8620aa063c0c1011a015c3c986ff0a9e1e2c344857910d61684289873d0eb204a44a640c1803a031c05f408d811a031c5dd80c104fa04a428985a10a42209a094c0c100ae01342a6869310b620f43ac878d0d921cf43ce8463015e1e6a063c1770182015c026801d0f3e1bbc3e887f90eda08bc41e837d0baa17fc303860510b617dc305886b109a20fc1c5875f018e144c0ab85a0818f1d4c3fc87d1103207240578187032220541ac85770c7d023602b804d003a05dc05f80c7011a1ab4346854d095a04a409580e981d21d5a094c73b0e7222cc3a7408d809a0234094812b0eae03a43ba854d0d121a2c30588a70ab21e140578783025e168c2d289cf0a3a14445d4412f8a9a1a2430585590eea1114221840d05ca224a095c24305261194553889b114a197a094c9190ee1023613e804d0b021cec35e87410e721754459874f130212b434588a70ea204a40ce808d06b214442bb85a08253090c4b880c901b2199c0fe84710431031e00e804d017e160408a86b50e061bf437c86fb048606cc1338089014e0fc4520859b0e22138c27f8981095a2be4344868b07c221ac41d88a70af6110a05fc7530e2a14343c340af897204ba051c7b5095612b43d9812f0f61015e06380a3017e02bc1468057022a112c026801d020a04a425584b3062606940db88cd03e611a40a64129803a045422580570146031c082804d0a9a1a2434986170c9e21ac42d80bd085e04a42bc8231137504a613e811508961b3419340bd84fa1ae405e8720820b1ed437787f9025103a625584ad02e5031e05180af00ae02fc08a844b003a04145dd827d0296100c3b986c5017b15e411240b1889a021a051c04d00ae02f41298115003a02fc05780b10b020a34225839b074a153434486930d16193c435885b107609f4074842f098204ac04580a311ee053c2a281d51356076403789bf014e031c4a2865a829f09f437586ed0d76021c3258999130904ae360832681d31604124828d0e36134407487330b3e23dc15d80870a8a07544df828101fe19e205ec115009a02fc02b85810a761d5c38e86c7011615bc2178457130902c62c085870e6a10bc05e876c815f02bc02b8115089602c43a386bd0e7e04a60c186bb0af208c42d189bd14d902c602b80bf0e7625d438c40af80ae02fc026801d022a09242c080b10ea612b425982b30e321afc3a8874f0e8a0aec15c842f0a8a) (ReplayFast.packedGroup 6 0xf2c3788249037205c415d82b9016106e603180cd02d21c54095800b0796109c42b80db0d06180c3b6418b81b61eaa0b5c2fb0315033601580630f0e1c54005844b0ff21bbc3e8881d0ada05ac3cf822f12ba0d042ff88330c0221ac34f80cd0b4223e40bb8623082229820b5c16b00c62074015878702561c54005844b02d206e417884c506de23e43b684e3132506e603181b882d700ac031878702561c54005844b0ff21bbc0b4816b0e6a07d43cf895d0c0203320fac00b08520f2c06b83b911d22a8454f828d11ae119c09280ff04f2015402c868300de17940d581d3844e05820b5c063103a15b401587870ff21bbc3e881d30f3e08bc4ae83410bfe20cc20084110c1621ac34f8777130e168447c816b14c1074e0e9816900c607ce1858b5883a7018c40e802b0f0e1fe437787d1102a074c3cf822f12ba0d042ff883308021044305886b0d3e1ddc4c384e902d621f20e9c06302d206e640e802b0f0e1c54005844b02aa0dbc47c418b81b60ee20b8c3cb08ce14bc1d9416980c61d4a01bc037059d04ae03180e78006201a066c60d0d5604aa031c02b00c603340b4817101ce0a6410384c303ba002c46187850f3a206c0b3860b0ebe08fc0e38af481cf05c40b4802b00c6033439d800b03161cf43a88541110612d423485a70eaa15b40b389490c1621ac185875f01ce16820d2c4d7141d062e00582910bd5061e29a85830b0a05ce3f983b082e3061c0318169001603340b88299040e206c098c5a7084e20940b9813082e300ac031816902e2061c00580cd03161d5439e85a7084e1ce441687b50af2068c053883d08b623b42ff41a3884e169c04a8929139623243858834832b169c21383568317002c42385a70ea9061e0318169030e081c409802b00c605a40b8800b030e081c225858e830f1d3c015806302e2002c22587470d7a1d0409e817591f20c14352417182e2002a0b9c52f0a560dea0b8c2ad0e7505a6031801d019a1d2c14c82f882bf0074402415780061dfa066c3d70015018e01586f902be1c5c0b4802b0dfa1be40ab815f0e221c5c38984bd003a1c342a085610b4e1c3c21f80cd0dfe1c2438186b502e202540b989cb0766018c2ff82150dee1bec1c389eb06a105ce21a837882e3007438680a7107a17fc43589e502fe1c0437b82050145057e0ab86f90dfa0074386856d02be1c4426181dd0dfe059c305886b0ebe168438981c70a0a15044334167845e15b42ff869912ba2bb447c819d0db1057e37e815702ce057c2ed4167819a1be20abc6f90dfa055c38b81670e2205a638980af0df5059e35a87030e12007438683c90e1e059c37f838101ee05a438089e50d4e1acc0d0825a82d3007438683c90e1e0f340bf86f706161c4c02580a3086a0dc437d4167879a0c2c2a1828f12ae1c4c25e81d5094e0284014868482af007438683c90e1e1be40ab815f8dfa1c2438186b50dfe0e045cb80f90d66216c30a83a282af161c00e870d07920a3c1bb871282a3138c5cf40a3819e0384342402b8056028c4428714825317f413341098dae166a073c505038e24da062c98b0866108432440a3852e1572015c0e7000600ac403800b079603743788753018a002c1e580dd0de2055c3a9402b81ce0424015800b07a2037409486f50eaa2d240af81508057002c06e858707a200ac051875102bf2c5c0dd8b64805700ac1e880dd040e1bb40abcb4902a304940a7c05d00aa0d72015c0dd07a21d44500802b04c504a60a8852f10e900ae29e83b506ba00ac09241098006039c00583d705f21d2a073c0030e1a1c5437c80e705061c4a073c6f907921c3c1118378819b2c7c38940bb81ca034434240b98a862872026c1b90b6d00b621685fc8007015c02680bb000605f40a74003809a007401680570f6a1bbc3fc843d0af208c42ff817d02f2185c43588bf054e16842d183e90156141c001404d805a020402b87750ef61b143b98579009a153c344868b0f0a182c43585a102fa14140a7873b021202ac4e18abd0ee215140ea88670f060e2c11e404d810202e2016c081009a015c094802d022a053c05380bb0e3a10bc350875680d315140ea8284805b04a4040804d00ae041c1cd8115003a1cd40b4876d085e1604045802d019a01a434140cd84a204dc55682b704420804161815d085a05d4036839713a901a60da806b0112087427f830313a900b621786f10b0215bc016806902ba058409b82ab01ce00cc4e6402d84922dec2c08aad01160ac44d9868311ba00b205cc01d0f0d0206002854f0d12182c0948157029e029c2208725000a015c2a78689019a01340ab8129029e029c2208159017221ac13e86170c1604541c6808082b31e8c2bc87c681031104040871f0f161d64217857903662a0446885a10f3a099c3408505045a2eac10481d3024e07d20abc129019a015c08a804d0b0e041c1cd8170819b00142a7868b114e1a243058243025203340a780a71712099c143819d03760564392815682b30b1c16687c9095a121a0abc0cd009a0014094814f00ae02e42a7868910d6182c08a80a704fa04240ab826f047202aa0abcb89050e090c13388b50e3e04dc217815a829f015c2a7868b10761a4c2e38a191486053a066c0050252013408a86bd0e82053c053871909ca03320a7c0570a9e1a24435827d0d1620ec08a844b009a))) (q (ReplayFast.packedGroup 6 0x3c400188070056041c143876d048206cc13280e501a21a0c4ab81cd0a5a07a40cd806103f201dc1608103115100b6225808d103a1fe43e8802b02561e7c01685ed0f0d00b6015824301da00b4403412b81e2023440a802b011a04ac3c3881d007a1f92095c287011a2a9c3b640f1811a1d4a016c76d02fa1cd41cf802d0bb903b6076881c811b00ac046812b03c6077440880f10f420dcc07a878903de05b40e3827283c704ac04681dd00062024185881b034b130c1e4854108d20a0c55f8a05093e077c0d241dd8eaa04ae046802b0256077411281e3043e060426187c50f3217b43c081bb052a05f4397869501c62d0c1328245003108960ee8221944600aa0fac5850fe50776095808d005607d4110822502fa130c234891b0a820f240ee844b0ada0c2c114804b157e2524214868100920e540b54225811a04ac1e482210986077411281f484531c7c39187290bd90896225802b0f3a1fd43e685ec844307d4129812b079202340158107044205f43a886bf0e721c641858469096a0f242a1839d140a05d427a83951566283a110c29b0bc107d6095808d03ea130c11087850a8211a43ab81b7141e13d41858a0484430f240dd8295162e14c4130420581ea08120dcc17d0eae06e438e41f582560f24046802b020e08840fa83c902fa1c6439c81c112c9088609583c90e7602341458b09151a1daa0fac29b03e90816305864f040907d6584878483c716ac565412b825600ac00181e282570234015844b020e07d400e87e90f82088c110812a844700743a541f5819a000c3bf829503e908862b4815e8423022c53788f083eb159c402412380061e5a046c02b024607d43aa808d102203c41b987a081e316ac4bb881a811b07d43aa8123102e023401582170342067c3aa82110f421f543fe8179043a17fc30580f10eed087637987d50ffa2b3a10cc0e114cd085e01582110f4208bc4ae85c90bfd08461e48b1f103505ae0b583b283eb048c01582110f921fc410b802b0e9e07d401581070ad2204a108c12300560864110856d043e08741084221889600f43ec87b90bda1e4210ec2cb059a1e341178b708433048c015821d043206043ef421f83021fb210ec123011a0f2410c8745163e1f8a10cc02b007b08640d0819f0ada13ac25788f90d321a9434f886b10b618b4337827d0b42168c3588515088e2b3c021803d0635086627584af11f2243408c42178f3608560c085ec84230604104c5ed0f31081e06780e10031048e0918789011a00ac3aa8295040e060440842078792148a091c1230f0600ac046874f03ea0a541e482ea840b2c744aa41f58302202a0dcc08b0d8e0f242148175072a19fc07086a0832300d45974175885221e40b5c3b1006a033c167412382460234015830b02d6288c0a6802b0b562e340b8c181101905ae2b6816902d61dc43c280f50e4e1a642f4416b87920a54141876b02fa06cc4b2873282d30f2439d817d0e322c6c4b28167872a084a0a6c1810f01048e046802b024605340b385ab12ee288a0b3c7510f0a1ccc1478155848220a20a6c14d064a05fc3a6414d82fe2032091c107024615a439d82410516138413180e501a2199a091c543020e1d443c2828f12ae090413180e501a219ea046c02b020e0234061801d08961fa43e088090e962014091812b8bda1e5a091c5690185023604680cc81d3000c402408d805600743bf86df0fd22024401856d011a1e5c3b2821f0f6a17a40748698811b0074046880481ef03d43058105069a09ca066c0030e9502fe0458a6e8173106453540b1844e0c041af82168057018c38a800b02560f2c05c802b084e215c0c586830ea601743b68819097e07b2015c0b901620674031871500561e1c005812b0796112c37887f90dde1f4440e8753013e02fc40a409f85e2131445b809f152102e603180cd01721d4c0c880630ed902e609580cd016206740318715001605a40aa81230f6a05a401580630f0e207409580cd0e2a002c1e5844b0ff21bbc07b846d01721e7c40c84b902ce227447c814d0d9d02e603180b1033a1c5414681cd01721792091c16900c604ac06680b1033a1c54005812302ab106421289d508d6206425c849516221db2091c0cd02d2018c38a800b02560f2c07b81f50ed903de0b588570d050336058819d00c61c540158787001604ac1e587f90dde1f4440a81a1033e1d4c3b680cd084e215c09183f50e6a2e7c3da81550f3e05c43058617138604bc07b8a4482e317fc10a4155851a0c2c40c80b903aa2a64080817100aa07a2091c4ff09ee186c4ea40cd80c600ac3c388150e2a002c22587f90dde1f4440e80bf82aa05d2058c02b00c61e1c058879f0e2a002c22580bf00c606e43b687150256002c06684270796215c091818b0d0605a40fac59f103106e60b48063019a1db40c8c0af103104d62c08a408247018c3f288150056018c3c380b10f3e1c54005844b095e048c05fc7b5122617fc0a680be824703342c0802b00c61e1c058879f02561c54005842708961fe4377895d0bfe1814305883f0ebe04d41be85f70b36138c0e48191090902c60b480b100c61c544d58818816303340b480630e2a04ac00583cb06160a3421388570162206405c81d5153204040b88055024505c634185c508e20b0411484a88163018c38a8169051a04ac00580cd084e) (q (ReplayFast.packedGroup 6 0xb4014807b078e161c1cd8093041a1cd412080e3163617742cd869b11d214bc1ca82ed05e604a434185010326135c40c831f14c9024e0be802a80f70f1c21385350c660cfa032c1b3053900b600e832f000a0074014802d007a0bc41e386f100561db450d81c3035e1a0c0be839502ea1cd201ec3c70a7211ac05c8820805b00740158815103a00b43c3876d005205f439a80390f6a00ac00e87f90dde02ac44a8092807310a401e402d803a001401483c700561db43a981b312ca01da014c0e7003b001404b84c700ca150400e895315f600a401682f1123a234c0ef859314e20e545c2402d800a01942a0801d0052052c04b83cd12e600ac01681810f0203d43bb860d0c0222f44ae8179015202dc4e4402d800a0074014814b021a05a40154029812e01942a08005003a0f344b98afb12a604340158181020600a417881a5123a06f40d581e505a204441ca8453170900a60158005012e04340328541003a0f344b980290302040c050807b045e00b410b8955033e0684306860102f20872016c22f0ada13ac2f4802d0d321a9420b81790c1603ec42d81190ab200e441e407b8056043404b80650a82001400e83cd12e6060403d81028053043401587a102d2025c0328541000a00741e68973021a1dc457d8953110223e4352885b00521e6c178891d1602079422981108053025c0328541000a00741e68973021a1dc444088f90d4a216c3c686c90f2600ac0bc8130803b043400e802b0f2e03d401480c301de043400e87c10fd21e5c015821502ad030e03280050056025c14a8a01029901960788065018605cc01540f1821a1e72032c00502be01940a5880c818700140af80650296030a032c15f021a00ac03280f10302040e40881030f0105a60c0879881e30014061c3cd0056025c14a886f12e614c4061826080cb00ac086844b02be01943fa881b0f9a1e742f6878481431fc440b80a10f05019600283cd012e0a5443789730a62084c130402980ca03c421f8028829b0604078410d812e0c9400280970a860a3c57d815e812f088404b8005021a052e1e98427158214d42be857f027b00d41d882ed0fdd043604b8065800a0f4c032409784421d54002802b04460f4c0868751027a1cec0be80970d4a1c6442d8429160104f60158223021a01ec3a386bd0e8204f43a788f90d321a94435885b130e111c098c35b05462ba2086c005044604343a885ab12a504b629c847103210436015822304a605a2081c7c50fda0822077c01d101102863cd87c90bd9024e118856d09d617a434c84170c2e21ac0498118805b15b451b87f1005a1aaa04bc8f90bb2138c1fc83ec812722fc2d0819f03ed01ee3c487830ada1b143bd8005005617a434c860b0c2e1cec1d0877103720d6c0a587b480cb169c00189e9100900b642485e8804f000c3b24005800a00b401580270302203c001880702fa1db4213873509f60cdc2118a1f148227543f9810300da11541b44027800a0cbc0028815004e1e1c01587e50ff21bbc3e8802d0b0e112c04987b502fa01ec118857902f217542df85d10cae02840d0819f159e03bc2d980650bfe181c41980a90722025c096864f10d6179c08686450786165420a847d08fe0c541aa40a1895e15e448985ff0c0a21ac41f85a10b4628842888445066a0b6c244407b871601ec21e4093800a00ac0168003100e109c0be87350eda00f604588fb007901de0be8734804f0014013832e805307bc4aa83a715bd009e0168027084e00a4002802b02fa1db439a81b301c6177453e804b8f1e00c60188160805300143a9402781ce001603b802d0056009c00281810ece024c4064005804e001401683c9084e040c5604027804e001403b802d005604c402587b500520c2c0a681810af21e6407a88bd101a1c9c0bc80a9016e17fc4e4895c8053041c2a1828f12ae0604147830b101a12f40ea84a70052028400c404b861605c402581810b0205f43978435040e1d9c2cd838709ee13943fb417386e61e12098c00500ee00b401585a7079204c414781a3032a05cc3da41a38a8212f42b04173884e0f243ce85a713c615e430786ad1546168a0b6c17d0e65009e0168077000a00ac013818102fa137439740ed84d2039433d40c383022b8a013c295004e0f240984005800a03b403b802d0616007406185a702da130c2b2876482db0074061877f0b4e00ac401817d0e5a1b943da85790f821fa436f8107095e20142a08569097a1e5c07b89490bfe19ac23081790656244a002c16d00ee0a54015810707ba0a0c002880482db01dc01685a7171a057a095c4db056d040e29a857d0afe05ca03bc02d005601dc08187b48187030c3bf41039446040c00e85790b4e1cec3a583c9084e116c21d85a30d66216c4258739014e068a081ca23044628ac1e485090a6a2c6a078c01d100103b600e87dc811b06041dd40778b02088c5608a22805b023403b879f0056207401687f90fa2060440785ed0f0e1d4c0dd80ed100e1db40be87350852038c2ee8a6714f9037e12185dc80ef023401681f301e101861a98412807b022c0b0842d01bd00b6046802b061e023440a881d0ff21f44015844b005a1ed4001803d0f3e08dc4aa856d0c1a183c30c88490d5a0a9c27488f90bb205f44c383e9089100f6046881d102a1f940158061007a1e1a030c08d005a) (ReplayFast.packedGroup 6 0x594018421f883a00c208cc119006108761fd8030825b04b401840f781ee00c2034c0690061085e2038030841f2d5c01840af815e00c20f6c1ed006108262e7803083ef29d401841f596aa00c20f9c8670061077e2dc803083af0e7401841d58abe00c20e7c903006106e62cf8030835b29c4018411d91a600c2074c91d006101fe0e7803080fb075c018407588e200c2032c1d50061012625c8030808f12fc0184045896e00c201ec4a3006100ee24f8030802311bc018400f88d200c2003c0050092001c363854f0da21b6c01d8364800f01d403f807d01d2222c00386b701ba00f41e58045008e0472003c54901d201242a786890c16278c00386970022003c0b68107009209ac0088a6f00ca1b0a074c39b01d100f60058011007a001c00781810031040e05b8aae812308bc49c408186ca1532024c6cb01da020415086cb00fe01f4024804705820a1411682410d8e00142bc86d10076209c2a786890d26185c435885b0122244a040c6cb00fe01f403a890f020600440078007035a00f40b681950dea160403a807f00fa004400780070492000c44584350b36197c040813b056e083c18141ad808e0124042828d0d7d06560c7800482db05f433c41038d9603b62a2803081d30044003800f01ab000c354403981b6117a018c01d103207dc01887850f9a1bac10486890d26185c435885b00721ecc118884b019302ac489403981d2082434981f5101a109c01887850fea1f34375876b026a204c42081f5101a109c5cf84ff09ee1f6c01c81a4815715e40484081815613dc432403981c2033c01c4079814e036c12e88891066124c34f8b5e806303a40fa880d0ed600c40ca881b02da2a4c21383cb10ae06b2018c03102da065440d8581003a090c064806500062014076842701ca034412f8b9f026a19ec27f81df057e07f40b782c300f222aa018c16d032a206c2c080c9003a2064121879d01aa10bc0188b9f033a138c04088050a8e040c409881f130206e434487130c1611e44aa4195803a20643fa87cd0dd607cc0ca854e83e707cc406848d02d906563458849032907ce3b5816d0896032400e88190486002c032886d01aa1cca0b6c16d000904c62d6813082db1ecc0b6880d01d203243ce823703e6037410b41f381921e740f9881b046e06e410bc713042b25543058bde8373109c1e58857076614f4186875082db1ecc064879d0896002c53d871281db21bc0d688cb01d905560728268819303240b68003100a1d441438154819306e438980ff01920a240fa880d01d20f2c08f41b981d206e406a80dd0e6605f438941b9848206e43b5420d89c62e92104c01d0a9e20620fbc18f103507d6225800b087107ce3fa86eb03df153c0f5c5730d26079611b86150c3a09b41528a6d0b9a0b9a0dcc1ad04cd035607180e88063051c06a8031000903561348261048a29ca018c549103609ac0dc871301aa099c29e8247048a19ec074843500620eda0dcc81b020e000c14e88050bba038c0dc8435048e1e3c018867a83c715cc15a858a835b06fc0d6867a83bf09144c18b9f056e2e040fe850083bb0bc421a8b1483b3287c17d891f001907361188573161d072e27582fc837309140d485dc815302a424b41ab8d26216c11889f50d162124344857304622304274858b06a6104c23e83e50c89069609d815a8347153c0024091804222fc15385a109a6062404889ec832b2e8c0a6419385e60bb43f5409f813e131417a891b03560b420c6c2f111fe126c255819d031905de1a48017001a005416782d30761028604a83b30a5e02820bac58303e905ce2c1853e82e3022c37d41698ada0bfa0b2c469123a208448d81ab1721057e001870c803b152400e414d8c4605dc57f414b967e126a0a2c4ad161504c621a859c825313ac094412b8b3a16642bf86d6825312b40b2882e82270f041df80f90999044606780c480e30734089402f82b60584088802f00e1040e2ee80e307b2287c0818ab6823324740d881c505a104461ca8393028901862b9854d105e1a24345861710920a94153858d099e0f9c030404f809e0b7418e410d870e1cac2cb410387260282078c3b515ee0eca077c4f5071d039e2758802818f10cc21087f68187068456240b9845e08c43c5406584ce019413140ab870e02861a48015018d025e0e5819a8127160c0954039811619ea015c0030eca001438680930e5a1d2c01588f30efe00e421788030f821b7c3f4844b095a1534344869306ca21ac42d8797051a1aec2d1864b0af2095c3d680a703b22012049c0030e1a1d2c40187c10dbe1fa4479877f000a01ee25684630bc501de0168004807b003c00386848073002c08a870c805700ac0028057101200b62b68922805707ac401400580520074015802d007a0074015830f003a00e43cf802b005a00a400283c700f6166c03b87870eda13dc27f89d5012a029c5194077805a00a4002801d00f6166c1e3802b0eda13dc27f89d507262c6c03b403d884e0c3a01cc01d0056041c002802d005200e418782f1084e0f1c01e8821077214f42978395072626b424d8ac3115e00cc14f86830326285a01cc01d065e00b42c3802907360074049820d0e6a00141e3807b012e1e1c2cd876d00720e1c27b87b513aa15e41188095014e212c2ff861710d60a9c2d1812708761a7204bc005003a)))) (q (q (ReplayFast.packedGroup 6 0x3c01e803b03b62d72051c7010dee05c40514165801e012448d8165044507261e78820822703940ec40f9801e1252039c05d079e0492000c00117bd014651e85988003060421f860b0c9e21ac2ac82c9104623bc2d2864b01f2147c2bb85750a0a09b42a783bf038e1a4418386310cca00f41b684ab089e0a0403981130532172c2fc834f063a014400081c883c7131445b41d5897604d4009ca3d02d90026004801301a206441db813d0601008e012802304b9046614981188313030c14f402184621a24349861710b60a94489884b0152062414f80210b69032634486930c2e21ac42d80c8821b075407f820881cf0a5c2a740298eca00a427180e7021a2022073c02909c6039c0e0821f0e9500a600280290422078c2aa8808842312b43a588030366087a0f1c029021b165c2ce857d0afe1ba40f1843714a100a6014880909fe13dc08686e8805300a43cb84030e9500a6014880704221eb42b98217095620ba10bc21704220aec3d685730b161a64007821c857714c410887ad046e00a44038217042a1c34177874a805315240144217900608443d6857305c20012108c21110120aec086c57f0b3204345288216842308444018005095a0afa108c2110e5a1d2c479817d0e190afe00280e70aa90aee40485811012165c1b184f70dd107ce07681f2856b085c0f1827a85670e4c1038820856303b429f426f947a165a066c0cd0066000c3a581b70ec907be13781ee810309bc040409d84de02720f2c26f03c907ae13781ea830709bc0c142ad84de28a20a6c26f02990aae1378836854709bc231429f84de0d6a14dc26f0d750a661378ae6852f09bc26a429584de0df2148c26f0d5d0a3e1378afe851709bc567428984de21f2142c26f08250a0e13785d480e709bc039428184de174a13ec26f0b7509c61378270841f0c2c10741f380ca07ca13cc4b30e89033613c8033019909e6019857f0afa000c37484f9043d00ce2bf857d0a661fcc13e8281095609e42be857f0fe6160429a819d00660a0c21883b7050a001439f873b046224aa142c1b101a205da141c57d0afe1fcc0198015002e0352140c2790afa15fc3f98533092613e451340338afe15f429a8033001a09fe21883b684f315f42bf87f30a6601242498499123613e42e1827884fb126c27c827b802a005c00680d484f3005406a41978376224208cc1bb032d017e022813d02320bc40748133065a0ca40dd81c501ba017a139c045001e23fa137c005177609f2135c16d0b3109a621081a4806301240184111827a0442131c4211695062e1e7818a84b705b43a4421b88960f7a005c45b0015085e20d800a840f1064005420188aa002a0f1c42b00150736214800a8397114400541ab8796002a0b6c427001504f61e3800a8263011c12d41118a6a15f42bf8130818f06dc10f406385e20f3c0b6400b80161d32030c54900c5002e005821680330934496400b8ece002c3f687c5003a000c4078801142a051c030880b018e06cc0da878100321ebc2a7869303561f2a00cc7670116044400c40c780c2202c50a800b003a203c00188010fda1f1437184ad027a0c4404e8781018e153204ec4ad09d6000c4c08129105e1a4c34581a1033e147442d88a71092120c054809d069e0ba209ec01d101e018440584ad142a002c00188010fda1b8c3ef85530d261a2c42d88a71092031c3c0812901522bf4491819f0a3a15c435781ca818f1a2c42487670016037c2ee87af027a01ac0f14061942a051c0018801003a203c3b3800b0fda1f140db80c70fbe0734259878101be17743d7822d00c1031e3b381b705e2131424c80ef0a7211b40638207076d07360018801101e041c3b381cd0f5e022c0888207003201ac17d8201018e18ea100c20109ea086a0e6c00b0fbe12cc3f687c50dc60732130c241050e099212fc00f0a7d04f612282470031046608c80d10265002e005874c80f714e424d400b8016204403d8781000620043b381b3027a038c1b084351502299c00c413d942a1c3a098c3bb0279027e1e7809e822b01d4076824b0a7d01ee3a68115003a204403d872f0ece097c03d81310e5d097e21a84f709fe1fdc2bf88f480f7203c03d80af0ecd01ee37187c50fda01ec405425b879e00c210bc00b0e1d045608a880084070a3410b4097849e080c04b4079802607f404586a2800f001c03c4031800e00c20c9c007032500de0038036813f001c04f416b800e05aa096c0070259064600381908267001c0994257800e1b8211fc007108508f60038b4681e7001c0794239800e1c12114c00710c1089600382ce8447001c1a14221800e0b4a0bbc007067105b60038888810f001c043416580fe00f2081c00707360d1433c8199179e1b8206ac007011a1a1419c8343068a002c0b280d4811b0014046854e813b13a405489050b1a164412a81030ae2067c2f8408d800e05dc00186a9013a0d140b6808d0dc105b6001816c82ef1a1c00381770cfe000c354899107f21b840b6ca6f02d905de003856d0d162124349885b00061aa416a82cf11f2138c4c883f90dc2029c12e819d0936248c334416588960f2c1dd8176813b19fc2c380030d520594582867f02fa001c2c380030d520b4c16a834503321b842a786890c16158c340809d01da21a20b2c007068a029c05981990dc1013e1bf804e8063) (q (ReplayFast.packedGroup 6 0x50a009c0050076009c3ad854900262e7a01dc0270eb6054c38d858102fe09aa018c0dd052601ca013c0110eb20014013876f0d8207ba013c0110eb200143ae86c1006205fc38d8027086a00ec04081810df602443b081dd055100ee002802f0df603242a7402f8eae038c21a839b005d00c6018816d004d00c600187390eca00ec3b080030eca04f401887570af20014008875900be011c096876913021a24305821d010614bc1f586fa8063000c3b2800500221d643ae86c1010212b401887688077043c50f8100805f02443b083cf005e0474133402f8eca00ec3ab80e300aa1dbc21a81670b360ee41d9835f005d01563b2875701c604cc3b4819d00761d6c002857309d6260434588a7109201540a2403b80761d5a08ec967048a091c179865e821f03d43b7803d0ed213ac07a876f000a00f43b4847b13610006000800481eb043c0028091007a1da44d8875b0b02166c34480110eb21bec07a886b0c9e182c3ae86c10a020d2c4118445088e110a087c03d0203024437d80050ed226c4064c6890c16020e00889e30eb100f6008875901221bec064803d000a020c04ec18f0edd020e041871b08ea024418880050a9203341ab84c90726098c1d8821b0395020e048810e807b1fcc01e82f70a0600443ac80050a9e1a4c42d84750e72087c04e819d12ba1d5a01ec1010a5614c404886fb062200443ac80050a92020c344860b023a1d6c2cd814109161244456803d061608bc0b28757053a2a9201ec0110eb20c2c07a85fb00790326064875a8203024437d8393020204743ad817504bd0476008875901221bec064c2370191040611680c88107020c00240c980221d6400289550c161a240414091800a12cc18880110eb200040d580110eb200143ae86c1012202041d987570e7214f40f3409180221d6400280a701ba02443ab409d832e087a042c0cd04bd01d61db8069814e24e2008c00502021b0404286fb00221da40348761096226c4349868b10b6229c42480750ede13a405485e9025213ac28e8571033e0a442414075810a1bec00880030eca032412487390b02027443288ad01da01940b88501039e14e403a87d3019e038432f4069820201a43b7808500061d9406486fb00221da4002809d0b022194360875d09c612b42a7868b114e1a4c42d80a9031226d204ec17d0e3501a618880110ed2021437d8005013a0402008c08500061d9437d8101002214d41c9817d0e3601a4058886480d300142a7868b10921a4c42d87390eba1b043b788f909c60a7c5748049033a03e2008c0c90492004403440998b0613cc432406981921ce403482b90a1607ca034c0030eca03241248739032214cc295858502ea279c024806500d2047424c87d3013206b20c8c0030eca077c39c40858e7202140868768810b1ce414680850ec20174032804703e1008e12a8ac9136a08cc11a80230645021608080050e7212c42a8868b114e1a4c42d86890c9e0a34064875d0d8207142928527046608d417185b501da01940c88085033a03ac4da83c1088a0ab20e2c101000a12c42a8869310b609540ce81918e720a3406480ed00ca25a403741778a9e1a4c42d8913033e153c349817910b608c441380b705150326080875b046200143ae86c10a9e0324413409d8eba1b0404e403b8076037a080c0030eca1d5c080873882e70e542978241050e08f413280dd12ae08fa0b3c5350afa15fc0c9827f13cd040e0b6813d0322040c1dc414f8bba1c6a08fc1b11509045e23681e2802303b40084101850e22940808440821f05f437d40f1886a05aa01dc0e3000a15244f0811f007603c40d881c50cbe04dc3e1815b022e086c0e64011802205ca078c11f01c6059c08781d3076d00ee0a7811f13c2038c1348243037606c40e2865f072a04dc1d983b501e21f0c04983ef091e05d4443827716e60adc26f830b0075053e08f80e3021e074c1dc411f800a038c087811f027a00043ac84410e71047e07181670765043e0028435039a0abc3b7410190de039432f40ff819e03840bb40b189e61f3a038c41f122d015636e8588806f06ac05e816d006e0ee200cc10d020e00ac02a828d0032036c065867f00e21d5a02ac01901b6032c33f828d021e07da00cc01903560a3407f805900aa021c080811e80ab03fc02a805d003206ac0868757016219fc1ca814e8163074412581a703f2066c0588a8e81ff00640d5832080330064080828d01fe021c02c81d700ca07c20ebc43f003a1e1c00c80eb09562fbc2a540ff803a1e1c00c80ff03ae12ac2a5868910d627943b982490572080a0ebc20500ba015418581d70cfd08160e8828d03e10436086820e8237149428e82a680330194146811b003207dc33f4019851a03b400c411b851a01540ab80db0235076e2bc868910d60a5c14d85a282931a4c42d86890c2e05220ecc579149106f65ec81aa8297052c12b41718022135c0e7416982da247c10c8300829706f417d814a821b01740864105872a0882081c39505e6088207bc22f0429015e0d5800a809f015c37b80f50a9e1a2430586910c62193c35c8723040a04144118307088e111407b84ab050627bc266804f06d502f60d5816d10ad015e2a7805702d21cda02bc5870e32153c344886b020e000402b872d04b606ac42b871b017a117401a81b90205015e08380568077) (ReplayFast.packedGroup 6 0xde29e8036833f0ecc55c803683330e4c0d582070765065e0b0803a832309242654163884200ea05ac0b501661dfa0aac01d0f0d054606780c481c7038c01d414d87f210241dc80d781ae00ea099cba30299032e08d800c812f033404b409f85e2027c06583951569026e0e6803a80eb02cc01d404f8e2e278c3db403b81361cc401d871d003a1cd42a7869310b601d44898721009e1a2c45380030e5a055439b813302c612b40a88259014e064451e825a83232e7c10683b682a308b429281f5090a06640a841558136067c398409b80761c7400e87350a9e1a4c42d807512261c8402781910d162124001872d001e055439b825504ba08b42908905014e162c1fc808f09c614fc0b2810480eb01d404d801d0e6a00ec38e854f0d16212439186b901ca1c8447c873702aa12b4398409b89560674271848101f21cc203ac075003a1cd401d871d0a9e1c8c35c81970e3e092404d419780761c7400e87350e461ae4040416380062f940b1835680eb1c6401d871d032e1cc40d0801d0e6a1c64027854f0e461ae40cf807501370394390404f81da013a03ac0030e5a1cdc0998581003a1cd42a7868b114e1c8c35c81f510d2026c2308b9f02ce138c4eb848305ae247c1d88075045e1f5c38f806503460a7c37b41a3851a19b20cfc01d005a1cd20cbc01d0e6a031c05784e30aaa1cda0aac0030e5a00740aa41918e3200ec00e87350e3a153c39186b901ca053c39040e5810e03462bc80208077007439a803b0a9e1a2430580030e5a1c6414982870dee1c7c05d89e30e4102ee069814f011900ee01d8718811b037406880e5011a02ea01dc00300761cb2027c71f003a013c39a412d848e0344096418f80062022006c017001905d6179813d02da0ec20b8c09d0122126a0b7c003100503c607280f111a900de08f803704cd003600a800d02d3023434241638236058a01bc0f10209002601b800881a7034c00440bf817e00220b3c38300110596591800882bf05a40044157894200220aac1d5001101e603c8008818b031400440c7818e00220a9c1ed0011053e0dc8008828b0864004414390720022084c109001102c60588008825704ac00440ef81de002209ac1350011050625d8008815f02bc004413f870e0022044c089001104ce22e80088263100c004408b81160022096c94b001104a61158008824f187c004411f91a2002208ec20b0011046e27b8008822f13d4004406b80d60022089c1fd001101b60368008821f13f4004410189fe002207bc1b5001103d60d3800881e306fc00440df83860022064c1b3001102c623981fe80471a4c345885b114e008a01bc0dd11a200dc13340638a72127403140a380521dfa04ec1c10011014e029809d0e0228440d1409d832a1c5c02980050a92057c51e815306f1014e0028053031e1c5a029c0530ad60014066871102be044438384b10a961a2443585a10a0e1c0c35a85a313ba024e1a589ae810f05240ed405380a61c44043809189f60022043c08302bd014e0048005095a152c34886310d1221ac30b860b02be05b435a870301060e0c27b827b07c2014c38085790b46168421d85070d3a049c0ec86fd010e04f4383844701621be4221840305b61bfc18b83bd1385021e002854b0d12185c0af808309ee05b41c1827b10d615e42d1843b0d3a049c34588a70236024a029c15f0012020c27b816d070609ec13582a100a61c1c09e8095013a028a029c15f072611d40b6831100a62a6c0384053862200240af81cb0402098c34e86f7027e057c1c98475013a1be448f8091044e06d40fd8053010d02c61bf89af0b45027600284ad0a961a4c0af86b50e061be40dc80bb05461bf204cc56d105e001204bca410011024e0b680830706138c27b827b09060b5c0384091827a05b45a7408382da166a03dc01d0a9e1e1a039c0e1019e19a202fc1af001101560db8008809704f40ab403d8f0612c43bc403b914a21bc29481550cf100be08a8770804f160406687b0802701ec03a4009800a002404e4011827a0aca004c0030eca009c3ad8581000a1524008800900261d5c017803b0b36287c05884f901ea05040898761023e197c5528117053900ee01786fb030205b2017c0270eb6004c3ab824301ba00bc133871b036205fc01b4013807600443ac80050eba1b04009817d0df6020425584b3001e1d8439c88ff0b2604c2009c475004e1d6c2c080110eb2001438d84350992026401e83930ec2072402a40098eca00ec0088759000a1d74360876913021a24349860b0026164c004850101ea0d7c3b0804b0eae08bc151871b162a255437d404b8eca00ec0098593001203d43b0850106be009c3ad80050a920044121804b0e36053c58a80e313c20edc14e83950479012e3b2803b0026164c00480f50ec214041af817f02fa04f437d80dd0771002639c80130076164c002876913021a4c013875b0a921d7436080090eae0a8c38d805f049e094432f80e10095017e360875d00221d64002876913021a4c2a480270eb600ec00980090eae0a8c38d84d90b261a2c453885b0d12182c25682bd012605bc3af81c702e200ec013875b002200142a4852f058628f402f855b01e2067404b405f80221d6400281ab00ab03dc37d4009868e0cf42c98243057a024c0b78055147a00240a1821301bd01561ca823d0bba))) (q (q (ReplayFast.packedGroup 6 0x3600f800d0062019c0c0805305262294437808d12de0352018c067006200a409e829301ba0174092403182da04f40718103157206a4133400d803e00143a7800d1302019c088808309c605b409e80050e9e00c4029868b114e05f42a480e30cba0ee42568ba6801b007c018805300ce014429a857d0afe00340c98431076e05f407140518062014c00280670a9205f4026c06900a100c603383cf01ba02540028549023e03c40cf810301aa10c400a857d023609ba00fc755000a02842a6868910d6185c30586f300ce007c14980dd00621e8406c827d0bee04bc5c487b68063037413080a5009a06f407e87b6803f019c00f8717030205f404d80e3006201e61db804f844e065a00fc0a1003e019a018c0e30a7a0e540268266803f00142a686890c16027c01880e30e2e060409e809b00f20ecc1dc801f072a064c17987a1044a0134027807f0475028600284ad102d027e0be80310e2d023e0be809a811703b40c840898356035c04d83b280f3081c450407582c62282039c84f107900ce089803300c60ada01dc15b007501ae035803a80db038401d4069886a00ea031c13b0075010e09c803a808304dc01d403d93960282019c24f00f100b601e8154803f14d40b9401b80c6027a009c0050302153c0098003004200b40be803b0036073437987d5008203443db401b8006008408380330145004e0c0806d003605f4001802100d2153c349885b0d2218c43458849018200b408384b3003e01cc4138255033a02d400982d702f2042c18c831d00860dfc147406d82fa01b401d407395fa1484482858b09de0a12036c0030a9e1a2c42480c1028e0f8457e88f909de0a144c8401b80da000c01080690a9e1a4c42d80a90d162124060801b014e02cc05b803b003e2bf403a8073034a1e9c0d388c080eb1b540c280ca80e701b4060802d000600842a7869300361d14345884915fa007c05980a700d2216c08380730b16148412a819d016a087a039c03b09c613bc0a5828502ae23043d3401b80da153c34588490d26216c0018021005a209c12e8521033a162c271807300ea0eb4529849b08d6006c3ca80ff02a1006e2a7869310b609740ce802d0d16212441385210b16138c001802100e601d41d68a5300da26241a982330daa02a406083e10112088c00d84e7055502260018021019e054203ac003004200b42a7869310b609740ce868b1092209c290858b09c601cc03a806d107a1e4442587a70a4e08b403486890c9e023c1db82b105f614b42368887044a08e43e18b27117501d629c83a9093501ce2a7806d0d26216c41e879104ba067442587a700060084034802d00e60ee41d988a105ee0bec3ca810500fa08ea039c003004201a4016806d0a9e1a4c42d884b0f4e061c3458849104e14842c584e3107a1e4412e819d045a01cc158846d02d60542039c5390756126a036c003004201a42a7868b109200b409e882104ea14e4053818d104e138c4fc406987f2073403a8988805b05f401d80030042041c0398181039a022c118802d01460224088857f04f62144036806902c100b601686f30faa05da045c17d0076000c0108073005a06040e680bf0f6e01060458041018a051434340bf80e606040018021020e028c05f81110d9a1e8c42887a71302034c495868b0a4a08cc11a88a705c6032e2da829e80e706040be803b000600840e681a30f62022c03980c5028a19a205fc0030042041c2c080a2816b043c08b800c8147001405f805301960244271833b014612b44c086930d16216c2e388a7136a1ac40c080d3143205f405380b50075034e4c0869310b602a40c440a3800a02fc20f8053019602440a880d301461ec2069c6e70f920392065c86502a102fe05f80290075030e2188166817f219409f80ca816b025409e815e8147022c0d280cf01c2088a044c57d02362194033404181c2033c343403f807e01044b686c880cf000c010402b84ba019c12a40218042001420580210ada144c28b81e0805305f40294021824600ac01087ad00521dfc3a580d3017e0542014c029024600ac002854910061f0436f8253147a022401d80b50185022640480210f5a1d2c091802b100600144c0869310b6022407a86df0f82028c0a186e9034a029c061c00513021a4c42d829f0152030c12e40f5805616040ce80f501ee03541288135007604dc15b811d02b904d612980b504b9028e2c0811b0b3502261298123005600843d68089101100a6091802b000a200c01087ad101200a405189810d26216c09a81ad01130ad412d8089016a2c0a0d6c80900420d5c3d641358246060401541238e96202401087ad000a15240a0813500aa022451e82b480432024010874b015e00aa010c809000a15e43e086df0e9602bc40184ad0a9a1a24010860b0c2e1dfc14f81310bee04bc09140c1818205460be803a8183000c3e08181039a153c34481ad0f46054406041ad8ae608c451240c18116051416240259562162a00fc5710b820f8c2a786890c9e007c1e280b70d26216c1f2833302f20a7c1458ae90fae297200fc3330ae2248c2a7868b1092162c349885b01521a4431885c70d12193c2e083e307ca209c12e8a19046616bc00f802502f2145c28c831d0181069e41883530509068e37387c903430014072c0e50a9d060e2b986990b1a20c40c183fd04e1) (ReplayFast.packedGroup 6 0x1a4c345885b109200645cd80170a7e00bc044801182921cfa005c013003600f40088021004e289a003c0050012001c02282790815001e0018013002a0f3c01a8033029a0674025805d020a001c023400980121e343a087d50ada0b34165801300161dd411780fb004a17fc271895d033a00da00bc393020a00ac03e804b0162005a006c00f000200ec00f802b049601f402580b1001a045200fc00f00b6013c00080ed020a19fc1268040803309340798249003e1ffc014400180b6013c000805e8027015400c805900ae014c009873a8033003c02d801f0076015c02d800f009e0004051873a8003016c01d80010b3608941d7811e8013000c00280190f421bcc0048080803301540018019004600c4011800500661e44259855509c6014439e402380c208bc007802d004600e40cc84e3014e01cc47c4061800a12ac20540558006004c029403180aa1cf2016c19d0356012c02e810506820fe442b82250761008e01180310059000e00e8002800304b4000401b8036000202fc1710001017606f800080ab0154000405b8122000202cc09d0001015e057800080a3031c000404f82ca0002026c1410001012e02f80008093025c000404796c60002022c20f0001010e086800080830214000403d84e6000201dc0cd000100460088000807303e40004037843e0002007c00f000100d60228000806703a40004007800e0002018c0ef000100be0c38000805b1fcc000402b82520002014cac70001009e08b8000804712640004021821e000200fc49b0001005617880008007000c0ca87890e2e1d54005c00101ba003c024891b052606ec08c8499002a0992001c1950f1205f40718107001600040dd800304cd002e000809d01c61972000c00b00ee000200ac2450449002e00a87830026018440a801f102e153c345884900161f2437381328017002c00f881700330abc002400b803e00142a485a9002a1e0c00f88170f921b9c009871102de026c0d580d700162ae44e5843b00321ec4118857313a61acc435861d14da060a00cc0330076065c0208018803f161c000401980d619a200ac74f0192006400a805b04ce000c388401980321ec43a780010f921b9c098879b0ae604cc0f286a480331d3c05d816e802b038c0b7400d872627ea001c00d000600840c0808e801b0034122800300420234083824702d22e0c3c782f3044e05f40cb400d82fa00542c38003004201a40064015802601ec3c4801500321dcc00f8b530ee1007e36281ea80330944127867e802b004c00180210a7a05f40c0806d01362e0c01a878f0096013a006c0970001002625987e70eaa12b440b80090036019a004c4b30fce1d5425688170e2e063c00980e903761e22000c0670012000440b878900261c5c00286f30faa005404087a107361d542a6800d0f6e03b4349868b114e216c009828d00ca01bc02c81e9033a0a8c12a802b004614941714015895a0012006c78900261f543798005010e2602000c00900020014006802d0a9a1a2443586c50eea019c00a806900321dcc4e9817b003e166c0498a4e803f0014006802d0a9a1a2443580190ee6274c21d801500ce01a4305854902360404527827b0b320e4c1fb8a3d00f20224021806d00a619fc4f1802e8033019c00a80050a9216040138a3d0b02019c034859b004e030c00c839300c62a740e5869c8033030c0184015800a003401680670a92005451e816d0032160405080c300fe09ea00cc0050a9a1a2430b860b0d8a1dcc0be829500a61cec2fb8019025e1dc200ac0050a9a1a2443580510ee6274c0be817f0876014c0b68056801b00142a48067003e005437387c9034200343d84015803e0054033402780d2166200ac0050a92260451e8051005201a40958599024e1674568857d01aa040400a401f8026014c002806702da06ac428854d004e00dc00f80290b02013200fc1ab02da007c29a8088806f019c0098053017a06ac0b680d501b600e455c80a10079009e00288510a9a019c0098053017a06ac0b686e70f920204043879b0f62009c124804d0142030c06a80db00790006002800900ce000409e816d022200dc023801300a602f40c580d5009b2e7c08484e3012a01c405382d7009a053c3a7404d895a153449c868b0a4a2c62023c037000a019c088816d027a1e0c256854d0d121a2c30588a7173e028406184e304f60e4c038817505ae08a4241848908c214940ce808b0ee209b44aa81c700a602f433f8113033500de03380370dce1f243c181a10f6100de002811102da04f4256854d0d12182c43580370eea1b143b989d302f610ec2228447008e014c0be89e305121dc41a580a104f60e4c03a839702ea045433f404782da02f40c5867f0e7601740238152806f04440b6813d014602f40c580d5003e00a60a480ac803f035c04a8108800300a403380050a920004006c17f0b020132000c0050012000437387c90f06039c3d84001800a153c0338bd5079e001402e800100320a3421f854f0d12193c43589d3015a01a406b83b302420e24075887e8003001400087710f161b243c680e68013007c006800900ce038c034803700f100a60c080528013003400f817f00ce027c050827b018614dc0048028814315f408d8082813f019c0b6833b00ff0e4c54e81ab005101462c080c317ca2b44018c11b04f5)) (q (ReplayFast.packedGroup 2 0x9e42a6800500120042002c0690091000600780030002015c02d803d000a002413c80070e750026001805b0076013451e8082800f02e42a6868902b2182c01f869310b621ac30b873f122602ac49c40038026002400180430ea9000e009800900060014076800f000e06ac005804504f20264271854d009e) (ReplayFast.packedGroup 1 0x33801d0006003c02d804f000203b4002877d002e0102002c0010006003402b805b007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331741 : (runProg 6 (evenMask 217) (s2331741,get4 s2331741 0) p2331741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h44 h51 h56 h58 h63 h94 h122 h160
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := negOk (f:=f) (i:=160) (fun eq => h160 ((endpointIff z 31 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u24 := (R (R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64) u160 160)
  have u16 := (R (R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64) u160 160)
  have u8 := (R u24 (R u16 (R u7 Z342 7) 16) 24)
  have u80 := (R u16 Z758 16)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have good : Claims4 f s2331741 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4133,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1058,Z2339,Z3564⟩,⟨(R u71 Z330 71),Z1391,Z2554,Z3837⟩,⟨Z525,Z1761,(R Z2802 u120 120),Z3944⟩,⟨(R u32 (R u16 Z777 16) 32),(R u56 Z2025 56),(R u121 Z3138 121),Z4027⟩⟩,⟨⟨(R u1 Z43 1),(R u71 Z1169 71),Z2362,Z3620⟩,⟨(R u65 Z428 65),Z1447,Z2642,Z3877⟩,⟨Z596,Z1848,(R u57 Z2925 57),Z3964⟩,⟨Z884,(R (R Z2140 u44 44) u58 58),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4048⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1265 121),(R u43 Z2389 43),Z3677⟩,⟨Z459,(R (R Z1603 u96 96) u127 127),Z2687,(R Z3901 u22 22)⟩,⟨Z644,(R u101 Z1896 101),(R u121 Z3027 121),(R Z3985 u20 20)⟩,⟨Z908,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3331,Z4085⟩⟩,⟨⟨Z189,(R (R Z1336 u94 94) u122 122),Z2488,Z3758⟩,⟨Z484,Z1727,Z2748,Z3922⟩,⟨(R (R Z704 u80 80) u94 94),(R u101 Z1938 101),(R Z3099 u122 122),(R Z4005 u22 22)⟩,⟨Z1004,Z2276,Z3412,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4138,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1075 u69 69),Z2345,Z3570⟩,⟨(R u71 Z367 71),Z1423,(R Z2567 u58 58),Z3858⟩,⟨(R u16 Z547 16),(R Z1788 u51 51),Z2845,Z3949⟩,⟨(R u1 Z817 1),Z2064,(R (R Z3179 u58 58) u64 64),Z4032⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1175 71),Z2368,Z3647⟩,⟨Z443,(R Z1473 u31 31),Z2646,Z3881⟩,⟨Z605,Z1865,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3969⟩,⟨Z892,Z2145,(R (R (R Z3312 u96 96) u120 120) u127 127),Z4054⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1274 121),(R (R Z2434 u107 107) u127 127),Z3712⟩,⟨Z469,(R u37 (R u1 Z1672 1) 37),(R Z2696 u120 120),Z3905⟩,⟨(R u16 Z653 16),(R u101 (R Z1904 u69 69) 101),Z3052,(R Z3989 u20 20)⟩,⟨(R (R (R Z940 u20 20) u23 23) u51 51),Z2261,Z3341,Z4091⟩⟩,⟨⟨Z287,(R (R Z1340 u94 94) u122 122),(R u121 Z2516 121),Z3767⟩,⟨Z491,Z1734,Z2758,Z3928⟩,⟨(R u16 (R u7 Z714 7) 16),Z1957,(R Z3104 u122 122),(R Z4011 u22 22)⟩,⟨(R Z1017 u88 88),(R u37 Z2291 37),Z3439,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1121,Z2349,Z3577⟩,⟨(R u1 Z392 1),Z1430,Z2586,Z3863⟩,⟨Z575,Z1818,(R u56 (R u24 Z2863 24) 56),Z3954⟩,⟨(R u1 Z827 1),(R u57 (R u43 Z2080 43) 57),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4038⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),Z2372,Z3658⟩,⟨Z450,(R Z1495 u94 94),Z2661,Z3885⟩,⟨(R Z621 u5 5),Z1870,(R u121 Z2938 121),Z3974⟩,⟨Z899,(R Z2164 u122 122),Z3318,Z4059⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R u121 Z1280 121),Z2467,Z3718⟩,⟨Z476,(R u101 (R u65 Z1698 65) 101),(R u37 Z2712 37),Z3913⟩,⟨(R u16 Z665 16),(R u37 Z1911 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R (R Z3994 u20 20) u51 51)⟩,⟨Z948,Z2265,Z3373,Z4097⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1365 u28 28) u59 59),(R u121 Z2529 121),Z3780⟩,⟨Z499,Z1752,Z2770,Z3934⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z3111 57),Z4017⟩,⟨(R Z1021 u88 88),(R u101 Z2311 101),Z3488,Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4159 u51 51),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1126 u88 88) u94 94),Z2356,Z3591⟩,⟨(R u65 Z415 65),Z1440,(R Z2591 u122 122),Z3873⟩,⟨Z586,(R Z1842 u44 44),(R u56 (R u24 Z2875 24) 56),(R Z3960 u20 20)⟩,⟨(R u65 Z849 65),(R Z2112 u107 107),(R (R Z3207 u94 94) u122 122),Z4043⟩⟩,⟨⟨Z87,(R u57 Z1250 57),Z2376,Z3666⟩,⟨Z455,Z1590,Z2677,Z3897⟩,⟨Z632,(R u101 Z1890 101),(R u121 Z2942 121),(R (R Z3980 u20 20) u22 22)⟩,⟨Z904,(R Z2169 u122 122),Z3324,Z4079⟩⟩,⟨⟨Z184,(R (R Z1312 u28 28) u58 58),(R Z2483 u80 80),Z3742⟩,⟨Z480,Z1723,(R u101 Z2732 101),Z3918⟩,⟨(R (R Z699 u80 80) u94 94),(R u101 Z1933 101),Z3095,(R Z4000 u22 22)⟩,⟨Z961,Z2269,Z3386,Z4103⟩⟩,⟨⟨(R u71 Z321 71),Z1384,Z2545,Z3829⟩,⟨(R u43 Z512 43),Z1756,Z2796,(R Z3940 u20 20)⟩,⟨(R u32 (R u16 Z764 16) 32),(R u101 (R u71 Z1999 71) 101),(R u63 (R u57 Z3118 57) 63),Z4022⟩,⟨Z1050,Z2329,Z3505,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4134,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1060,Z2340,Z3566⟩,⟨(R u71 Z331 71),Z1392,(R Z2562 u58 58),Z3840⟩,⟨(R Z541 u107 107),Z1762,(R Z2803 u120 120),Z3946⟩,⟨(R u16 (R Z780 u8 8) 16),(R u56 Z2028 56),(R u121 Z3149 121),Z4028⟩⟩,⟨⟨(R u1 Z44 1),(R u71 Z1171 71),Z2365,Z3632⟩,⟨(R u65 Z431 65),(R (R Z1468 u30 30) u31 31),Z2643,Z3878⟩,⟨(R Z597 u80 80),Z1850,(R u57 Z2926 57),Z3966⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z2141 u44 44) u58 58),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4051⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1268 121),(R u63 Z2392 63),Z3707⟩,⟨Z460,(R (R Z1604 u96 96) u127 127),Z2688,(R Z3902 u22 22)⟩,⟨(R Z647 u69 69),(R u101 Z1898 101),(R u121 Z3029 121),(R Z3986 u20 20)⟩,⟨Z909,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3333,Z4086⟩⟩,⟨⟨Z191,(R (R Z1337 u94 94) u122 122),(R u57 Z2493 57),Z3759⟩,⟨Z485,Z1728,Z2753,Z3925⟩,⟨Z705,(R u101 Z1939 101),(R Z3100 u122 122),(R Z4007 u22 22)⟩,⟨Z1006,(R u37 Z2278 37),Z3427,(R Z4109 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1108,Z2346,Z3572⟩,⟨(R (R Z386 u80 80) u88 88),Z1424,Z2579,Z3859⟩,⟨(R u16 Z557 16),(R Z1813 u107 107),(R (R Z2856 u120 120) u127 127),Z3950⟩,⟨(R u1 Z819 1),(R u57 (R u43 Z2067 43) 57),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4034⟩⟩,⟨⟨(R u65 Z65 65),(R Z1177 u88 88),Z2369,Z3652⟩,⟨Z444,Z1487,Z2647,Z3882⟩,⟨Z609,Z1866,(R u121 Z2935 121),Z3970⟩,⟨Z894,Z2152,(R (R (R Z3314 u96 96) u120 120) u127 127),Z4055⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1276 121),Z2435,Z3713⟩,⟨Z470,(R u37 (R u1 Z1677 1) 37),(R Z2699 u120 120),Z3906⟩,⟨(R u16 Z654 16),Z1905,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z3990 u20 20)⟩,⟨Z944,Z2262,Z3351,Z4092⟩⟩,⟨⟨Z290,Z1341,(R u121 Z2519 121),Z3775⟩,⟨Z493,Z1735,(R u56 Z2764 56),(R Z3929 u51 51)⟩,⟨(R u7 Z723 7),Z1958,Z3105,(R (R Z4012 u22 22) u51 51)⟩,⟨(R Z1018 u88 88),Z2299,Z3443,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4153 u51 51),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1123 u88 88) u94 94),Z2351,Z3578⟩,⟨(R u1 Z398 1),Z1434,(R Z2588 u122 122),Z3864⟩,⟨Z576,Z1819,(R u56 (R u24 Z2866 24) 56),(R Z3955 u51 51)⟩,⟨(R u65 Z840 65),(R u121 Z2096 121),Z3198,Z4039⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1244 57),Z2373,Z3661⟩,⟨Z452,(R Z1496 u94 94),(R u56 Z2664 56),Z3886⟩,⟨Z626,(R u37 Z1882 37),(R u121 Z2939 121),(R Z3975 u51 51)⟩,⟨Z901,(R Z2166 u122 122),Z3319,(R Z4060 u51 51)⟩⟩,⟨⟨Z179,Z1288,Z2475,Z3719⟩,⟨Z477,(R u101 (R u65 Z1703 65) 101),(R u37 Z2716 37),Z3914⟩,⟨Z683,(R u37 Z1913 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z3996 u20 20)⟩,⟨Z950,Z2266,Z3382,Z4098⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u8 8) u23 23),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u121 Z2532 121),Z3783⟩,⟨(R u43 Z500 43),Z1753,Z2784,Z3935⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z3112 57),Z4018⟩,⟨(R Z1022 u88 88),(R u101 Z2313 101),Z3495,Z4121⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4160 u51 51),Z35,Z35⟩,(R Z1127 u94 94),Z2358,Z3593⟩,⟨(R u65 Z418 65),(R Z1441 u96 96),(R Z2592 u122 122),Z3874⟩,⟨(R Z593 u80 80),(R Z1843 u44 44),(R (R u56 Z2880 56) u64 64),(R Z3961 u22 22)⟩,⟨Z859,Z2117,(R (R Z3209 u94 94) u122 122),Z4044⟩⟩,⟨⟨Z88,(R u57 Z1251 57),Z2382,Z3670⟩,⟨Z456,Z1591,Z2681,Z3898⟩,⟨Z635,(R u101 Z1891 101),(R u121 Z2943 121),(R Z3981 u20 20)⟩,⟨Z905,(R u43 Z2183 43),Z3325,Z4080⟩⟩,⟨⟨Z185,(R (R Z1313 u30 30) u58 58),(R Z2484 u80 80),Z3743⟩,⟨Z481,Z1724,(R u101 Z2736 101),Z3919⟩,⟨(R (R Z701 u80 80) u94 94),(R u101 Z1934 101),Z3096,(R Z4001 u22 22)⟩,⟨Z964,(R Z2270 u107 107),Z3388,Z4104⟩⟩,⟨⟨(R u71 Z322 71),Z1388,Z2547,Z3830⟩,⟨Z514,Z1758,Z2797,(R Z3941 u22 22)⟩,⟨(R u32 (R u16 Z768 16) 32),(R u101 (R u71 Z2000 71) 101),(R u57 Z3124 57),Z4023⟩,⟨Z1051,Z2330,Z3519,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4135 u51 51),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1067,Z2341,Z3568⟩,⟨(R u71 Z332 71),Z1393,(R Z2563 u58 58),Z3841⟩,⟨(R Z545 u107 107),Z1763,Z2806,Z3947⟩,⟨Z811,Z2055,(R u121 Z3150 121),(R Z4029 u51 51)⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1172 71),Z2366,Z3644⟩,⟨Z436,(R (R Z1469 u30 30) u31 31),Z2644,Z3879⟩,⟨(R Z598 u80 80),Z1853,(R u57 Z2927 57),Z3967⟩,⟨(R (R Z887 u20 20) u22 22),(R Z2142 u58 58),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4052⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1270 121),(R u63 (R u43 Z2394 43) 63),Z3708⟩,⟨Z462,Z1659,Z2689,Z3903⟩,⟨(R Z651 u69 69),(R u101 Z1899 101),(R u121 Z3040 121),(R Z3987 u20 20)⟩,⟨Z910,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3337,Z4089⟩⟩,⟨⟨(R (R (R Z268 u5 5) u8 8) u22 22),(R Z1338 u122 122),(R u57 Z2497 57),Z3762⟩,⟨Z486,Z1729,(R u56 Z2754 56),Z3926⟩,⟨(R u16 (R u7 Z707 7) 16),(R u101 Z1940 101),(R Z3101 u122 122),(R Z4008 u22 22)⟩,⟨Z1010,(R u37 Z2281 37),Z3430,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4148 u51 51),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1109,Z2347,Z3574⟩,⟨Z387,Z1428,Z2580,Z3860⟩,⟨(R (R Z570 u28 28) u44 44),Z1814,(R (R Z2857 u120 120) u127 127),Z3951⟩,⟨(R u1 Z821 1),(R u57 Z2070 57),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z66 65),Z1235,Z2370,Z3654⟩,⟨Z446,Z1489,(R u56 Z2658 56),Z3883⟩,⟨Z618,Z1868,(R u121 Z2936 121),Z3971⟩,⟨Z895,Z2158,(R (R (R Z3315 u96 96) u120 120) u127 127),Z4056⟩⟩,⟨⟨Z141,(R u121 Z1277 121),(R u16 Z2439 16),Z3715⟩,⟨Z472,(R u37 (R u1 Z1678 1) 37),(R u37 Z2703 37),Z3907⟩,⟨(R u16 Z656 16),(R u37 Z1906 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z3992 u20 20)⟩,⟨Z945,Z2263,Z3352,(R Z4093 u51 51)⟩⟩,⟨⟨Z293,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u121 Z2523 121),Z3776⟩,⟨Z496,Z1749,(R u56 Z2765 56),(R Z3930 u51 51)⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1962 7) 37),(R u63 (R u57 Z3106 57) 63),(R Z4014 u22 22)⟩,⟨(R Z1019 u88 88),(R u101 Z2307 101),Z3446,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4155,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1124 u88 88) u94 94),Z2352,Z3579⟩,⟨(R u1 Z401 1),Z1435,(R Z2589 u122 122),Z3866⟩,⟨Z581,Z1825,(R u56 (R u24 Z2869 24) 56),Z3957⟩,⟨(R u65 Z843 65),(R u121 Z2100 121),(R Z3205 u122 122),Z4040⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1245 57),Z2374,Z3663⟩,⟨Z453,(R Z1497 u94 94),Z2675,Z3895⟩,⟨Z628,(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),Z3977⟩,⟨Z902,(R Z2167 u122 122),Z3321,Z4062⟩⟩,⟨⟨Z181,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2478,Z3722⟩,⟨Z478,(R u101 (R u65 Z1704 65) 101),(R u37 Z2719 37),Z3915⟩,⟨Z685,Z1931,Z3084,(R Z3997 u20 20)⟩,⟨Z952,Z2267,Z3384,Z4099⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1367 u31 31) u59 59),Z2541,Z3823⟩,⟨(R u43 Z503 43),Z1754,Z2786,Z3936⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1988 71) 101),(R u63 (R u57 Z3116 57) 63),Z4020⟩,⟨Z1023,(R u101 Z2320 101),Z3500,(R Z4122 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4165,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1128 u88 88) u94 94),Z2359,Z3596⟩,⟨(R u65 Z421 65),(R Z1445 u96 96),(R Z2593 u122 122),Z3875⟩,⟨(R Z594 u80 80),(R Z1844 u44 44),(R u57 Z2923 57),Z3962⟩,⟨Z864,Z2126,(R (R Z3210 u94 94) u122 122),(R Z4045 u51 51)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1253 57),(R u63 Z2385 63),Z3674⟩,⟨Z457,(R (R Z1601 u96 96) u127 127),Z2682,(R Z3899 u20 20)⟩,⟨Z637,(R u101 Z1892 101),(R u121 Z2944 121),(R Z3982 u20 20)⟩,⟨Z906,(R u43 Z2188 43),Z3327,Z4082⟩⟩,⟨⟨Z187,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2485 u80 80),Z3746⟩,⟨Z482,Z1725,(R u101 Z2740 101),Z3920⟩,⟨(R (R Z702 u80 80) u94 94),(R u101 Z1936 101),Z3097,(R Z4003 u22 22)⟩,⟨Z969,(R Z2271 u107 107),Z3390,Z4105⟩⟩,⟨⟨(R u71 Z327 71),Z1389,Z2548,Z3833⟩,⟨Z520,Z1759,Z2798,Z3942⟩,⟨(R u32 (R u16 Z770 16) 32),Z2011,(R u121 Z3136 121),Z4024⟩,⟨Z1054,Z2332,Z3524,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4137,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1072 u69 69),Z2342,Z3569⟩,⟨(R u71 (R Z333 u69 69) 71),Z1422,(R Z2565 u58 58),Z3854⟩,⟨Z546,Z1765,(R u63 (R u56 Z2808 56) 63),Z3948⟩,⟨(R u1 Z814 1),(R Z2061 u120 120),Z3158,Z4031⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1174 71),Z2367,Z3645⟩,⟨Z440,(R (R Z1470 u30 30) u31 31),Z2645,Z3880⟩,⟨Z599,Z1854,(R u57 Z2928 57),Z3968⟩,⟨Z891,Z2144,Z3302,Z4053⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1271 121),(R u63 (R u43 Z2401 43) 63),Z3710⟩,⟨Z467,(R u37 (R u1 Z1666 1) 37),Z2693,Z3904⟩,⟨Z652,(R u101 Z1901 101),(R (R Z3050 u107 107) u127 127),(R Z3988 u20 20)⟩,⟨Z917,Z2260,Z3339,Z4090⟩⟩,⟨⟨Z284,(R (R Z1339 u94 94) u122 122),(R Z2511 u51 51),Z3763⟩,⟨Z490,Z1732,(R u56 Z2755 56),Z3927⟩,⟨(R u16 (R u7 Z710 7) 16),(R u101 Z1941 101),(R Z3102 u122 122),(R Z4010 u22 22)⟩,⟨Z1012,(R u37 Z2285 37),Z3437,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4150,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1112,Z2348,Z3575⟩,⟨(R u1 Z389 1),Z1429,Z2583,Z3861⟩,⟨Z574,(R Z1817 u107 107),(R u56 Z2860 56),Z3953⟩,⟨(R u1 Z823 1),(R u57 Z2074 57),(R (R Z3183 u30 30) u58 58),Z4037⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1239 57),Z2371,Z3656⟩,⟨Z447,(R Z1494 u94 94),(R u56 Z2659 56),Z3884⟩,⟨(R Z620 u5 5),Z1869,(R u121 Z2937 121),Z3973⟩,⟨Z897,Z2161,Z3317,Z4058⟩⟩,⟨⟨Z156,(R u121 Z1279 121),(R (R Z2456 u44 44) u64 64),Z3716⟩,⟨Z473,(R u101 (R u65 Z1692 65) 101),(R u37 Z2710 37),Z3908⟩,⟨Z659,(R u37 Z1910 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3993 u20 20)⟩,⟨Z947,Z2264,Z3353,(R Z4094 u51 51)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u121 Z2525 121),Z3778⟩,⟨(R u43 Z497 43),Z1751,(R u56 Z2767 56),Z3933⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1971 7) 37),(R u57 Z3110 57),(R Z4015 u22 22)⟩,⟨Z1020,(R u101 Z2310 101),Z3469,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4156,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1125 u88 88),Z2353,Z3589⟩,⟨Z410,Z1436,Z2590,Z3868⟩,⟨Z582,(R Z1839 u44 44),(R u56 (R u24 Z2872 24) 56),Z3958⟩,⟨(R u65 Z847 65),(R u121 Z2109 121),(R (R Z3206 u94 94) u122 122),Z4041⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1248 57),Z2375,Z3665⟩,⟨Z454,(R Z1498 u94 94),Z2676,Z3896⟩,⟨Z631,(R u101 Z1889 101),(R u121 Z2941 121),Z3978⟩,⟨Z903,(R Z2168 u122 122),Z3322,Z4063⟩⟩,⟨⟨Z183,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2482,Z3733⟩,⟨Z479,Z1712,(R u101 Z2729 101),Z3916⟩,⟨Z687,(R u101 Z1932 101),Z3088,(R Z3999 u22 22)⟩,⟨Z958,Z2268,Z3385,Z4100⟩⟩,⟨⟨(R u71 Z320 71),Z1377,Z2542,Z3826⟩,⟨(R u43 Z509 43),Z1755,Z2788,Z3939⟩,⟨(R u32 (R u16 Z761 16) 32),(R u101 (R u71 Z1997 71) 101),(R u63 (R u57 Z3117 57) 63),Z4021⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),Z2325,Z3501,(R Z4123 u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1167 71),Z2361,Z3613⟩,⟨(R u65 Z424 65),(R Z1446 u96 96),Z2641,Z3876⟩,⟨(R Z595 u80 80),Z1847,(R u57 Z2924 57),Z3963⟩,⟨Z873,(R (R Z2138 u44 44) u58 58),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4047⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1254 57),(R u63 (R u43 Z2388 43) 63),Z3675⟩,⟨Z458,(R (R Z1602 u96 96) u127 127),Z2683,(R Z3900 u20 20)⟩,⟨Z641,(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122),(R Z3983 u20 20)⟩,⟨Z907,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3328,Z4084⟩⟩,⟨⟨Z188,Z1328,(R Z2486 u80 80),Z3756⟩,⟨Z483,Z1726,(R u101 Z2742 101),Z3921⟩,⟨(R Z703 u94 94),(R u101 Z1937 101),Z3098,(R Z4004 u22 22)⟩,⟨Z998,(R Z2274 u107 107),Z3401,Z4107⟩⟩,⟨⟨(R u71 Z328 71),Z1390,Z2551,Z3835⟩,⟨Z522,Z1760,Z2799,Z3943⟩,⟨(R u32 (R u16 Z774 16) 32),(R u56 Z2023 56),(R u121 Z3137 121),Z4025⟩,⟨Z1056,Z2335,Z3563,Z4129⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2331741 ok2331741)
