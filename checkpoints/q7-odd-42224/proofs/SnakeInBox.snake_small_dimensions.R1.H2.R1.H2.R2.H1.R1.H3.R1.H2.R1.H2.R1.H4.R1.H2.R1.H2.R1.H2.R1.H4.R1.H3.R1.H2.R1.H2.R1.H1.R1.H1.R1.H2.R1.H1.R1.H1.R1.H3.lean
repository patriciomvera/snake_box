import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10201194520) (lf 155653) (lf 155653)) (lf 88859811120685952352403462) (lf 5436416017) (lf 1153058409375531192)) (node (node (lf 385055) (lf 15301640244) (lf 385055) (lf 385055)) (lf 3288719401) (lf 6241869907) (lf 3277083)) (node (node (lf 118209782210711) (lf 126458065109076) (lf 118209782210711) (lf 118209782210711)) (lf 1024029) (lf 8302034753247350751392) (lf 3178833)) (node (lf 6509830175) (lf 8486466157489704943750) (lf 7315693645) (lf 3539315))) (node (node (node (lf 4630585349) (lf 109961632350236) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 46734814781461) (lf 210014640652382)) (node (node (lf 11879456909) (lf 109963645616186) (lf 11879456909) (lf 11879456909)) (lf 3557187603) (lf 68725987057693) (lf 3506473)) (node (node (lf 119307280507017) (lf 138553901154406) (lf 119307280507017) (lf 119307280507017)) (lf 4228309023) (lf 1603340847750594596) (lf 3490135)) (node (lf 123705863905425) (lf 128106595147913) (lf 7449960495) (lf 3506557))) (node (node (node (lf 1237127) (lf 11274936360) (lf 1237127) (lf 1237127)) (lf 10994520702001000833058) (lf 12618104419007622332438) (lf 3326211)) (node (node (lf 29138736029715) (lf 15033983072) (lf 29138736029715) (lf 29138736029715)) (lf 11437512784544503480342) (lf 139103322218653) (lf 3506487)) (node (lf 102814874558611) (lf 46734412161093) (lf 128108608413863) (lf 3514795)) (node (lf 55528357404707) (lf 1679437) (lf 202317387923504) (lf 425991))) (node (node (node (lf 92919001325701) (lf 116559775957036) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 119311441666201) (lf 3326223)) (node (node (lf 47830433718291) (lf 138551887888456) (lf 47830433718291) (lf 47830433718291)) (lf 136351858475160) (lf 105784551419033653416149022) (lf 3162439)) (node (lf 2080595991) (lf 117111747289221) (lf 136904835670185) (lf 3391851)) (node (lf 125905692565667) (lf 8707854109071898083468) (lf 7986798647) (lf 15301640199)))) (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 123709085556881) (lf 1925307)) (node (node (lf 1433759) (lf 102266795671606) (lf 1433759) (lf 1433759)) (lf 3288702993) (lf 1810651) (lf 3178789)) (node (node (lf 1253401) (lf 125358687682646) (lf 1253401) (lf 1253401)) (lf 4228341815) (lf 9445746396616225063072) (lf 3227987)) (node (lf 6509830173) (lf 44535120437257) (lf 68726792429645) (lf 3424633))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (lf 1333088032240467976) (lf 1531270608053633044) (lf 141304224751841)) (node (node (lf 11879587985) (lf 117660227125306) (lf 11879587985) (lf 11879587985)) (lf 3959840803) (lf 105181121517887267174711324) (lf 3457327)) (node (lf 828750302635278472) (lf 516145) (lf 129757943210148) (lf 3178845)) (node (lf 2617548835) (lf 8560226109437932765320) (lf 7449960551) (lf 3408255))) (node (node (node (lf 22541666164741) (lf 123156577386536) (lf 22541666164741) (lf 22541666164741)) (lf 129205167038635) (lf 999917878962077846) (lf 3482023)) (node (node (lf 46731190542357) (lf 15436636262) (lf 46731190542357) (lf 46731190542357)) (lf 855785096552431766) (lf 139103053652125) (lf 3195197)) (node (lf 981886983952621714) (lf 46734143692805) (lf 127558852591782) (lf 3391845)) (node (lf 55528357437477) (lf 6241755205) (lf 811091) (lf 12483354682))) (node (node (node (lf 110511187435657) (lf 136350985551916) (lf 110511187435657) (lf 110511187435657)) (lf 11879702699) (lf 123709622493337) (lf 3277077)) (node (node (lf 47832446984211) (lf 14362992726) (lf 47832446984211) (lf 47832446984211)) (lf 12819325083) (lf 53332690051153) (lf 3342663)) (node (lf 10805829783) (lf 7822338331541218279556) (lf 7449976939) (lf 3285391)) (node (lf 125905692565637) (lf 909391) (lf 25233924214) (lf 16643981319)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 127005875298467) (lf 5839167571) (lf 208915598770268)) (node (node (lf 3288473609) (lf 117659958689846) (lf 3288473609) (lf 3288473609)) (lf 3288670225) (lf 1810525) (lf 3211559)) (node (node (lf 18143619751945) (lf 125359358771296) (lf 18143619751945) (lf 18143619751945)) (lf 516143) (lf 7181492323) (lf 3424597)) (node (lf 6509830161) (lf 1477224663142154248) (lf 139104127639725) (lf 3539321))) (node (node (node (lf 13221798021) (lf 136349911810076) (lf 13221798021) (lf 13221798021)) (lf 101716705222823) (lf 14765719765) (lf 3162371)) (node (node (lf 1204243) (lf 136351925076026) (lf 1204243) (lf 1204243)) (lf 3557072917) (lf 139103053766869) (lf 3424565)) (node (lf 7969822190145161576584) (lf 175926021586976) (lf 1062977070777794724) (lf 3277151)) (node (lf 2886000675) (lf 876635) (lf 131407344681134) (lf 3539327))) (node (node (node (lf 40133852274697) (lf 138549740404776) (lf 40133852274697) (lf 40133852274697)) (lf 7315234853) (lf 122060220711062) (lf 3211529)) (node (node (lf 46732801187861) (lf 16913031292) (lf 46732801187861) (lf 46732801187861)) (lf 855785096552431766) (lf 1826911) (lf 3440961)) (node (lf 87971467575436) (lf 97926090784102505085681668) (lf 128108608659657) (lf 3539301)) (node (lf 55528894341157) (lf 14832771277) (lf 991351) (lf 13422878792))) (node (node (node (lf 1155085) (lf 548916) (lf 1155085) (lf 1155085)) (lf 11745452199) (lf 136904298930377) (lf 3326231)) (node (node (lf 84023517546408279781031942) (lf 15435874383) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 483373) (lf 1585320401457348688) (lf 3457353)) (node (lf 12819095707) (lf 1630279) (lf 16040960235) (lf 3457393)) (node (lf 56627600613411) (lf 1958095) (lf 141303956185305) (lf 92369177608216)))) (node (node (node (node (lf 873787397950718084) (lf 100066027552796) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 5839151123) (lf 7986864223)) (node (node (lf 5436219409) (lf 136351656640566) (lf 5436219409) (lf 5436219409)) (lf 97318457409680) (lf 53332555767885) (lf 3375401)) (node (node (lf 1261025489527685128) (lf 126459138850916) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228341815) (lf 59930162520101) (lf 3359063)) (node (lf 123705863954585) (lf 128106595147973) (lf 139104127393965) (lf 3391869))) (node (node (node (lf 188423) (lf 102265856147496) (lf 188423) (lf 188423)) (lf 8560081976655523119240) (lf 1761367) (lf 3252619)) (node (node (lf 3422740499) (lf 14228676692) (lf 3422740499) (lf 3422740499)) (lf 11437260579116744491030) (lf 139103322218709) (lf 3359031)) (node (lf 10404368998033204142098) (lf 811075) (lf 13208400242012121219142) (lf 3408225)) (node (lf 93469629776035) (lf 1794243) (lf 202317522370640) (lf 10470088732))) (node (node (node (lf 79791760533807327459983364) (lf 13087637548) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1062946280693907596) (lf 119311441764505) (lf 3211535)) (node (node (lf 83418980840616371454885892) (lf 123158724870216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136901614297241) (lf 53332690001951) (lf 3547567)) (node (lf 120957017759884) (lf 125908377215173) (lf 128108608430249) (lf 3457383)) (node (lf 88255274378863047984037892) (lf 13758931085) (lf 974951) (lf 14362001415))) (node (node (node (lf 112710479093893) (lf 1695796) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 9150593986187843240136) (lf 3473689)) (node (node (lf 118208171548823) (lf 16913129596) (lf 118208171548823) (lf 118208171548823)) (lf 434205) (lf 141302345490653) (lf 3195211)) (node (lf 14966841503) (lf 98531217821735768159698950) (lf 8389501035) (lf 3359091)) (node (lf 30239724199971) (lf 6510223437) (lf 140754200363224) (lf 102264782405656))))) (node (node (node (node (node (lf 286739) (lf 13892780056) (lf 286739) (lf 286739)) (lf 100616656707747) (lf 6510223377) (lf 2072811)) (node (node (lf 9961593105864873607174) (lf 15435874356) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 401455) (lf 6376087579) (lf 3522847)) (node (node (lf 6715326495144419672198) (lf 136353669906516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8389042205) (lf 9445746397716005191840) (lf 3211601)) (node (lf 2214830105) (lf 1646665) (lf 7315693613) (lf 3252619))) (node (node (node (lf 2483200005) (lf 10469629980) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 51132995510293) (lf 210014640652350)) (node (node (lf 10805715081) (lf 12482895930) (lf 10805715081) (lf 10805715081)) (lf 3959873587) (lf 68725718556749) (lf 3522857)) (node (node (lf 101715631349897) (lf 138555109113976) (lf 101715631349897) (lf 101715631349897)) (lf 105015911309487) (lf 1603336999258325028) (lf 3539287)) (node (lf 1008894837821505680) (lf 128107668906181) (lf 909415) (lf 3539325))) (node (node (node (lf 1368199) (lf 13892911144) (lf 1368199) (lf 1368199)) (lf 10994736874783114616866) (lf 12618104422856248573974) (lf 3350935)) (node (node (lf 46730922074131) (lf 15301640259) (lf 46730922074131) (lf 46730922074131)) (lf 105015777091735) (lf 139103053717709) (lf 3522871)) (node (lf 120407060603027) (lf 55530505183301) (lf 130857454854342) (lf 3539297)) (node (lf 55528894275619) (lf 5436448837) (lf 974947) (lf 1105972))) (node (node (node (lf 110511187370117) (lf 117659287601196) (lf 110511187370117) (lf 110511187370117)) (lf 7449485359) (lf 136903762043033) (lf 3490065)) (node (node (lf 30238650343447) (lf 14227767375) (lf 30238650343447) (lf 30238650343447)) (lf 136351858360472) (lf 123710025195735) (lf 3211591)) (node (lf 6375596059) (lf 125907840311429) (lf 1117020816129425576) (lf 3457387)) (node (lf 95119098552453) (lf 663631) (lf 7986667575) (lf 15301927012)))) (node (node (node (node (lf 1335429) (lf 125354526933016) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 941365585509941392) (lf 1794235)) (node (node (lf 927837191354318982) (lf 12214362166) (lf 927837191354318982) (lf 927837191354318982)) (lf 401453) (lf 14832853147) (lf 3195173)) (node (node (lf 18143619768341) (lf 126458199326806) (lf 18143619768341) (lf 18143619768341)) (lf 516155) (lf 6913040483) (lf 3277139)) (node (lf 2214797329) (lf 1477224663142154308) (lf 110016824868412175078228012) (lf 3449251))) (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (lf 1333091880732508168) (lf 12544200348022960848916) (lf 17249042680)) (node (node (lf 14027071633) (lf 123157785346106) (lf 14027071633) (lf 14027071633)) (lf 3959840787) (lf 123709890978005) (lf 3277107)) (node (lf 972865490711134344) (lf 516129) (lf 1062977070777794724) (lf 3195229)) (node (lf 2885984291) (lf 8560262138234951729288) (lf 7449960495) (lf 3441023))) (node (node (node (lf 40133852209157) (lf 125355600674856) (lf 40133852209157) (lf 40133852209157)) (lf 1053944579064422562) (lf 122060287959190) (lf 3514795)) (node (node (lf 29138736029701) (lf 16643981379) (lf 29138736029701) (lf 29138736029701)) (lf 104465954168998) (lf 9298167940976811344076) (lf 3350935)) (node (lf 1286173) (lf 55530236715013) (lf 1071984270166769830) (lf 3424613)) (node (lf 29139809902597) (lf 7315497029) (lf 811059) (lf 1597447))) (node (node (node (lf 110512261243017) (lf 138550008840236) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 136903762026697) (lf 3211543)) (node (node (lf 47832447049751) (lf 15033172047) (lf 47832447049751) (lf 47832447049751)) (lf 12550758555) (lf 53332690051105) (lf 3375433)) (node (lf 12819112095) (lf 8412634141899923931268) (lf 7315742763) (lf 3375473)) (node (lf 1368103) (lf 1712335) (lf 25233924214) (lf 16644104312)))) (node (node (node (node (lf 1335443) (lf 92369446043676) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 6107603027) (lf 17249050861)) (node (node (lf 5435957257) (lf 123157516910646) (lf 5435957257) (lf 5435957257)) (lf 401425) (lf 53332555817045) (lf 3227943)) (node (node (lf 10330320810210796666888) (lf 126458870415456) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 516127) (lf 106993846205060452603936802) (lf 3473749)) (node (lf 87046200935750735069642768) (lf 1477224663142137864) (lf 139104127590605) (lf 3187075))) (node (node (node (lf 882795696314450053) (lf 138548935098396) (lf 882795696314450053) (lf 882795696314450053)) (lf 128104447402121) (lf 14497259716) (lf 3187075)) (node (node (lf 1543675923) (lf 138550948364346) (lf 1543675923) (lf 1543675923)) (lf 1387137825643986964) (lf 121510733455517) (lf 3473717)) (node (lf 972878685320454280) (lf 565315) (lf 1892455) (lf 3318163)) (node (lf 3422871587) (lf 12175328519692063703106) (lf 7449976913) (lf 10200743943))) (node (node (node (lf 40134926016521) (lf 11543150636) (lf 40134926016521) (lf 40134926016521)) (lf 130304007577765) (lf 123709622509781) (lf 3227913)) (node (node (lf 46732801122309) (lf 13422420040) (lf 46732801122309) (lf 46732801122309)) (lf 104465886920854) (lf 53332690034775) (lf 3473729)) (node (lf 120957017759898) (lf 97926681079912863791333380) (lf 128108608659625) (lf 3359079)) (node (lf 55528357404677) (lf 15906513101) (lf 8121147495) (lf 1695879))) (node (node (node (lf 86321394720901) (lf 1597492) (lf 86321394720901) (lf 86321394720901)) (lf 12819226795) (lf 123709622395033) (lf 3375385)) (node (node (lf 100615582834835) (lf 16643981391) (lf 100615582834835) (lf 100615582834835)) (lf 483357) (lf 1585320401457348640) (lf 3490121)) (node (lf 14966579355) (lf 56630687899719) (lf 1958123) (lf 3482023)) (node (lf 30239724216359) (lf 1712209) (lf 141303956185273) (lf 94568200896536)))) (node (node (node (node (lf 1089541) (lf 102265050841116) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 102157552558725185994768402) (lf 7986864191)) (node (node (lf 82209907429036952849055752) (lf 138550679928886) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318457376912) (lf 68725987057749) (lf 3408169)) (node (node (lf 1261025489527668744) (lf 136354743648356) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4228341807) (lf 55531981545509) (lf 3408215)) (node (lf 88521223381137) (lf 110514274869385) (lf 1957999) (lf 3416479))) (node (node (node (lf 319495) (lf 11274838056) (lf 319495) (lf 319495)) (lf 8560118005452542083208) (lf 52232641372183) (lf 3260675)) (node (node (lf 5570224147) (lf 14362001475) (lf 5570224147) (lf 5570224147)) (lf 11437512784544503578662) (lf 123709890928797) (lf 3408183)) (node (lf 87421711769747) (lf 1614019) (lf 13208400242012121219110) (lf 3440993)) (node (lf 1351717) (lf 1925315) (lf 202317522370608) (lf 11274616839))) (node (node (node (lf 79791760605864921497911300) (lf 109962706092076) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1062944631225090188) (lf 136904298930391) (lf 3244303)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (lf 136901614182553) (lf 6510338079) (lf 3178821)) (node (lf 2214846487) (lf 117111478853765) (lf 136904835899593) (lf 3506535)) (node (lf 88255274414894044026257412) (lf 15906611405) (lf 974935) (lf 14362402902))) (node (node (node (lf 112711552966797) (lf 14227767348) (lf 112711552966797) (lf 112711552966797)) (lf 8781505959783715651750) (lf 8265118743802991411352) (lf 3490073)) (node (node (lf 118209782161559) (lf 117661971955796) (lf 118209782161559) (lf 118209782161559)) (lf 1024053) (lf 141302345474265) (lf 3244363)) (node (lf 1318945) (lf 127008023060679) (lf 7315742765) (lf 3391859)) (node (lf 56628540137507) (lf 53331750395921) (lf 140754200363192) (lf 10201096216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116558433779736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774371) (lf 101553310987325458780586000) (lf 2072795)) (node (node (lf 1302673) (lf 16643981364) (lf 1302673) (lf 1302673)) (lf 3288703017) (lf 12765570287955625000986) (lf 3178785)) (node (node (lf 7895918115861830975622) (lf 138552693194836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11658900732827557789724) (lf 9445746397716005126304) (lf 3244369)) (node (lf 2214830097) (lf 44535120453701) (lf 8389501005) (lf 3375481))) (node (node (node (lf 4630683653) (lf 13892812828) (lf 4630683653) (lf 4630683653)) (lf 10920688686960707141640) (lf 1531274456545771588) (lf 210014640521278)) (node (node (lf 11879456905) (lf 13893058618) (lf 11879456905) (lf 11879456905)) (lf 3691405347) (lf 105180088500219139439820828) (lf 3195179)) (node (lf 119309428072601) (lf 105015911309471) (lf 1603340847750348836) (lf 3359067)) (node (lf 1008894837821472912) (lf 8560262142083443769540) (lf 7449927727) (lf 3359103))) (node (node (node (lf 1630343) (lf 116559507521576) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 119311441649815) (lf 3416479)) (node (node (lf 46732801122323) (lf 15302418532) (lf 46732801122323) (lf 46732801122323)) (lf 101717107859607) (lf 121510330736797) (lf 3391803)) (node (lf 120409073885339) (lf 42336097181701) (lf 130857454854310) (lf 3195235)) (node (lf 29140078370853) (lf 6241787981) (lf 974931) (lf 12214255623))) (node (node (node (lf 110512261111941) (lf 123156845821996) (lf 110512261111941) (lf 110512261111941)) (lf 7449468967) (lf 123709622493385) (lf 3178773)) (node (node (lf 47830836387863) (lf 14228774996) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 1008928926708908190) (lf 3227975)) (node (lf 6375596055) (lf 125908377182341) (lf 1117020815994978472) (lf 3178861)) (node (lf 125905692598437) (lf 647239) (lf 2039929) (lf 15435874311)))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 100617059360931) (lf 1008921229322190992) (lf 2072701)) (node (node (lf 1187857) (lf 109963377180726) (lf 1187857) (lf 1187857)) (lf 3288670225) (lf 14967070875) (lf 3227941)) (node (node (lf 13745439023113) (lf 136353804124246) (lf 13745439023113) (lf 13745439023113)) (lf 4228309023) (lf 7181475939) (lf 3375445)) (node (lf 53328528744465) (lf 12101424440460528091144) (lf 139104127639781) (lf 3473785))) (node (node (node (lf 13221568645) (lf 125354795368476) (lf 13221568645) (lf 13221568645)) (lf 1333091880732491784) (lf 1531274456545656852) (lf 17249042656)) (node (node (lf 14027202705) (lf 125356808634426) (lf 14027202705) (lf 14027202705)) (lf 92484965266054652776169490) (lf 139103322218715) (lf 3375413)) (node (lf 972878685320454294) (lf 4228259873) (lf 127558718357668) (lf 3277149)) (node (lf 3422855203) (lf 8560262142083443769480) (lf 7449927727) (lf 3473791))) (node (node (node (lf 40134925950981) (lf 126455112319016) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 118761685827734) (lf 3547567)) (node (node (lf 46730922074117) (lf 16644595832) (lf 46730922074117) (lf 46730922074117)) (lf 104465954168982) (lf 9298167940976811278492) (lf 3375425)) (node (lf 2214830101) (lf 55531042086981) (lf 130857387475110) (lf 3457381)) (node (lf 55528894308389) (lf 7315628109) (lf 679987) (lf 1597575))) (node (node (node (lf 6198790635083801870468) (lf 12214255668) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 119311307448473) (lf 3227927)) (node (node (lf 84022336846697872777953286) (lf 15034081376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104466155389082) (lf 53332689952801) (lf 3408201)) (node (lf 14966595743) (lf 8412670170696942895236) (lf 7449960547) (lf 3408241)) (node (lf 25841275035683) (lf 1695943) (lf 25233924214) (lf 16912449543)))) (node (node (node (node (lf 1597587) (lf 94568469331996) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 5704933395) (lf 17249050845)) (node (node (lf 3288604689) (lf 125356540198966) (lf 3288604689) (lf 3288604689)) (lf 97318524526761) (lf 68725987057755) (lf 3309863)) (node (node (lf 1261025489527685140) (lf 136354475212896) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 34638576148527) (lf 1876069) (lf 3490133)) (node (lf 88521357631641) (lf 114912455614661) (lf 139104127590573) (lf 3219847))) (node (node (node (lf 1105927) (lf 11274715176) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 14765695172) (lf 3195139)) (node (node (lf 5570207763) (lf 13423370312) (lf 5570207763) (lf 5570207763)) (lf 1499191) (lf 139103053766813) (lf 3506485)) (node (lf 1269787) (lf 581699) (lf 61029808365639) (lf 3342687)) (node (lf 6644097059) (lf 1679555) (lf 7449976881) (lf 10201653272))) (node (node (node (lf 40134926082057) (lf 102266124582956) (lf 40134926082057) (lf 40134926082057)) (lf 792728653582860428) (lf 119311441764553) (lf 3260681)) (node (node (lf 83417800140907063963435012) (lf 116561655005256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107875993) (lf 6510338139) (lf 3506497)) (node (lf 990879889489084556) (lf 117111747322053) (lf 136904835915977) (lf 3408231)) (node (lf 55528894275589) (lf 14832738501) (lf 8121147479) (lf 14227767303))) (node (node (node (lf 95118293082253) (lf 13422362676) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 136904298930329) (lf 3408153)) (node (node (lf 118207768879251) (lf 16644694136) (lf 118207768879251) (lf 118207768879251)) (lf 1024059) (lf 1585320401457250336) (lf 3539273)) (node (lf 12819095703) (lf 98530627489893313900199942) (lf 1941613) (lf 3506545)) (node (lf 56628003282983) (lf 53331750395977) (lf 141303956054201) (lf 10200973336)))) (node (node (node (node (lf 1409359877) (lf 10469531676) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 1744981) (lf 7986733119)) (node (node (lf 9731940489) (lf 12482797626) (lf 9731940489) (lf 9731940489)) (lf 3691421747) (lf 53332555767837) (lf 3424553)) (node (node (lf 101715631349911) (lf 138553766936676) (lf 101715631349911) (lf 101715631349911)) (lf 4228341791) (lf 59930162274341) (lf 3424599)) (node (lf 123705863938201) (lf 128107668906183) (lf 7449960551) (lf 3441021))) (node (node (node (lf 581639) (lf 13087604776) (lf 581639) (lf 581639)) (lf 8560118009301034123400) (lf 12618104422856248672326) (lf 3285391)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 11437512784544503578646) (lf 139103322218701) (lf 3424567)) (node (lf 102815008792731) (lf 1630403) (lf 13208400238163494748198) (lf 3473761)) (node (lf 29139809902627) (lf 1925339) (lf 1657385143260282928) (lf 11275395112))) (node (node (node (lf 84122371432581) (lf 11543371820) (lf 84122371432581) (lf 84122371432581)) (lf 1062946280693858444) (lf 123709622509721) (lf 3260687)) (node (node (lf 17044108140563) (lf 126457259802696) (lf 17044108140563) (lf 17044108140563)) (lf 101717040758936) (lf 6376087639) (lf 3195205)) (node (lf 4228128799) (lf 125907571875973) (lf 136904835899561) (lf 3539303)) (node (lf 95119098552483) (lf 14832738445) (lf 974903) (lf 15033171975))) (node (node (node (lf 253969) (lf 14362001460) (lf 253969) (lf 253969)) (lf 1450033) (lf 1794139) (lf 3522841)) (node (node (lf 100615985488019) (lf 123159530176596) (lf 100615985488019) (lf 100615985488019)) (lf 368669) (lf 141302345441441) (lf 3260747)) (node (lf 2214846489) (lf 7896134315035445444742) (lf 59930565189677) (lf 3473779)) (node (lf 88858040197222780681601030) (lf 6510223433) (lf 140754200232120) (lf 13087473688))))) (node (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 123709085556937) (lf 2072763)) (node (node (lf 1433745) (lf 16912449588) (lf 1433745) (lf 1433745)) (lf 3288703017) (lf 14967087323) (lf 3244321)) (node (node (lf 7896026205551422750854) (lf 123159664394326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1564735) (lf 9445746397715736690848) (lf 3342673)) (node (lf 53328528777233) (lf 40136939708425) (lf 7315497005) (lf 3408249))) (node (node (node (lf 4630814725) (lf 116558702215196) (lf 4630814725) (lf 4630814725)) (lf 1333091880732508196) (lf 1531274456545771540) (lf 210014103650366)) (node (node (lf 14026940553) (lf 116560715481146) (lf 14026940553) (lf 14026940553)) (lf 3691405331) (lf 105181121531399715726917660) (lf 3309867)) (node (lf 119309428007049) (lf 105015844126878) (lf 129757943210180) (lf 3391835)) (node (lf 1335331) (lf 7969930299079227113608) (lf 909359) (lf 3383707))) (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 122060287959238) (lf 3449251)) (node (node (lf 29139004497941) (lf 15435874371) (lf 29139004497941) (lf 29139004497941)) (lf 105015642742935) (lf 139103053717661) (lf 3506491)) (node (lf 981871590655615122) (lf 55531042054213) (lf 1071984270166769830) (lf 3375461)) (node (lf 24741763391493) (lf 7315529805) (lf 974899) (lf 12482723847))) (node (node (node (lf 92919001391241) (lf 126455380754476) (lf 92919001391241) (lf 92919001391241)) (lf 91277957943850287122169894) (lf 136904298930389) (lf 3227925)) (node (node (lf 47832447000599) (lf 14362001487) (lf 47832447000599) (lf 47832447000599)) (lf 11584834533905444192282) (lf 1843297) (lf 3260743)) (node (lf 86441664369572614550798358) (lf 8412670172896167502018) (lf 1925227) (lf 3195245)) (node (lf 125905424130181) (lf 778319) (lf 25233924214) (lf 15436144742)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 127005338427555) (lf 1008921229322158224) (lf 8389501021)) (node (node (lf 2214731785) (lf 116560447045686) (lf 2214731785) (lf 2214731785)) (lf 401449) (lf 1794203) (lf 3309861)) (node (node (lf 18143619768329) (lf 138552827412566) (lf 18143619768329) (lf 18143619768329)) (lf 516151) (lf 6778806307) (lf 3391829)) (node (lf 6509830169) (lf 1477220814650114056) (lf 130307900350637) (lf 3506553))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 101716168335525) (lf 120960776315076) (lf 17249009888)) (node (node (lf 7674638256168252833928) (lf 126456320278586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187621) (lf 123709890977949) (lf 3391797)) (node (lf 972878684850667656) (lf 401441) (lf 129757741613220) (lf 3211615)) (node (lf 6644080675) (lf 8560262142083443753096) (lf 131407344877774) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 136350717116456) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 999917878962077846) (lf 3178761)) (node (node (lf 46732801155093) (lf 16912449603) (lf 46732801155093) (lf 46732801155093)) (lf 101167352037526) (lf 9298154428528259072156) (lf 3408193)) (node (lf 6241394717) (lf 55531042021381) (lf 136904835916005) (lf 3506533)) (node (lf 55528088969221) (lf 14027432133) (lf 1666396739890462770) (lf 13422362631))) (node (node (node (lf 7379454313395251101828) (lf 12482723892) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 136903762026649) (lf 3277079)) (node (node (lf 84023517438318590189256710) (lf 15301640271) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 483381) (lf 53332555735073) (lf 3424585)) (node (lf 10671579287) (lf 8412670172895966150788) (lf 13355938164705535475754) (lf 3441009)) (node (lf 30239321546787) (lf 1827023) (lf 3080313) (lf 16912539772)))) (node (node (node (node (lf 1597603) (lf 10469408796) (lf 1597603) (lf 1597603)) (lf 8486285992611741450374) (lf 6107619411) (lf 140754468831452)) (node (node (lf 5436088337) (lf 126456051843126) (lf 5436088337) (lf 5436088337)) (lf 97318390276241) (lf 68725718605909) (lf 3326247)) (node (node (lf 1261021641035644936) (lf 138553498501216) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 34638576148511) (lf 59930162520133) (lf 3539285)) (node (lf 123705863954589) (lf 119310502125765) (lf 130307497500845) (lf 3375485))) (node (node (node (lf 73735) (lf 100066832859176) (lf 73735) (lf 73735)) (lf 8560118009301034123428) (lf 120960776315076) (lf 3227907)) (node (node (lf 1812127763) (lf 14227767363) (lf 1812127763) (lf 1812127763)) (lf 30239992635415) (lf 123709890928845) (lf 3522869)) (node (lf 10404224882845128286226) (lf 680003) (lf 61029808136231) (lf 3375457)) (node (lf 11208532131) (lf 1925325) (lf 7449747505) (lf 10469212167))) (node (node (node (lf 79790579942186610048679940) (lf 11543273516) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1062946280693907620) (lf 136903762043093) (lf 3162383)) (node (node (lf 83418980732527781374738436) (lf 117661166649416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136901614297257) (lf 6510338135) (lf 3522881)) (node (lf 120956816408716) (lf 125907840344261) (lf 136904835915945) (lf 3424615)) (node (lf 88253503491431971867082756) (lf 15906480325) (lf 8121147447) (lf 14228185172))) (node (node (node (lf 95118293049477) (lf 647220) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 136903761928345) (lf 3424537)) (node (node (lf 100615985504407) (lf 16912449615) (lf 100615985504407) (lf 100615985504407)) (lf 434221) (lf 1585320401323032608) (lf 3162443)) (node (lf 14966579351) (lf 98531217785703672605851654) (lf 7315742821) (lf 3539313)) (node (lf 56628540153895) (lf 5436448841) (lf 136904835801273) (lf 100065759117336)))) (node (node (node (node (lf 2483101701) (lf 13087506460) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 51132995624981) (lf 7449862207)) (node (node (lf 10805715085) (lf 13087752250) (lf 10805715085) (lf 10805715085)) (lf 3557187619) (lf 68725987057741) (lf 3457321)) (node (node (lf 119307817394327) (lf 136354877866086) (lf 119307817394327) (lf 119307817394327)) (lf 4228309039) (lf 1603340847750594628) (lf 3473751)) (node (lf 123705863938193) (lf 119310502125705) (lf 909419) (lf 3473789))) (node (node (node (lf 1122439) (lf 109962437656616) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 12618104422856248672278) (lf 3293443)) (node (node (lf 10335994003) (lf 15033172035) (lf 10335994003) (lf 10335994003)) (lf 11437512780695877238806) (lf 123709890863261) (lf 3473719)) (node (lf 120407194837147) (lf 1613893) (lf 13208400242012120989734) (lf 3490145)) (node (lf 55528088969251) (lf 1053962173398220994) (lf 202317522141232) (lf 11543830572))) (node (node (node (lf 92918464454789) (lf 13892943916) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 136903762043081) (lf 3293455)) (node (node (lf 30238247673875) (lf 136352864600136) (lf 30238247673875) (lf 30238247673875)) (lf 136351858475176) (lf 6376054815) (lf 3227973)) (node (lf 6375612447) (lf 125908377247941) (lf 128108474212521) (lf 3359083)) (node (lf 125905424130211) (lf 15906480269) (lf 7986798679) (lf 15033491552))) (node (node (node (lf 385041) (lf 15033172020) (lf 385041) (lf 385041)) (lf 3288719401) (lf 6376104027) (lf 3195163)) (node (node (lf 118209782145171) (lf 125358553464916) (lf 118209782145171) (lf 118209782145171)) (lf 1024045) (lf 141302345375905) (lf 3342667)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 8389501029) (lf 3506547)) (node (lf 88859811084653856798556166) (lf 53331750363153) (lf 136904768684216) (lf 109961363914776))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3c21246538f06194a38ec9a90849191e27986470e392b5622d844a95a7251c34c495992b2109a37fc6ff07652b4631685fc959f07341164acd83d60b4a565c50b14a62a3429049db87fe0e424dcc2cf059a09d44dc479993b61e62564c3fd136317bc4d88788958f033c08d49bd88220d1c21489bd0a3d2b1623b856100d60eaa561c49b084d2b064a289c8957f038c06f8638957b07344e14abb83d60b3a545c34715151abe357870f12670acc2e684268d3f24cc34f4ab988b617f255bc1eb0455272607385e305791d361b9853c8cfb18444e4874c8cef1e2c33b464d8c9a19f232cc65901052ad61b98ab38a1614e2558c5550bf12abe03d825a93ab275434f46498c921a7a556c0830e021e4c32b4aab84160b2a554c3d307a2185a553c5d5082217b44d484268d3b1e2c34e4aa587b214ba551c0db15430c1c1664a9f931613da33dc1eb0c9719ec115864b0d4124fe1168331127e1a7254ec3fd031e0e4c1988a9b927e1bba54cc3fd09ed2a5e07f82ce8df71bec1d94a95831e2a4e1478055045a2a4608d8a8f8d3e1dcc33c495b92b61c3a546c9b30d352a2e285851e949b180c5264a8981f61132543c3470a492a16023822c9507063c08a4a65817a2992540c0d1093a29f253fc5230b9210a253ec347085929ee18382ca94f3156c2fc4a7780aa046a53ac2d908ea17f2539c0fb05aa0b32538c07b02b129be067842894db174c2f64a0588e62812535c203059529a61af852e8dfb1cb431ec3b30c7a1bf2533c07b04b90c560f98315057529960b7814894c717bc08a878f14c31d0433d4a5f927e19da4abc59b06e215320ccc19912ad29761fe839094b703ec1674a5986f615442a44a578bc207dc15d4a55807200ec15f4a5383ee089a0a3c2ed0c1605bc0a34a5183ee08a238cc7a70e3119962ae81e70475035e00280d70c621e4c3324a4f86b215442964a4d8a86152413b85b089c7138c22346f7815209bc04546338c661bdc1d94a4b81f62732524c5a309ae189a523c50b0a4129163ca863494870a4c20185c094830e042ac837c947f177418785a309b128f6048808f066128ee2b4856d0a3d12360b9848d09c928e6208843e946f142c2ec853a946b171c3124a338ba217aa518c885039a246a388c78b0e21068e0b481a2945f177418c82bc93c327844094a2d945220d2515c2fb10a128a617789de944f0d642934a258b4616e2511c141017d1be637c83b2944327643fa4a1f8c0e1fe2322c6450e1e10a250ec87505de228417d8a1b8c0e238250cc6071135285e2638430942b0c9416646438c861bfa509c5a30b7d284626b8624941f205c17d82ef10662836303881a94170a540454a09840e0c8c16449ed85b615844f64a0790ea0be44104a05880e14224ecc2fb05de2762501c5d50bd5280606d8047025d27fe2eb85ea93fb0bdc177885493f725ec3cb49f9847a06dc11f4997893613da3a9c9970ea527de103808a93eb256421449f388d617fa4f8c2fb102127be17b82fb10d527b623b860093d722144f4c2fb1245279e0ef823a93cb221417786071161278e17b886893c30bcc4efc607107124be2eb85e9125e270a4eec5950a51276e32287870bd527663fc86071021275e105823a934f11d44d346e78ed21b9a4e5c5d313952756324878c93a70c044e8c86f139f181c44349cd86f611324e5c9c109ff1d242f441a389fe068a4e4c7730f3d271e1ac852c938b080c16749c3853a0aca4e0c50b0a4526fe00c833b067a0eaa4dec74d0ee61c4a4ddc26d137305ac04549338c921aca3a4c9330e9126de2e08525136b1db44d9c79b0e9126c627b86478c8e1cea4d7c411085125064a08330935b191c3c485e8929f0cc436bc94f0dad26ae1bd85488cff1e5433f4985930a1c3a352c7950d4926a649c8786917322e400c49a78c5218024d2c47708da240a4d1c7d711ca022a3a5c78b0e95227e44f87c90031268623b84611219267e2a785f8933b25ec39b499b92861a624ccc4570bf9265e3d3876a8d73045435c87a70ce516762ce899581060ecc32c87950df113361de84cc93270b2c16781750209264625d8430931f12e4218498d8a9e17ea4c5c6d50e7f1d0439f498988de17fa4c3c799130b1e6c39c498392961db24c0c97b0ed5257e19887a592be1e924b6c6d712da18923abc78b0ead1b0e32686c292ff1574294497d893a0624279497b8f4e1e924bcc28f066125de3ab878b0f5525d63c5878892e7154c2a24971928e1e124b7c5a30b7525b632687b092d71eac35ec78b0d7925a6105854892cf10fc4b2c7ab12c71e2c38e4961831e0cc24afc7a70d991ade32686b692bb1abc4adc79b0ce9256638a86b492af068404547798ef2173a4aac1bb0a51254e041805b0cae1e4c32749518dd2198604186430cc1128625084f2929f17b43268790929b0cfc21447158c961c524a5c79b0f31252616c846f0bf9251e3d38752928b1b344a1c7a70d7125063c4893f8f161b4231cc005010618d43ca86588c6f001431c8636927b1dcc3a6493b8c9a1b5a49cc79b0e1d24de00283b30c6e1e0c37d46b18c8e1ac249ac79912671e6c3c349318d720af2497c787125b1e6c357492b833e065c04543bb8776006226cc1f70a76172c15d430d81ce1102075c0eb09b20c3421f85cd057924a61ac842e924f22c4492c2f110d1) (q (ReplayFast.packedGroup 6 0x116c228854d09ca02242d848b986120a8c45c83ef07da2c7c223818f051e23a45608330917317741848015002e0a3c45c8b4d8d7e250c35e87250d9a1eac2e083310c4a0fcc0c784d10a0a006245cc2a3139222e25a5c6170c0618142cc800c8fe70bc43f94b49831e2cea399c015002e1cca5a3c6ef0e7e2cea5a2c2f110a52d0e520887496830cc436686d10daa250c4a3897b0cee1bbc39f8a3f115e2cec4508555167a28d43118af9167f166c5924b3d93920af43eb88a8967701541fe8a7716730e4c59bc42309ed2cd60c78978966701541478a87151a08b2598c85305e221ba597c2f110c12c8e4cd8226945f0c642ee82a30dee207c15d48d190de2336179881691930bcc41847698c2e180c3028599002e00543b448c58c2e180c30285991183005c00a889e917b005c00a87589173185c30186050b321bdc00b801501b61d8419e844c916b0bcc413487380aa29723c1c0170f05207e0f9881e90b3005c00a8766907b1c3439b842d09ee0cfc1f983ae903f07bc55f47fd8b821a743b747eb87ca25441bc47db8fb62054178881a8fcf153c3f1c52d0a520f5c1b447db85e60bf442a47d781b629023e9c5dd05751f46141857913291f3630480168913122426287cb8c1200523dfc29f054218da3dec7b907ba09641ec84348f730f6c3dac3d708691e9e09e832505d91e6e2bf884a8f2b204c0e6882c8f270a7415e478b853a0aea3c1c0150ef51e0619d84348eff18c431b86890df616240ec477d8bc62c8a00cc7df00311dc63f787708ed31ed43b447678fd61d9a3b1c7c30ec51dee3eb88b88ec31f6c3b0475f8fce1d7a3acc7b90eb11d163f187448e831ef43a047338f7e1cca395c7d10e551dce1f68a2e877f1f4c1df46cb806a1b2a19ec04506790e061f6838086fb0fb41be437f87da0dfa1bcc3e506f10dde1f2837686eb0f941ba4379866a0de21bbc33506ed0dd619a8374877f1f341df4017802e0efa006c00d077d005600a83be8033230400c477191a200623b4c7fd00311d9e46680188ec721cc00c4761917a00623afc8c900311d6640f80188e8b231400c4741907a0062399c85900311cae45a80188d971f2c00c43b98772006219ec33d00310ed61da801886770cec00c46418d96190234bc6cb0d2d19c6365867081071ccc04140058e66001231dc7690c7519563b4865488371e0c20d46938f061a4a346c7830d1919b63c1866c8ccf1e0c33346e58f061b92289c7950a251be63ca86f88c6b1e5431a47278f2a1d9a370c7950e551b763ca86dc8d931e5436446578f26195a36cc7930dc1059e36c81668d471b6435146ef8f161bba354c79b0d51198e3cd86628cbf1e6c32f46c58f361b1204dc74101351c863a087208de71d0437946838ee61a0a133c77304cd1c963b987708e171dcc3ac46f18ee61bc22b7c7a70add12163d384848b9f1df42e747098efe173a355c7810b9d1aa63bd85ce8adf1d7c2b746838ec615ba331c7610add144e3a28512890b1c94242465f8e4e121220dc7090835196e385841a855b1aac15642678d52099a0b3c68302cd026e331809a8107197c04146578cae020a31fc65b0105001631f80048c7718ec00246418c8200124fbc2d513ed2afe01c8abe81d7178c0754953806e254a520c45f139928be19e8a40834702ac0d146f7854628ba100c03b040107f601d81fc81db00e407641ff807607fa20dc3370835144e19c851286a70ccc1a944e187ce13821a8c33306a1016e01b805a80b300dc02c4057806e015a1bcc03d06f10dde01e837686eb00f41ba440587c61012078c03901e103be01c80ee87e30fc437b436986760da2037c03f00dd01b601f806c88170fac205440f87d6103a206c3eb081904160208104820f010408341038082040a10bc043042d085602182148433010c10c44e587de13921b3c33b06cd0dae19d836a86db0cec1b645af87e216ba2d8c3f10b610e0619e838086fb0cf41be437f867a0dfa246c3ef09192c7e1f783eb163d2cb62d18b2b8a1614ea594c45111d12c9e0f288ac964b0dec2a14b238822039c21f465d8cba020a522c005148a19aa31ac63500092c8602f8234963f1404476464389361e621d9c3b30c861a5a4ddc0a913752c7617182ca8f331e6430847798f4e1de258dc0c50c712c6619f8424962f189458ac97b0f092c4e268844687bb0f6c1ee8258962311742254b0f83c608d2586c0fb08912a161588a8502652b9e0208043059125664528ae6926b28cc49a86108d5f033c357879b0f0e17ac2e385c512b20aca585c4df09ba2652584c42108491a163428082870b13c41c2843c960f166c2a646858cae1e4c3424b058b4622ba498c7a712612c0e348868b8f2a1a2a227c37b089d2c0606d8aff808e04aa32ec7690cb910ee21d853c95fb0f6c2654afb853a295a57cc8ab09ae22a203ac07502a10dbe19d836e8e3b104438e85ea95ef0acc34f82268843172421085228a5707942954af581f6112a579c411084d27de16682cb01ee27da578c59b0c452bbe38c878495db10442204aeb877a132a574c3fd0b812b9e3e4808a95cb036c571c4d108952b860ee824704a92b7e12381b889a7105c269843c95bb1e743084adb80ea066c0ac46318f2618c400246df8f061b7a56cc26105752b5e0738116935316fc3c4c7890f161dba387c79b067e) (ReplayFast.packedGroup 6 0x169c3114be597ca173415482ab08520d3c31a4be597d22f445f28a7e97d306fc0e78635082a1de428d842897cf2f442928be5869a1be25f1c415084e10a45f0c49906a5090e121884397c220e23a0c8430e812f86177883497bf160437d4741801a005c00a874097bb0c2c5b3424384862f625b7c3fd16dd2f6e59d85be97b323a4443424b8d260802121c24304952f5e2d185d90c412f5627a8bd38b6e189a5e8c5770a1a14825e7c4130926109a5e6c5bf09da189a492c59f0aee16ea18ec31d0c49232639f86a084af0d5c2a88526849722c449288b1178e2322050c1eb04260844113824b0376095c12d80a105352f2e11381eb0a892f264c085ba978f23d4301860514e221625e2c0470235090e1218bc3918a229a3c1c00d0f052316177887a8f4b25ec5cf424384862e0446287a49783148c3a8874f0d6e1c5415985cd14dd2efe38a893d16b52ef622282ce9773185c5d9c57512dd2eae0f580db05a522f600688bc942700e401b8116918b284c17788c4972f2e5c2264a9586e2166c2a14a138c52033c14782ef0f8e227445188ab031e27f45098af91152176c5cd841101c2039454a88ad17662eaa54ac5db031e0a3c0e68a91152a01240278bb9148218fc19885a717771b344bd862697731b943df863705662bdc35681f10e320ddc21e4a13831e228c44e87c7051e033c21c8a13176622b40e68a91152a012402788a10aaa22bc28585a30bb22ed452083310d9a2ede4bd8b66976b1b943df8375056614e438586b29767156c2a788a1115e2ec62d18b469427033c4fe8a13175f2eac4564a138872063c451889d0f8e0a3c0678a910092013c50985c7053e0a843df863b0cde290419886cd0da225ec33b862515062eb626d80f094830c44189863e9427033c147818f1522011c0e68a951142117c15986b50d66298438a893d0e4a2a0c53f80db067e29041d788af07e6284a548ca91159d2eae45285950c0618142938529118206ec1ab8a9511412ea64d986ec8f4b1e945a24ba794ca05525a2cb4510dd2e962c9858d16512e8e2c085c0974321f45cfc30b14212ca643c8b28973b07242904b4b831e060c4154b45968a2b0643c86050c06185c5a5859915812d26147818f16920cc23d2c7a510dd2e6e2088a83087e1c643394b4787fa16fc3bb876f0eea19345a347a584861e925ccc9b50b752e5e08084e5088d2dbe5b785be96771cfc3ba47a597021e9459d4b8f84ea085a5c6c54f0a511e963d2828f0c5221fc43e830b0bb6135c4b68b8c8f4b2e3c3d24b958ab6117c2ff47a5851e220c2ec85a30616188c3d28b8c971f0a3c314887f171e2d2443a855517292d2636a873f0da21bbc33b8b48972b2da45c9c45f17230dec2a482c508992e3e1858b8d8c520cc40c7887e97172da422f8a59058a273259dc28f0c52224c0c7830b06621b3436886d512f619dc377873f16ce2cec44b888d171628444484b8b8aaa0dec5c4c603170f150c2a482770b612e1611381eb0a912e0e1bd8a590a8609dc2d882150ae206dc2944b818ff22dfe17787f496fb0314069893696f718844b2843c936f0a1c2c183fd136d2de624984990dfd2dde2688b7587e614125b9c9b30eda25ba5b8c3ff07ea2d425b7c7750e7e13da5b6c59f0df12dae37887250b8216fc2ba859b0a4e150c19f8371071528462ed8a1096d3117c2aa85fe96cf17642d1862296cb18fc372837696c317845b04b638dde1dba5b0c1f716bf142c29e4b5d88be29e25adc34714fd2d6637787aa918300344604b5787e617025aac5550a892166006885896a715d430b4b5189aa136c4ca4b4f809e063408d4b4d80aa08b25a0c11b022a013c55f4733801a1cca59ac415084d2ca600b8015001a1d8a58fc6a30de92b0600b80150ec523b62ee81f30b4e0aec1f6c96b0c45090e12188b105de2214121c24307da23a617788b287db0bbc45387f907da23164fe83ef914a0fba121c243110d1da62aa845f0bf1120e02a828f1539090e5988243114a229c3fc83ed07df2d2c46243ed8c5222ac0c785dd061e0a3c5a0424384861fd21f5c3fd009a0d241c9430996961da2121c3eb0c520c24121887f031e0a3c19886cd128621fc0c78309051e0cc443d82a313921b4436a86770dde1cfc59d887508be21f2121c629049a0fb418486bb0d7e1b044a186bd0d8a192437887210d9a1eac1f783090bba188c3128b3507d2177418487dd117e0a3c2d385a30b3e0cc40be818b0106197433086a70e621ba412184e10dfe1044073844106ee01541a083f70725090e151848305ce090c0f781ab044d0fbe59a88fc87db0c241518a57139218a42ee86f70576036c0f583ed07de2cd415183090bba0aec0f986f701c6036c52a8a57139222fc47589071226290414788d9066201540c5810b145e19743f583490e620e3c37586ed12f624e4312842d08fe13821f7c6cd0da21b544bd86770dde1cfc31186250b3613441f7818f0896242c59d85450aaa235a45cc3f913290fbe314844b120d0fb647e88fb1202063c1478a410662235436686d100aa25ec377862514ba13441b8844887d7185c30186050aea16641f58b4b11d222e21f5c30905460fbc1f583ed0a0a0a3c476818f06621b344a186f71392036c59448e98bba0c2400a8017051e2d3419e85dd05461bdc4e48a570576036c3b0875f03d6))) (q (q (ReplayFast.packedGroup 6 0xaca631c1eb14f531861ba86e50df5317e0df8802978307345e04c5d8a7614e40fa895106e9316e0fb8a570a7e316638586be973b10cc1ea84308afb15f45ce4c57882e106449b40e181ca038431c4c55854a0a9c31a4c538bc2314c2e585c914ae1b0421e4c538bc207dc29e875d0eb61b0c3908a570b9a10f2628c9810b71313e0fb822a989b19dc39d4c4b8e4a1702624c2fb10dd311e2ed84d70c4131162168bcf06822652621c5490a8609de13b82149883116c2fc495b92b6045a61fc3470a3e17242124c3d89a210f2360c7210d8130ee4c085be9587126c30887970f3a1e8438c87110e7e126c20885db09ae2b0c21f810b09e530e6508896b139130de43a8555110530d615183191867295c618c96b16cd30be46c837b120d2e762868b9c985b056c0b284f298570aa428786a885570aac20a86a88d13143428f431585460c5218bc2a301c60c5a2d0c6310d110a0614085a09853089c613c1eb0595309637d850f0c6d308e3db881d132930861b88450983f1be418f8beb13293076108854494ff26cc49c834f039e29fa37ec59f0c45129637e84a49837128c60cc5850c21305e1f183e709e1301619b833308492f965f283528307143c0c14bfd8aa214a25f3ca1317c22652477c8ef11861f844ca4095812a210a5f1c0510235207e15d881f05791a2634481da812b02545ec4bb9831618fa472c8e502312e9e177888696ff01240e7822c96ef01dc0194b2f845a06a41154aad809e2aa6100822a8b4316842dd48e5975608aa18bc317057922d65e88be70b021be2401c5810aee147437f8641082a030c21447f38b7617041328783955a1012143c8f9002e003400a8770812b025414343098c0a0282143c8a7165e180c30288a7116a29c4050424387e61402050c8e50f05025605080950ff2200c18487f2812b02841218095114a180c30288c10ba217ac3c687250f0e26cc3c886a30f0a1c6430b83ef155215d42c98855115a0a1c0e48bb90b762d341138521115e166c45081eb0b922f2c2a6837106f60e74454850915f210f22c3c0db157515ee2ea8a38812b17bc3c2878d12f61c942e88095019e15ec43f86170aea161a517c6030c0a2ca22c3c28f061617045bb86248af7032406785d10bde1e144bd8bf106361e343928787136624e43c78bed0f8221c440b815902a6185c038813517de121432c85870af622042ca8852812b17442f7878512f62fc43c8864d180a284c18d80950cc21cd432c8787127228bc1858be117e218943118bfb09c2167c2088be2945f17bc3c2897b0ba20c6c3c8864d180a2fc404a878712722f844d9818f145d298e2eb886c8143090c5bf80a0863f0c8418f8658830706fc29040a18ff2179443782e3019e179431784e70f8e228c51987910c9a301c3c389390f0a25ec2e88c170f8e228c5d3828f14661e443268c070f0e24e4351878512f60c1c18783110626290444486df059a028406d818314c52e9e1478a330f221934603878d0e4a1e1c49c86a30f0a25ec5fe894102fa060c5d34c17928205f40c186250c46169c0e34ba78ba216ec2d381c70c49028645285750c0a180c46083c10f8e228c32c85d1113a206c0e386210b46167c45786f9082610a419f8be5014221542c188ad06a614bc0dd8b4c8143028403d8ba705a52ff6188828f0b8216ec60685a306260c3c1478a410cc21a4c383840500aa2d3411581a904012dfe5fe8b7e96db17045b684030cb1144e5fd84270e5e144a60ac227003e08aa609c49309e5304601c80370231303e1f183e90b7d30361e283c30859250614789410bdd302e14085bf0b82099428e822697d30f8c1f384f497cb0124013822c97c71cbc37c473187f21264278472f884e0f2421445138c7a1cb425341c797f6195c32e87290e62138420889af084e0f2425340958ba217ac3c8864d009e046c04b8095022e2d3c03f878712722f843c2897b180a284c3c687250d46170411585bf045a15a42d181a9038e173415182ab0852080401386350d21071e0d48be112f6250c289872f0e4e2fa431a8027038e10b41e6858a8e5f1a443978be30401144e0d4841501be10a43bc82010a3a144c3484be3863227243128bfb09c12f8619b8333085128be08d804914ee284c32b86db0cb2250c2e88be5145e2f8c5538be1135d30262a88b82980f013c0c5811a980b057418e811497fb090c2e885eb0f2224ec3c2897b06160bcc17882ef0f8221c440b885318022ff406180cd02b2054c03d8077180a18d4603817d12f1301e3e08bf106361962602c1a70ec6050c601c60316512ff62e885eb0f2224ec1858c010f0a25ec312864d17fe2ff2600c28d03160cc25ffc17d02ca04525fec5d10bd61e1c49c878512f60c2c3128bfb05de21c43e0862317e217945fc831b0b3e196432e86f90e62138455383c9135d2fee209847f084d2fe6273862e97ef135c078458797ca030c06685870c692f965e78be497df06345f744858826124c26a848497eb104420a8a4501e10c760b2831c97e7195c32c86db0c6a1054213842907920d4a0aec15d02be18925f8c3e907ce18825f7c04f0522100c04d45878552161a5f1c11502362f3c5a780490cb2197436e8be50cde2f8c0784bed89b60c722c3c1bf0a1e10843bc457b850e2db42bd85870df12db62e085bb07f22db218dc31b17d7) (ReplayFast.packedGroup 6 0x17fc58688af0a9e22b42ab883901f222242be832d0c36167c14783fd06220c4c183889d136612042e08581132a145c64884f50e6e1d0c38c86a3191e148c5a6822d044e1fe41c381eb09a60b4407d88a899230cac18245178d261b942e4850f0a2e146410082270d321a8438c86f30e7e0e2c1c984f506f2011c02a817b087e1fe4633c0db026112063e3830511462904349866d0dca1f6c45585ff161a22bc2a788ad0aae20e407c857d065a186c2cf828f07fa0c44189876b0eee1dbc3ba87190d461bbc39f84f509e205ec0c787f918ce0de424085c90a1e10fc10080db0456011c098448193661f1c44e88a3192216044ca84810d5210fc52ec0b901d90cb614783fd0f8e228c651832d14ba1dbc3ba8a410dde1cfc37284f502f6063c3fc8c67188e0de22bec28f06220c4c3e3889d1146187c651876b0eee1db43b786a313661bbc2be8053159e21ba2bec3fd0cb23194352850d0afa15dc2b78cc383060902586c383060a0c4418380f911121f6c2ff88ab114a1f243e3889d114614cc2d185d906fe330c2688af918e2112445380fb02021fe41658bb103d620e42ae8207115a022c586850b068e02345a8853b0aee1d544d98688998717642d183fd065a188252ec19105262f6c27a432d8f5e1eb439f872509ea0cb42df43058fb617fc45587c7113a228c18288390aae15842ae88af114222b42d185d90a160ff452e829305062c345b387af0f5a1cfc38587250a7616e40f5857719862d4419f834709e2229c662c491085d2c361fe850b0b020d0c51289b50a3d297645086c987fa168c2df8bb70ed50c1607c88890fb617fc45587c9051e0c14456854f0ab622bc1bf88a10b46176465a8ca30ed61ddc4bd893b0c4e25842688b0d0ff10c1614780f911121f6c2ff88ab0c1a1f1c44e88a3060a1b242d185a70b3e22bc2aa88a107fa331419886d10da61b5437787250e7e170427b84f50b0211fc26b84db14ba3192662c7db115617fc07c88890c1a0c140c787f902f628444548cb781f604b2633c391008e04ca632c4d716a21fac1a1838a8d930a3c455862709a22be436488a107fa328c3bb876f12761bbc4b083310ff205ec07d844902620dc402383908d93136c26b828f0f8e228c1c18555115e176428586c90b7e1dac3bb8947127631740c883308d930a3c20184ed18ca3172182c28f0f621ea43d6893b0d6e1a8c4d9870b0e4a258419887f902f606040c48191060a16fc65183f31142155445785d90a1621bc65b81cd159e148c0238c66860b1f1c44e88a30b46169c457863f0cb2155436488a107fa17042c18305039a2b3c542804d183f1efc15940f98fb617fc455860d0f8e228c2ee830f01f214cc2a785550aae22b4450883907fa0a3c60f87b10f5a24ec3618cc50e4a0cc406d85bf0b8206040c481910f26169c2c18cc98cb21b241824c1f851e22ac45083fd115a0c3c2ee87c7113a228c65e85a70b3e307c35f89430e4a1b342e083310b0206445a88624983f167c147830f0bba1f1c44e88a30c4a284426d84d5183e331406d879310dd307e1fe85dd0dea1ddc2e08581183e297637d80530dca0de452e4cc59276258419887f902f604b265ec30f0bba188a07cc30f0bba17fc45785a3197a03e42b0883903ee331c29d40f9915e168c18785dd0fb617fc45587c911420dfc1fe8cb5198e331407c8c710ff213440c78627133a13d2663c7570f562d9a662c8a711420ff465e85a3061e177429d81eb03ee20e42ae88ad068e2d9c661c7a90f5e1eb44d986f30e4a148c1c985bf037633060238cbf84fa08d265ec30f0a162d9c45687b10f5a1574361870b147e20e265ac5a3115622a457c8a4906e61ebc3d687210e1632d207cc7db089a31c407c8cb99972139265dc2f9103532e62588430996f22bc3e4837106fe14e42ad850b115922e620188b8996b10f4659c5c90a7132c60738caf9392173421f4cad928e14e2655c4c7103532a60e68a4696fb124c24c8b7c994f00c41b44c8b991621ba652c5570bf5322e17c89fd103632142c88c8a8ea71d4c2df4945866225143c9498b93160cc2651c3fd0b7d32862c185ba993f063c3fc846f0861322e45283ef0b32322a64ec3ef10a9326e49c84269933206c17c886e992f1db44d98c908ea71d4c29c4c958a72324e3ab87ab188d32462908c8f839a21ba642c8a50c2e12d42648c84991b22b40dd81c5171a165442a4c8b896a2302644c34717811f6e3ed862907de2154643c2f710dd1f6e64388a5097a130425688c10b221f6a643c629190d2f060678bc0990f229430b86050c0612f44604c858c062302641c37316f531d664183ef0b2231d2641c6170c0631d2640c18f051e01541fe811b0cf219dc39286d10e7616fc198861f09e931063148c4098eb22942588c7498a70dcc6294c7f94ae2514198475b8e421d6a5d8c28f031e2ec263ec5a318b531ee1168a8f023131e6378873c98ef0a3c5a64c7589862302624c2f5189131ce39286d298e3115c2234c6f83aa0aca4fac01f004227d2636c18f01be18d43288c6d06621b4436a86770e7e046c27a809307fa016a636c26105262afa635c9c90d821df2626cc4d09e931a614e830f057926f61a3850b0bbe0dcc4de89af0e1a1c4c4a386f10a7216cc1c54c67867e0e9a632c3310e161b4a5e0c1cd1782172c2e489f593ea)) (q (ReplayFast.packedGroup 6 0xc1436686cf0da2250c4bd892d0cee1e2c3c98a370566046c06d81a9003e11242688c6c860b0c3c0c783310a2e0a4c1824b0d991602dc16b8889061e17743ed85f5153a0dc41bd88af0b4628dc3d6870b0a720be4285881b115a131c4944a9d889a31c40bb8cb8946f0dec2becb67115d0c162ee87c7113a228c18287430f622f54268872909ee188c2d1859f115e2d441bd84990af91ca62db8622860b0a7444e88a30d6e1934361878b0f262cf445781fb157e032c159801f0235027645080b70fb622a457c85db013a0dc4182828f10720b6c16b87f910de2224073830f0f261b0422143058f92228404e83810a660dc445485db0fb62be405b88ab0f8e22744518729114e104421e87230e361c644b186a312721cdc3d589510e620c3c189831111120b5c16c8abb107221bc3fc822d019e013c5e783048e5322a43ed8c8b15f21f2404e838106e2176c05b85f3115618343e3889d1146107451b830f06260c4444482d705b220e443787f9031e2a7439d84f509e60be420183f90cae1ca425484d3082e2dec391859b0d462f2c55dc0b710de0b5c41c81cd19192a760c785db0d62258c221843d0b9a259c0278049021a03840de82b2946f176c3ed88ab0c4a1ec449d8331031232ac64f409d991622a42ed87db15f202dc2fa85f31156183404e82db05b220e44378889061e25444e3c30f0d7a1d5c3c58a3f03d61524457409d91561fe404e828f10720b5c4378889053a0c3c61c49858d7a25463d58a10813b22ac3fc818f12a20cc4187888905ae20e443782f91036261402389670e7613d427983f309220e94016806d014602740ac498591560eb41f984f50e7a1c942df859b0b46150c45749678d3a19dc08d82b1045925463fc86d10daa19dc34e873f09ea13cc1f98491075a0e94023802d0232039c44482d7107201b4437822d01462b3c0dd8095138e22b22becc71114d0e3616582cf060e036c4b3862685a32e34653852683fb1b3419841b38b2a15f207cc18f07fa0a4c02883310da21b5433b86ef0e7e046c59b838c816f322c07c85f10fb622ac3e3889d114606cc1688181031e06240c887f908ee118c23788a11152229c1fe84110c261df431f86590ca619fc0fe80b70df11df618885a7050630ec313461389320d0439885cf930a109205bc5db092613c439b8719090a28e405b813683fb10441fe859f188e1ea43d787ad12721bcc39285bf03fa0a3c1c98429003a015a168c7c7113a228c16883fd08060fe4450847708be11ac3fc88a9114e104451b86cd0e6e145c27984930c26173c4b187ab060a0c4c5e98330860b176c182899506ee167c5bd45cf9142117c45485db08d6229c23b87f90f8e228c2e78a3906ee03944a846138bb61f1c44e88a30b46184c3d787ad0e421c2c3be8a391112036c07289950a222aec29d4a3787fa228422f88a90bb611ac45384770ff2100c3e388a30e3225ec2e78a3901ca0c141bb86138b46311a182c6e90dca198452085a70c4d0b4627a87370e861cf44a1897b0d461c94168859b0b4622bc2a281eb060a20e414782270b8206ec2ba8b8d10de073445645cf88be11ac45488a70bb60cb6208843c860b07ac10588890bba0c3c51a82ba85a313d43a1873d0e4a1cec377864d0e6e25ec4a386270b7e0c3c13e828f0516222441c885505a2011c18288a108ee11ac3fc88a70236033c4374305872607f44538457188e22a2168c23d047e07ac10581e5115e28dc45641fd8b7e0a3c41c833f068e07f445641b3991603e42f887db15f2117c22b88a1114e06cc19f8347115a184c29341fd8b7e16e414585750a5621520d9c8a3113a1f1c3ed88ab191603e457c845f1142115c45384630ff2063c2f88305065a0ff426a84db09022ec441c81b30de224f439283930b7e011c13e828b050608fc42a86590376079445a88ac836720e42ec83fd031e1f1c44e88a30da61cf43d6851709ee18fc32c84990d261be45b38511060e0c3c4448b0d0726011c0d9853b128e1dac2df85b904fa0a2c2bb8a9d047d06ce33c81eb03fa0b440d980db0b9e107c08a4b0d8a221bac37789470ede14ec2df85b903d609f41458577046e2a7659388548ea7251c3754481914622743e3832d07fa136c26b88af09021b4c39e84f70932145c3f58b5107161bbc3b785bf0b720a3c14585750aee20e442a88ad0afb07945c6451786220a0c19844818de21c941c585bf05061faa196c3fd09b6135c2d185a70b3e1fac5a88499068213dc63c838a860b0ff40c7829300a20c142df85a30c3e22bc1988a9d0da60d1c5b588ac860b1ddc3b787750c9a1bbc39f8b39023503e63ed88ab0f8e227445185ff060a0cb4450855b0aaa158445688af1072142c2d185d9051e03e426b84d50902100c3a985bf06ea325c372857717bd120614785d90b46142c188831314823174372894706ea1dac3a98925117103e62ff832d1142155445785a30ab622b42858305060e03e444485d90c421eb43858c270a750cb618287db0bfe22ac1fe8b0d115e153c2ab88ad10720a3c2be832d0322014c27a87430e761cf435186ef0e4a08b41c9851d0b810cb63ed88ab0bfe0c1458688af0a9e22b42ab88390afa0cb42cf828f07fa0c4418987c7113a228c24087390eda13d427885c1092216044ca8493193e229a240c7c7060a228c52087db1156) (ReplayFast.packedGroup 6 0xea20b7c8831a02220205ec0bd02dd34462ec85a30afe342c2dd83070ed60b2c4a381eb1655260e2bf849b0b76260c3084d0f8bb20c442d686229a1b0f4c2064abb8312127455d4d0b8afe320a684c49b09ae1e7439d87ab0c2213c42d98c4686df0f5c1b74c938516218a1c6c4110bbe135c64985a303d60e32649c5db1925341e1838a48873f15842ff820b047a0e7c6784d059366291a681c7370e3228e2680c57f148d33fe2ee831f0cb233f626d862495772aec279421993f2086267bc57f19ed33ee2ec8b2c99f317fc67c85fa99ef18442ec8cf699f311c43164cf78b461e5c4a38b2a9927168c6498b2a985f0cdc199842a977b063c53b416f82de04121cec545073a1532404c54106fd08ee617880911fa21246448910814b08dc052823a8ae70b2c13c85730b612c8e1058bbd164533d60f381df067a1522679cbbd19e3082c45ec5570a91209641288bc949b185c2f88a4c8b9f173c2784cef8a9e18245c34ced8aae17fa675c7570f56176c3104c9586e6176c26b8c950b922dea674c5d114660c3c58b4ce788a6263a2a5c55906f6152a672c60719c7182c143427384e609d40dc4aa587be2a92670c1cd054203041594cdf8852172428f48038a3a200c20984288e93171c2e587490bd933761fe84f0984b14346124cdb81f611642264cd9844e27542f64cd78c621b6c1a847498e9214824ebc2d513ad33560998169025d0f2e291852107960d42669c1cd0a49333e45284b5199d334652c82771649333e26488c0999b024c04784f49997115c2ff4cbd84fa08f265dc45708611f4614985850fa131661b984428c7307cc0f786388e470cfc02383aa857f178407383730e4611042e685c9057e316429e47238bc21c8c38f86c30e160afc2e5853c9973178431287b10f5a1b0c3858a3e996b15fc28f4caf831e126c2794cab94221ec43d786c30e4232ba653c5cd0881327e312899d09e5326e22b8c71089a05dc2188c97890e1392648c5e101ce0dcc5764bc99792188a647c22b13360b02646c0c3019a18d2645c5c116c72d8c1c94c8396ce168c5e44c7f8bba15242a181eb0b360fb43c54ba98a3e2ea41c54c7d8aba17fa636c939084930ee2bf85249873153c2ff4bdf8b46271a5e9c0db059d2f2e2bf8ca897630b5c5d7c55d0bf52e1616b8ca49707105c26e85db0b46320a59ec31116730c4c4ca4b378ac227ca593c5a70b3e2652512c3fd14492c8e2ab854a961b09e41934aff83d614fa55dcc9b0e712ad622f8a378ac217fa4cbc57f07fa2a2c4cb873f0e9d25160298401128a2d8c2df49c796ce25dc29f4987816603b24a2c37307210e1639f838508491f6e308898709e11f2633680ec8f33073411346b98bb2168c55945f58bb6168c55a409d813a312445945f3860e309c11545938b861e62240c62512ca110a182c21105a503e61b485930a5102de1fe84f4813b21bc6458a3711120c3c2ee87db016e17cc04e8305087222ac1fe85f50f8e03e43fc82db10720a3c24080db128a1e4c0c0818903221afc40d86f10e4a328c2d185a7115e1fac50b88a716d60e2c1a388ac8903027464580b701f21fe416d8839051e28dc444830f0fb617cc182843911560ff42fa87c7090205ec0c081910d721afc37887251946168c2d387eb15fe0e4235cc29d0bba22ac3c58a5703d622bc571857d0b361512240c28f053a0c3c2ee88ab07fa1f1c44e88a318fe0cc445786cd0da21b4c36a894312f61a743778b6b0e7e1e2c65e88ad09ea07cc2cf8acf09b6014c63240f9946e2224645830f0bba1f6c05b85f3013a0c1445585f50212063c16e89c713fa2aec45380f90366036c22641b38d721e4a07cca3711120c3c04e83830fb622ac3e4837106fe14cc0d988ad068e063c1fe80f907161204377873b09e92aee64580b70bea10c42638cba938f322c05b85f5138d28de3ed8c8b016e02742fa88ab05ae0b6441c886f0ff232044e3c0cf018e229c50b881a860b22ac1fe88a915f20c1441c828f138e222416c886f0ff2063c02a84f512cf259c39d49c791560ff44548af9060a20e414785db07061f241be830f12a232d435e88af10de1e2c0f585470b3615f6313898119450c162ed82db05ae1fe44378889031e039c18784f50f261b0c3a1409d90de02744508c8b016e17d42f9857d061e22241828b91115d0c16450809d060a0a3c05b87db115615f4187888905b21fe451b89fd0f561dbc188831308721f1c44e88a30b4617642df8403138e18fc3ae86b70d462aec5868227045a07c4024863701822ed2586c9fd191602dc2f987db115607341588bae946f228404e83050afa0c3c444869d146e22bc2ec85a30eae1ac43ed88ab016e0b643fc818f06260a3c21c87c7114627f455d8c5d009e259a55dcc8b016e17cc2e5850b115a1654294852703760d6415980cf114d271e2ec85a308060fe462e851116a218822becc8b11420274182828f016e17cc3ed88ab138e0b643fc89610d9a1b444bd869d0afa28de645828f016e17cc1bd8abb1709271e147821b114222242ee829d146e2c344e3876f0f562d9c4578b83115a07345e6859b0a8e07ac59182ba961b17741b8837b18fa22ba51bc29d0bba0a3c63f8331115e1b441bd89c6860b322c05b85f50fb622ac3e3889d114620e416d82d70ff222240c785dd061e0a7458688a7019e)))) (q (q (q (ReplayFast.packedGroup 6 0x25ec2e88622874709f410781dd0c0e2142107c60b048e35bc12d85750b22174410788511416081409e892105da168c1838bc8841f174446788f70fda17a43c287910f1a250c35187250b8216ec2d385a3124206e40f582110456305444d8093061e0aec160894f18aa056c32c410f8c16091c6b781e10f6a181c4e582051ab20e8c183810f037206ec10782590aea1ef4443891d1246174451987850f221e1c3c6897b12761a8c4d9872519a61fce312828f06621e6411685c1012e05741c483c309da1fca3dec60b048e35bc0f089cb040a356410787b50746043c0dc81bb04b215d46c3860705f622042ebc3070ba218ac6a18935051e253c3b787ab092217040bd862507e613b4268850510fd0fc66ab857f1269083e00883a31ade35ea087c3a3060e272c1028d6f1ab2181c3da80110c16091c0f081eb036e083c108825504b609f44dd85751aea05c4045810f110e2474491889b0bae1e644cd878a821f0bec442886d0bae17a44a787850f221e1c4a186a312960b04115810f0c221fd42488ada874735bc30582470f9a0e8c0db87b904b50e8e12389cb05da004430587cd040a35bc3da81e10f7a04f4262815907e21514218843507461592102c20515bd35663038d5c9417004457082971415272e123860b0f9a29a43038d8900f613143dc843504b60cfc0dd8d59123a272c4904d598ba2179c6ac87869b131ed430389ea9b0f0bec4424d859102360e17d891c89ff13fc5234b9d9ace0a3c64147b58f6a11ac5ce4d8192f628426bbc28f1aed358e1d783a70aaa0e023dac7b508ce2e720f0c1e11ac6096a6bfcd6712411ed63da846f173935f614788349aef214444d891d159624826adc62d0bf11ed63da8d77048e0bb405e86071afa35fc6ad4a6983c2165c5344d5b9aaa356c1878d159a2a226a6adcd730d9a25ec5088d5b121d35fe1828d551afe23846b6890e9aff359c17d8d2e9afb091c30587cd04fa1ef23dacd6f0f6a00446bdc9bb05d235d26bcc7f510ea2d3441a4d5b9422356a6bbc457173935ce6b983309aeb182c0aa8609098a005a6b1c58f1ac535ce0c78d188f6b35bc123860b04b2182400b84c50f6935c61be854c9adf182c03d87cc9adb348c4904d6b9ab6243a6b4c60b0f99359e17d88829acb25ec52445918b32164400b4481909220fc4238837109a1fc426b837301ce12026b1c597002d3586424883f108e348c4264d5f96ce220a6aeca2b1069356e17d887c973b182c5ce87cc9ab326cc61d8d5785f622026aac9171aa70bec43f4d5188c611dc1be4d4f80a6276a6a6c3190fa52bae1db8aea899b0edc266492988d624a26a5c7490565200e0678c6f10060aca6a4c0cf084d351e0618b349a8b135431085b309e127562f789d51699350e3a589750a42170c2f44d41962a28424dbc347136d34fe03d82589a7b01dc12e4d3b831a013c08c4d399296184269bc24504a934d605981189a6705c40a44d1585f621b2634c65d0cde03c2552cb8b11fd2a4e0e581bd0c6d1a16342819284d309a448e8c89110d09a66348917110e033c13481bb03d20784549877102f633940a084bf00f60552134c7ef11f2339455284bf0b2e2abc533826905d624ac0aa4cf58b2e14ba634c887019e3202546ca8d150d318651a8a5695bf077456f4103886234546894009888e05dc689800902052efe2ee8c68928b0734644881105b2226c55e86b5177e1aca3f9c03b0fe5144e5f0851285230a444a249b7839226da622c33518c12fd619b8bf48e3b175438e4b238aae2c8a5f9cbe117e530be6178c448fe7303c3f941c787ce071a289c3e70a2511062ef8440926f0ccc49b4b7187ce2dc207cc0f906d92c9e1f48b2691730f8c45c4639807618e2658c5e3196113662f084d881c300e40704c5b8bc2316a4fac0d313e92c2e1f38b0a96f7176c5bd4b5187ce2d42632c5df18c901960f3806498c30f9c6304cd78666335a62bc33718ad2fd601c8bf49847208c61149b9853226e2525c46114952c8e16b8b2299a3154c67a4ba78aa23342590c297164123d616b8cec90bf0bd45d347eb807a1faa399c85f0e65230645288c090b323d442c480980862022672c60919c91dce0228772870301141c0437f808a0dfa458c09d1161280614782268d57272436186aa88830dcc208850b068e148c3a3874f0e321bcc2208a01071d34c61ac8432834701ac09983ad034604ba52fca5f02290afe0fb82be9a5f21d4691887c9a5b236c69189089a571b441984d0d8b22185a635c4d718d532ce1b98c658e32251c659844080cb157c1ae80651a1a14c25c3c20b170d314662886269643078c5904c6189ae13546304b878aa615223edc3fd0afe18443ed879d0f3e1e8426d86ef0e4a1cfc2dc84f70b3e169c0c68c64929b17244a6852c9007070c40145738ae6151a4c9c29913250b462a18b87076e15c4168437d808a0df2694c20706460b2a693c73f016d349626b80b683a307442c18a469a47168c64a4d2181fe1142591cb230bfd347e1ff819109ed34761ff84f49a3705040ab474d8a161d3249bc343069624da0bac2cf02ea0b2a0bcc17908a134664088d1785f61fd265fc1bb197d345626284b30019344e219843107aa0daa14cc04100860b3a052c237014a0a621d4c75b088100ae11b802b0479017e14b805f03c608fa032c06506ba) (ReplayFast.packedGroup 6 0xd3c61d415f8582171c15c40af8b6204141028d6f048e182c05781b90f9a0f4c436811d8b62083c08e8885021e01b40dd82050afe04140af860b048e35bc0f083f10922097a0dcc255037209ac14d425f80da083c2bf828f0b62183408781b7023a21ec442862b0bba253c3218bc902f621fc2cd839d0a1102be30582471ade043c036820f0afe0a3c2d88105040a021c3e6840f07b60f4c0548255037606dc08e85450a9a21b40af8885074217744a7817b015d02a6054815884a724e44d98cde849701541158a8f022d083e2d8860b048e35bc0f08880826b35bc123825b036e083a091c4710aaa0eba08ec1b70245041603682fb020a091c087860b1ade078410881b903760814036860d110221ec41a857f024618ac44285d10bae24d432187cd0596124443f82e3033a2812082c247042206e4102860b1ade078408285b11102048c41a4105848e041410881b904a6043c3058d6f03c206ec102806d0aca3074137829b015a0bec1258880820b091c108820500da043c3058d6f03c2041409a837d023a159460e840f04f20c1416580fb05c504d608282471ade182c1088205021e078403685490aca047617d8484820b091c10882051ade09643d3806d0c1a097c082837b0a9a103c13c8a4b1639041609a867d048e1e9c6b7810505d2055a082c21100260c14165811d020919f6123860b0cf904d6123860b026a19f61ee87cc890b091c12c8211037206ec1028881090a20d22d8c2fb00d90dbe3d48622824735bc087806d03760774005860b048e07841078253090a0dbc30685b10aaa15142a4857106f6005c1ee83d319f20b7423b8d63024605622d8c10f00da06ec0ee820f090a15d417d815f8f8221c443b887b1afa21b443a85dd061e2a1c5e487470ea21d2c2d3859f12f624ec351879d0c4a0cc411686111836057c23f808f132912162ba860d048e1e9c12f82fb10f635f443a8a870ea21d2c351876f18ee16ec3fa859b133635c212fc0130aaa15142a4857106f616c413c8cf9060a0b64082420f821e182c1238d6f03c207740dd806d04b209f4107857f05f621ec12f830704da0a6c056824b0aaa15142a4859b06f62f241b6c5db10f9092e005824b0f99097e13e853303ba06ec30482cb148a0b6460e8555186e2a346bc424b90f615fc1b6887507c22a1c248867c841f091c6b7825904fa14cc087860b037601b43e68609148a15142bf83c105f61f04438887b10da30dc18785dd150e2f243a387510e9625ec49d86a30f3a1894198822d0c22057c23f808f164d06965b98ca8826b35bc0ac406d848e35bc1258ce507ba05646b7810f0022002c305840b0b22083c49182470496095467283dd02ae0ba409e813507a618245708851110e06dc0dd81e106de247448285750026097c4088c8911c20694495819f08e209ec03683a71ac60dec2d741a590a2221c48e88111912238448b862d034a021c207848505a62d546bb44859022322447080cf01b6041454187690cea24844d98ca884bf05ec14788cf11ee069c0088adb033a022c48b825f04f6166c2d785bb0a661dac3bb876d090a24ec35189b3116a0cc41138691061e0802125c0110c16091c6b781e1081616442ba825304962144505813d05da26ec672894587b60552125c27d123a092c443430d88220c323dac5cb0b860aea125c247039a1ed412581cd0d321a6c4a189b31952148449085c3037207ac108878b11351ed60e6824703720c3c0f5889b0f32084434d8d051241102e107810f0c16091c6b781e10026096c12c81bb036e077413e8607120a1fb447b88cf123a248c4438851081624842d187b511361e9c4a2830705960b4c16c8811020a033c644843911c2117c5428699128e25ec35c8bd706e22c4a542c5d90a1608b45bf804f176a29024a2c60b048e35bc12d8ce50376096413e81e1123a221c0ee88510f6a226c2d1850b041e248c0878905176e1a6435686cd0e1a1d1c3b585230b7e0cfc1a388e107e6221c198817b07c2124425f89171ae611dc16c8a8512651ed618787b4881735bc123825b0c0e083c4918259036e102c2aa854504de103e30485b08817181c6b7824704b607744288259110e182c0f0891d021e24144708c8910222514056840b081e0f440ce815894a7250c4bd8bbf13972b9431249459ade091c005860b03c2043c1b6894507c21f324a2c6071ade091c12d81dd10a2221c30581e1123a043c48288e1191220441a3820f124609640db81bb09221f3430484bf122e18b41fe8a450a9a0dc46a8838b0bfa1bb44e58944948b09bc2d849cb927226cc584499b85b2296a3f9cc05018a18d23dec6d10ede2f3419847b594a6266c57d424b844e07ac0dc420f8c16091c6b781e1034e083c570825904aa15d42c881bb0fda23dc443891d10a21744519828f0f0a1e443c3878d12f624ec35189b30e4a08b41138a4719a617042dd87f30126169c187824b1481083e087820f0c0e24121d1ca45130d083e3058d6f04fa083c0ee81b70bca28cc3c2871907460c1c18787cd0c0e226c16582d305c6036c07d811d02b2243c25f857b09ae245a1d1c3a304fa083c0dd8a330f221a8c11680370f1a1c94607822712761e144bd89430ba2069c4a78a3d0f6a169c2d18607119e221c3de8201125e1e4c06980c502b618e23dec69502ba020a3daca330f0a)) (q (ReplayFast.packedGroup 6 0x17642e285c70786244c483845708be23f446c80cf1a92322438b82f712221adc1de88648787116c26083b185f220a2162c923122e116c487423b8922176c2ee85d90ba208ec1e18923121e248444d828f05f220cc25d8905095a247461c899f09f20b1447080550762036c56a42c594b20b1422744ad819e171c0e68c8915ee23840f589aa878712f425684c107850f2e17c88308787180c17c882485030be4417423b8182086c2ed85dd0bb217440848913122a245c449828105f220ac263823a877b153c159859512a908ee4838b97047618544cf43b18b8a033c4ad8d48850312d4133c2f91055032e1de84b10ec9030606082fb019503061478267018207340dd818f0bb2174448f89031236293c46f88a507fa187430c867c8197099c06585db0bb20a0413380cb018207342ed85d107621f3448e43b1838a06ec2a78b8d0a5a0f5c25485950b1a18143994281921632ec4804267851e063c06780c1037a072c0e685c50762126424983c30d9e1b4436986d5127219dc392873f17c229bc6088bbd022a046c5a78be906a6087c36d86df0c6618c452080dd17e616ac133856b05010f0e0c780cf018206f40e581cd06620c4418983c30e861ce439e864d12721c946088bbd169e303c5f943c3831e0cc430e83130622186c2e882ef11620bec06780c1037a072c0e685db0bba17645f484f507961c5c32683c28797033c2ed85dd0bb217445a3840317e61fa43f287c50fb21f3c5c587e087872ef4303895d12450ec60c785c51a921c5c388893b0e762cea065c0c1031e171424882f90196033c6a487170e2224ec326873b023613cc1118b1c81970bec06081cd0436176c2ee85d90ba22b8406382b11902257406584c7105220bc3ca8b8b1041030617b80c0818f226c44784c71031030614782fb1626031c06785db0bba17642e883b118ee24a424880c115c2257406584c7104220a44178819171620b2065c901154a23ea060cc771626030406380cf031e032c14785db0ba2170c5678799006e013c17d8acb0796258436786d513661cfc2918bd109ee13cc1e18cd703da2d421e5c61d09e61ce439e89b30e4a0f2c60786df14812cee2798b1d8c3a0cc2494cc770bb617742ec85d112521e640f58a8d163a23ec46b846b08612c7665d890111aa26ae2aa89aa925331dc11381eb163a24a465d8901154b2354552888e963b247c48688df14b2246a1d8cb130182031c067818f01960a3c34d86a10d3a298439f86d10ede2fa419882fb0c3a13cc27a8403076124a647d88d712522422589c18f051e086c2ed85dd0bb2174408485c705de0acc17d88b10d6a1acc3588a610e7e19243688c11177a04545a78be90662036c183831106262904336869301e2000c100879916260b8c16688989627181c4aec90f1242226c4708b8b1239032e2e380490196046c4ae82b295c3240c41884c712450f1627983c509e92b2e46588bb103a22dc4678457142d1d964828833098a12cc143472d898e12c426188248953243c65d89048797170c1e543b1878a0c4c188861b031e30444d985db0bba170c520865d0cae1b7c336872d0eca03c42548119076201541a885230b1616ea547c64d12760b3c16580db060e0464198804719792a3617d82ef150b190c4914a4b868e29ba523c55705b62622522c2d70bfd26d654589b50b7121e63148ab88cfb19f419845fd8c5217f2284c879148a1422347c01f12a5075e002868f03ad291617d887894170dcc21e4a058c5a2eba4f9c63b0cd20362037c67116f100a60a8802900dd25be26b8a3892cf181c460494f831225024a2c5e50f9a18b247cc97b17ad22960c7828f00aa259c05b45098a1223e23e9c5e50f9b0bbc32147bd973e190a3d3c7ab0f791da62e08b3b016d19f663985be8c87181c45845d781b6110a2d7cc8d0cb1142630382ef114912160fb815e881f0a8c6a643f193662a2a1edc29d061e1f4a1e9c307142108de16b8236876f132425a8016857301441c941d18b460ae443f88650516074215cc5a31a5e0edc0e882b910c50ede1458c930573348c42d426f90ce0bdc44141df923234b448841d18b062e640e840a583be1574052424783a21d2c3b78583051625ba0f0cccb13e60df20dcc1751a52022a09ac47108b60df208ec3fd0b7102be05482050b6220d408e80a90b620414107813510da0c3c057411d815216c408282050c16091c6b781e100da21b44408835110a15fc1878d7d13fe02bc3c6825b0e4a2d5c08e416f8f1216ea054c06d048e35bc0b7860b03c20ae41238d6f04de1e9c5058d6902de06ec12d81b907b602a215cc27d05f609ee44088830afe2dcc523425991fe033c405416f8022091c6b78d6905720c1c1db85af00da043c30581e104aa0f740db827b02b224ac1238255037609642ba816f1aa6126c17d887a82df18443ce82fb0e9605ba15ccd6f048e09bc3d38a0b00da182c0f082b8873b05ec19842b985720b062bf8d56857318345ce8d5c84df35a40368011048e35bc13782b9058226ec1ce81dd1416096c09e8944873b01b4137827885832b8413c42b984de01b430682471ade0bb409e8a0b1ab909be036860b048e35bc0f082b904de0a3c6ab81cd10da0c3c68542b98c16091c6b781e100da0a3c17d8881110621b42bf8aca84f318346ae426f92320734441425f839e) (ReplayFast.packedGroup 6 0x12a413382fb08de35d46bbc2f9104d35d63e9890f1a0620ca6b8c8d71a0620826b7c9091a0620b26b4c2f905ee2052681c4d71a5912a6254887f0fa631b617d8916895311bc6a8847705b212a443e887510f6135c20889b709360e14508830706560b3427980db1a0526de43d8875106a221c16883fd11020d1c4db85cf10a6124430e8599145d13c61a38c6c870b10443d487af12721c841c244a989520bec2788607121d13c617b82fb09ae181c16c8cf108de11dc470890510d602bc67c877100ee05640a884911ac6017409480db14721c641fe873709e1358e09e829901160ba410982ca99e3047c6784d59830226526a6c885120634b62088aba9a0b2a344424cf981e6288a42cc463110a21644f449e384260c8c169485988c6221407d8859017e0bbc458814107952166231888510b2278c3b343b7876e054a42cc463110a0f2c231888505ee21a407d807710b133ce0928cf1833615aa42cc85902b22b6c61dc1250ad52166301885893c7278c17c82ef187620c266bc0ff017e123469044ad81fe12b405f4cbd896613145944b47831e030441a8d7d1692186c5a3436d81820db2222c371088a0e4402381289577034455d4cb78b320972654c49109e5328e2ba828f0b81322602e8c81833604aa060c5d1018131de1b2843298e71fac1c844cb87aa132a61dc5b1116130761b281e90a5d2f362ec8920975f176c4874b9d80c22dda5ccc1e513b925561ab852c8e27066c04545c58b8a1e7c38989550c212dce2aa84630bf12d5e2cd8ad496a70b5416743b38766080259dc2110a91279e10189e6963b079c039803280d301a40454b13833604ca4aac4250aea255256ac28f194503060608ad50bba226257bc2db19d92b862ec85dd112d2b562ee8acb85f61f4c44d4aa58bba176c4484a598416296a527c061025d28ae07d89d9889a201e2ff85418aae15841bf40c1951a150406089d9100e29624cdca4f1995201e23a839f05f6176c0ce8cb7121d03062a080c10c5228ac55c85fd08ea176c4034541928a1f4c4ec8a590bb2176c34f85410c030bec487454188c603ec4cd86010a82113252cc0c113e128ae06082d91455293e66d854113352936303809c94570bbc50f49d981820b644ec47738a9a1dcc2a248e985f623a2514c2f905de206a4fbc2fb0fdd26ee17d890493730bbc44f49ab85de229a42cc4b509922162494c4c31251257620e872d0ec9256e103808a92ab0cfc293492b801a005400b876092530054006801700310efe2cb825686bf0d941af83bf002a005c19d491586be165c29848658d2a080241dc64d01b60462412c04508991f6e48e8c8912091f2e47e84c1104d1e6e19f8cc48e670794296471783d6142618382c88013002422643b78a120eda0dcc509037102be28480ae81531424054420f8a12083a2d8c5090b61041628481048207142408145918a121642205c509081501b6284806c821f1424087461d8a122932006c5090019005628480148913142424446198a121f2a00bc509002d185628489ba8ae714244fb456b8a1226e20ccc5090331022e284808a89f31424495414982a205642458148895b123422543dd80f60f740ac44a98bca0f0a23dc597077909a617d8851120a09a447043bd83d20d8c298439f85f2092617d88328477131c3968249102907860678a82818317440608a8c818f12c426188588183177411d85d901820bec1de89208183031c06085db03c2116c09a8cf1108d07861cf81e105ae18b4652439f83c2030451541e1818e12a40f0820b05ae33ca0f0c5090ba2176c06384a905ae155c084820b03c211ec1cf82ef05ee22c44318d29052e0a640ba808a83c307842b944a9818228a2063c5dd018e08ee1de8722818f03042ec823b109a0b5c06385fd0d3d031e2ec823b1226031c48080cf0182213416b856b0bb6242c2e28ab511ba0dfc525844d0e2e036c3268a82814f029c056823c847717642ee85db018212a4256823b018e23d4422861509f213043ca4615818223d451544f9907e17142e18629133e212c52583470e2624f45a9851e895b030447a80c7108a17142e184f9095a153c30e8a4b068e1c4c49e851f0f3628a442844f9818223d42fc8a290c59031e2ee873309f2031c25d82f91031031e27c85dd018220dc2ec88970aae17e4399841d0c5a183417c80c689f31ccc2ec85dd0bb60304254861907061854426837f05ae31c44cc848709f22e5a30ac733018223d430a84bb0f2b0be4409461591ea176406085dd0bb612a430c87330c2a124406085d9108220ec3dd88490fb6214425884c30c061d0230ac61d0bf2185431647338bb217742ed80c1197612a2391c2fb11351a7e17d89208c3b155c2a7884a8c33186442688dd05ae2cda30cc4ad199629145c8883e8ad7213448c82d718f912b62ab8555107d12a6423890b11ea2242162c4571ab5030617d80c08477155422d85ff08b615545c840c18182176c2ec85d10b86171c11d83bd1246243c49082c5051e15ac25482b3095a1acc4708649127a0dec17788b10b1a155448e8acf0e46148a2c6c37b19dd12a606784a88ad7248c0dd81cd038a24744358b8d0b1e165c143860b078512b62e382b30d3e31da168c54f05a10f0e17788b0877b17443e6423b8182176c2e8823b058a0ef448a84c107950ef624880c10bb6))) (q (q (ReplayFast.packedGroup 6 0xbec00982e90bd62f643c388cf11ee11844708029123a0dfc22c80fb015233cc66b877100ee07a40ac815115d62c140a2800d05a62bf42b68aae960b0c1c58b845189a21142532c97b0c4925660ca815080df321c03780fb01b6004c582806f01f629944ac4b05910621f426b85ef0f0a1c64221857b06e621ec236887494cb28cc03780fb01b62c14037811f098e181c0a9860514c92c163c287190026181c582830b11522be42bd88a680df01bc643c87f14f70bbc1bb408f811e1a12037c06f1b11256617c85ef0f0a25ec3038d7a8b2320bc1b988208acf00e401e844287bf33e444143dd9aee21ea0a1c3b110f901be0a1806e8293181c598414388da33cc1ee406f8292181c037413f9072211c076cb9f162a28ca037c5e500260ad408485eb0f0a1c644bd8a7b07be2c14183830b06262be445487c7114e15ec52e849119e60b4c166806f15b6054c1068959027e16446c3406f892222744518109024a05640a9807700f6227c0588143002a03b42b3806e960b17ac3c2897b17a6135c5cf8b050c4d2f4e43e8adf85de22a253dc2f1190d01a601f806880eb003c0a08075011529763c7873f182e0c4c3c2871909ae2a9c2bd84f3130e06443368a40876f35943c2414982920b3c00982cd04ea11841bf860702f20c9a0a4cd8902920494009846106fe180c228848d076d05260a48d8894b30bcc64c496f9452205a411c75905f21d8a40ac817103a1edc4118827104200a441642fd9ad205c642982fd102d0526009846106fe335c303812502922cc403b89b8829305c40a482d30112085a0b8c14902e205422b6c271042d099e487896f1209049e3c2897b06760bfc1ef401385d6004c13381270ada205c0c482d504160b3c07d887d09ae2054236887b0f4a1e142f3481590fa21d405b873b12ea280a2b6c2d504160be417b8a29102a0b3c56f8299037203cc5908758824f099c009812705aa15b443e85e70f0a218e4bd867090af1e1451947a589ae1c645e9857a8ce3082c53d8a10824f004c177856d05ee099c2f5878f0e7e179433888570f4a2f640938b308f4b0bdc2b6885708da181c3d2485785aa082c4d5847910c22b7c167806b0ab203cc4eb81e30ef519c62f5878f0e7e1e1416a820b0bca14cc15a8109083a11e41c1806b0ab2215c11e8295052e15240228175011515b616a8a58830f061c68e401380260baa1bbc60711550bae43f82ef11560bec30389168027099c29982b50212004c1c1846108da218c438887710fa21ec26b84110bd61e143c7871912f61cfc196857b06ee1b8c37486710ada0bac27983c509261be22b6c97b188e28442b6831314ba1de2431c86319f30e7c654c6071451218e13385eb0f1e1cfc3c2897b0e32004c236846110c6099c47489bb05d20bec057890f09ae33e42bd877101b601dc679815905d632a2196c4d706592d961f28b6490c7004c177846d10c6362e30388a690c70bbc13385eb0f1e1cfc3c2897b0e3211841c18533056a042430388a9113a228c57c8d8a90bb00e401e8aed0fb1215e17b897b0e32218c42b885d09ae362e208857b087a0ddc37186e90ce20bac27983c509261be46238a110ada0c4c3bc82a101d9004e0098d8b1b270e7c6c8c8870602205a6c7c30b10dd363614788389b17004c6c4c60711a328a44684d7b90522e7c40d4d338c7e290413f833098eb135c3c7873f0f0a25ec27982eb86562842009c2eb00262f6219dc90f173e22ca009c2eb0026099c19d887b0bd611643c2878f10fa25ec39f84d7187728445bec2e9065632a4021433b85d6004c13385eb0f1e1cfc3d2404399f2043c02186090c1610d419d83610019010e020800700861d841e982d296b701dc3bd47a593760ba417d845919f201b4470890f0ee2135c03b87a515b6056408f8c3a8f4b124466e43df90c62e7c42a42eb8026099c30382eb10de21ec22c85ef10fa1e943c242eb84ce181c00982ea87bb131c0ac86030c0a2df421a835f07b20daa175c5e513562cc417781278c5e31d203cc5eb0f0e210c177889d0f8e228c45088ad00530d1c4d98939039a2d6a009c26700520494093801317b201e405782e993de221c17f885280f3107467c85e508f203ec6ae86090c160f7c3b1888716520bfc03c885302b205441ea82e905d600cc16983dd037607ac13e8cd887bf357420e8cf90bca11e407d89ef05f61dc4672828f00ee05640a883d505d200cc16981bb03d63362182cb091101004e1338029024a179420e847901f6181c1ef83050026180c3028d33076d0f7e1338029024a179420e847901f635ec30180bf02860054264815907be361e3178616966327f45984d7b8c0e00a40928b7d137326e43b14b7d8c0a180c00684c900f205625adc52316122d6c286850f16f92c261a389b312722c2453e434986921092042c18109e500a6042802897b331245ec402984ce179420e847901f60a6467882cf059a04a4109821100520c9c0458cf900ba35d63b18a8585f61dc2042c2670bca107423c80fb01092a0617788ac810b33c416782cd0252084c3038327005302140b88028917b0c041798a848953135c50889651471099e13384a91a09216654087110e762a62254c20b1aa222f2133c8591a0a0b6423784a904ce21fc43e887b102e135c0c4849d09e61cdc38c897b1472036c1e982cc84cf) (ReplayFast.packedGroup 6 0x9b45358a491a461f3c469872b1482006c03986df02b212441c6873106a6109213ac4d7193109b606d84d71472258c3d58d0680af048407b80f3008211dc23185e505aa1f2413a80a514d6015c3b0405f83c60b1a02bc01b11ae1f6447382d5043604242b9808d00be01cc163823f006609f4136833f14820ff42d186530b7e015c5b142c783ce26b2136c27d0d91029602082c7047a09b40458297135a0294332876084eb235c2f8855d12120ff42d189b50aea15fc25a890e813f00fc237846300de0b54009809f059a0c1c1648a091202242c13a882e9413118c23b846f05922824577c87d10ea21ec40b84d71a39285623b84630bca1f2446b882910b3127442c4a0988de11dc23181430c2b2bf40a242c985aa0b3c103800f0e26022c09dc13b017d027e03782d5007e2714237846300260b2430a8061013e1d6644189011216340c41746158ec61d843bd8d030eb1074617982ef102d027e03782d502520b2401f89c508de118c14c82cd0ad60c1c30a809f03a21d843bd875904eb135c13a41d188de11dc2318a09006608fc2ae8367134a0f5c12e81d0941311bc23b846303ce078c0e889a5910235bc47f42c980de0b544e282c9134926b60e88908934b0b544dc8b311347001c03083c5052a078c38bc20704690b2616a871314120b241928299011500fe01f82ea80cb0d7458e806482d71c4c0b543d392f61c644a3843d0b92189438b853c878b0184389812902d70654045403f82d600fc48184590f92004c48f89a5030f348c46f41798b52311a01fc16b002600fc0c3817901b603ec1e983c5110621d443e83730bce2bbc22143c58d3e17ac3c287190c02110c1b98cf2830f118423688fb1202135c1e24179807e05ac037801306fe05e40c383d389ae35aa0c3cbd907a635fc1cf818687a70b241838b1685930b543898a15059105e60bc83d2807f05ac009803f01b603ec4d1846d11f6240426b8d4d14d9268e30383dc8b2334bc44143b18762237441781890bd6349c3c743b1830e17ac3c287190762110c17c859087bb0f7457c84d712b70bbc43e43dd9ad217ac3c2871912f6189418588a118b222a201fc16b00de00fc230846d10f623ec2f5878512f62e7c4538d7705aa282450a8713134500fe0b5803f07ba135c1e9814287bb00fc26b801306fe01bc0bc887d0c0e0bbc57c403f802600fc3038d68807f05ac01f83d31952061a1e2cd4d0bd5061e3e0887110ee21d440b887d06e606244d685e7192a1e143c785a90b5a1c6439f8a1109a6061c1e28b3887a711641ee403f80260dfc03782d502f211e426387130c0e0f4c01f85eb017e1e1409d897b05920c1c31243d390de21f44d68b9e807f0b5438985eb0f0a25ec01f8129032a0bbc16483d3115100fe16a803f00c227143c0471380ce33c20b5c16b13d605ac0098d7f02d6335c2308d931ad6135c38980db0af62bbc536485d85f22172124c249102d1c4e037806b08c20b54389800f025206540cd82c901160c1c504895a8e2701bc5ec8d9700d60b545048129032a1c4a6cbc00700221fbc17d876299af05ac20e806f00260dfc23c81791b252176180888682d705ac66b80db10ba268426b8a390f7b258c3d587bc90bb01bc0b58cd7008203dc009846101b621746cac90b09ae15ec6bdcaef0bd5217653687850e32251c4bd885d1a9a135c43e8adf09ae0f9c1c182d51a52022c04685a316ce0c1c52082cb0dca07ac1ba853e9a9b23e43c24cf1833604a266bc06f02d601ac20e8cf11342135c6a6883105aa335a678c06f002633c26b2c88315cf0bbc457495b8bce1e144bd8d6517ba2be2164cae712b60b226b2c5e70f0a25ec2d1862699e3118403582d5059a0c1c66b814310460f7a66bccf10251208e1db85ea864f188c68785a916a109d624e8189193d05ae03782d5083a11e407d82cd059e09d4101801306fe335c6b2882300c204a40b58607064d359620e847906fe35926b4c91f115e0c2c58bcb170bd505e607d82d505320b341678cf104ea04a403381790115359607d82d505320b341678cf119ae080c13a812900c2019c4dc8a15011526b64d687aa9a3b0dcc0c4849d0c8e0cb2575c90f060220a2037c06f15d621fc3e68c6c86df14442d486a906dd2bae037801315d62214441846308ee34ba64cc49b04cd2bae037801315d632625c7c2cf171e0b3267ccd23121932664f484770d3e3264679c2fb11c132662318d230c012c16418846f104d2bf66918d7095d701bc3e647c9921a11bc47d44b58c2e12d426486031255114631a84db0cb1051669188d480df01bc6aa806f1b2601bc00982b5021205143e08877110620d44438a330f0a1e3c38c897b0de61cfc228887d09ae2844189856d10f611b443a8373087a353c22184190f9229022b6c49b14b91146443897b01f61164230887b06fe126c22882678c4a0cac279414580de35740a285eb0f0a1c6413387d909ae159a133c01300de051413389bb08da15b41f488f111ce3254469456d8026099c4dd846d0d3e17ac3c287190f1e1cfc379897b05f60cec48788e109ae0dcc64a8a1109a6353c2d485ad0626265419583c486770cd419b88bb09ae10f2133c5eb0f0a1c6442e841d12f60ad408482fb1242243c19d826701b60bdc1db886b14ba12446728cf314e105160378459137601bc17d87ed00de)) (q (ReplayFast.packedGroup 6 0x24942498ccd0302308a0bcc55505b2004c07d8a8910120b3a0a3c14702f21f4c441417985b217fc303809d05de21ec43e8d2f071a156c440414785b217fc07d8179151202741bf83a1061604c40bd82ef1afa257c6af4041808221fc6368c870083010444289e90082279209fc2fb102d010602085e8820b052c52c404180822f64020878512f6041409f8145974221ba09fc2ef11520bbc5988c75092204f631783ee820b01045ec87850082234407d897b0026180c302844b09a212342728625032a0c2c667815280830104303885c80872a6443a40418bd204f408284390f0a1c643c7873f12f601040098607027e221c13a887b05d2182465e8042827f35fc21c84d7027e036c2bd8a1116fa26ea09fca23027d0416082813d828a205a052c41d0c06029421841058082004c0a3888310fa03ec256860713c60ba40828763000e04f20a3c0410c0e180400980fb095a1a7c09fc9e305d20bec08287ef0ee204f603b8c89011604f44ac404180820baa044c2ef10fd0106020804500822f64020813f083a14cc0098089028e21f4076886e808301044f589e50083010409f86071b2629b43c28013014635ac26b878f0e7e25ec61d41c5860220c20bcc0fb089a2e3c16782cd06fe08341928069025d04fe0208013027e0ad408480a302f2221443d80a3056a04243e0887d110e17ac2b68d4082f327a44dd82fb1ad60484428413f808204fc3038885002621bc07680a310f904fe0208607078626ac00982b50212028c09f812117a5028e07d812f025a028c2b5404587862212020cd0500820114299801302f221ec43780ed011221f20bcc04102f223a2044c0fb011105e602080450026051e4d58a1714510226226837f089610c42198487073613940b6812a80830104022887b011203ec43e84d70bde1e143c7897b0e7e2844303888706022df440b40898082011443d801314da1e143c7894712f61cfc044887d09ae099c2488430811314cc226837106fe112c2688625060e0b4c0f5853d0a1634c44404041808a004c02080fb01e60b0c044839f05ee0be40a38827047610c2044ca6d0f0a25ec30382e90c120222020c041028b181c1cf40a58e5a209a020c0450c0e29b4299801305d20104304878512f602260a582fb13761d94021404181520104052808905a5029641280a48113085c305808909ca112a052c3250646022c0348c80808b011426b8411014a036c21f871912c61cdc3c287ab04ea17ac4f28922814b029468241218bd61e1438c832d07ca135c2b3843906761e3c39f87910d4625ec1db83130622297419484990926048466681791329048626b822b0a6e1882052c0450bd61e3c39f878512f609d45cf89d10bd61e143c7873f12f609d45cf80a513be2142052c109056a17ac3c28719065a135c2bd85670f1e1cfc4bd827508720cec3c389390f221a8c299838100260edc1838313014a0ca4090812b02f613d41f983a7067e26bc06980c50562261c66c866b03e218d2090c047159a08aa052c3730f0a25ec5cf8a1b11410116022806e813f181c5e9406f97a6181c6b54045808a004c07d806f110901ce26a8c12808b01141e580fb002601be2268371013d01160098073028a01141e180fb013d01160098533008201140318121014a12b419281c50ece02a403741c58a6603ec02382fb0bd61e4435181c50f0a251c009804105a607ac544839b0a5a2d7c54041c581120c9416981eb042e01b4303886b10a20a140e282248243004c2998041008a018c05284ad01f6113403481e70679011605280130a66010425680fb025606540cd844d008a022c09089bf03cf083413982d282431134022808b013e0f0c19182d304d609c417b886900ee0952052c0130a66010425680fb03ce018c0908a89067a06dc16983250149048603180fb00261134090806883cf06ec2998041095a03ec095817b032a066c177844d008a022c11e884f11620c8c16981eb041a0cf40f387430d46280211ec04501160bbc2f587910f1e24ec39f81e7067a083416983070646363419841e780620ebc1f98ae309e905161b88a8880e7004c299804100e60e845444073802614cc02084ad01f604ac0ca819b089a0dc4022808b00e6048619e820d05a60c8c052c3c3013f17ac052878480e711341cc809f006601dc03940a58b46251c4bd853f03d62d9c18382d2813f14cc2b181e900e72cc4037c60705d101061bf8a88807f1d4c1c7401983ba08d414a82970115004e01f804100de0b5400989130032118c483847711b20dcc2d182cf059a07ac18389c680bf10442ae805712221d541a386448033118c483847711b20dcc23788fd0fba22fc16a80db01e60484576871f12c61c2c39287ab00ae006413e85a30a7216fc288840107ee343c5858bd6803327e411e823f003207ac0f3874d1221015e2ae85f51221010604f803f08de118c037801300821d64237847708c62bbc30a812101ee03cc23b84630bca0b543e488d71052062424e8057014a29ac3b0805f047e09f41fe85a317b62a6202bc46310520624237855d142a2692020c09f01b600fc23784630bca004c02088831202242c208869f09ae1ef421f4041813e00fc237847700de015c0a284d7023e03dc079804101b611dc2f282d5082228e438d871912c624e439b87ab173e22c4694808b011a) (ReplayFast.packedGroup 6 0x181c4dd437786ee0e34187817910da0e8e17d8a18871b002c1c683a107460e141d78b89119d0ebe1c284d7075e2e2444387ed11ee0ec21c2c4d709360e1450843b180521aec3d4878b0592189a1d7c8810fa6360a1d0cacb10d90e3643e889111ce1f6445d88d7121200a435d876d0f1607ac5ab85468017310c2a4800b036e1f9a1bbc377061e0e34448437786ee0e841c643a7930a2bea1d0c4d70742314c1d1c87505f60bbc52688e08743220c3e9869e871b225c691888c86ef21f44858891053a30ca1aecb7107150cee1a389b30a4a2c2429183cd0926143428787b50df6188c132869303fd03a615d82bd01d218e2164c59b03d6151a163cd4114650a061a7852284e70cc466c822d030206440f9863f0ca6016400e8a7e84db0d1c1c5838f09da13a419882231611054603b815902a200cc24584ca84ab1e1c49c8c050f0a250c31a8c55082a0af40598426847b250c4bd8c6083bf04240ef846113422244068884684670c3c05541df911a20fc46f80d1861e03420d1c01305bd05e6187830b1111049e09385ef11e6232c3f48903123622641a3850b0a461d1c3a88943128e25ec3518a5709b2294415282a7146a16b4026805308a1049e3c380ab1366223c44a8347138103462f580ab8f221a8c3c2897b128e250c0fb8a57090a13643da853d054e28d401c83e90b5a0cd426d80ef0cd619bc62a865d051a3052032c5a315aa1dac3b78943128e25d451f8a6d1131017e1ae805783d22dda020c6f10f19004e009804100ca23d416a829918fa0ad405588bf0fba21fc488891302f2241c02f804700ce01ac46c80d111fa262411980570eae1eac5ee81b9115503461b9810908220d1c220838f0386075437586ed0e3224e4576843d0852059405983a280bf004c020806511ea02ac0bc890710fe0b54489805f1292262459b88d90c5a015c3ab87ab17ba0dda02fc2d511fa017c51b88d880bf23d40bc890705aa244c2ff805f024e034441540ab8156010416a8065002605e451b8590815701940558945129102ae055804105aa019400981790702077c4f685610345077e02082d500ca004c63e80ab02f226940ef882911f6235c0c4885883bf135c30a89011a5a20ba0bcc2d5145502ae0328041002605e4023806700d602ac035806105aa31f468940ab8026010413982d500ca0a6463e823d01b603dc0458d29013a0c2c0ef80ab121623ec46b834707fa2f745ac8392847b0b542b5812c82f3004c03281791292285c31641798026010416a8065146e004c020806505aa0a64139826d01ee036c12a8c7d02f22c4c0454179840e34a404e830b02f202ae26b8b9f09521ebc4808721015505e648589ad00320a545878760815728e405541278fbe0b5466a813303360bbc0458d2911550196032887f18da321c032c06513d601940208013024e05e416a8d6b10c6215a11ac20b16a5049e0328d9300ca08f402082d500260a6414080db01ee049c033806b011634a41ee4127850203dc07982d50266066c04582071a52179c0938019052a08d40f189b885030b5409687130ad509b616a812e847b09b4020420d8416154c66889d680cb004c020806505aa05e41058b5301ee181c3b98b0d059505e610582d501f62a2454b89c5149e0cf20a3c06b06b2157c1d540ab88860dcc46a406580820b54032814701562214441887d0bce05e43c240ab80820194055814707960a04536878505aa05e40a141478082019416a801301f62a241b882cf03d6083444281471105083602082d5015603ec00982cf03d60194544837107960f7c0a3c50b0bd225c429e40ab808202ac03282d50532004c1398a1705aa01ac12a8147110a21f443d84d70bce1e1438c87a50af6080c10380db078a1d8a0a3c147123e243448182d50719051e16a806b14661e1438c897b0262135c5cf8607114e15ec06d812e8263181c56f40ab8082004c1bf8a8905aa02ac442888310ea08f443e40ab8156247c67c88de81570b54519878512f6181c56f84d7173e35a445083730419019602082d50532004c032814704da0e040c3806b05aa157c4f383ad07560d744df80f3026202ac2b5426d85aa004c0514187905a0be444041478082004c1bf8a8902860b540a38187123d051e26b826d0761019602082d50532004c0a3806511020b0e1778607115909ce16a80a280cb0b5403582550abe279c4df80a30702019212ac0f3025d051e02082d500260dfc54481471212246c48c88db047b135c5198373041a1e120a3c041002608f40f28a170b2a18bc0a3423d8026010416a837f1512285c11e8255123e24046ca826d9406036c5508d4084ab181c69188df01da228211ec90d11ae242c64985a307fa26a453641478c2e180c30284c90a5e00341b44041828e010416c801315a108ee17988aa828f051c643421795a614fa106c7190bae0f4a0a3c041028e2524106862c82071824081420d8082051c0098607013a285c0e841798b46251c4bd8b2b18c629220a3c0130082051c16c8ad0828f004c02082d9028e30e42ff853302f2181c04e830b05de1f04438887710f630dc6be888110fa0514208834712a20ff426b87b10f5e0e14377874b0efa184c2be893b0e7e124c1c98a3b066233346ac41e789ae26946b88411068e2aec40a828f07fa184c37687390eda173c1c9877d09ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88463940018f0a250c264878f0e7e1e1c49c8d1f0002196415e8c550b9a0d22026cd0509420134187843c809b017c6ae805f13d6017c250801305be002c0268127021210e4068830f001628cc3c2894312f6018c1878a330f0a250c264878704e6068c4388887088622020d1c30f14661e144a184c90f221adc4bd878705f6068c48e404d821210e406882df08a208cc026851505d2220c5d3820f17b108ce18783df009b17ac3c28943061e2efc06d804d0259017e02f8a2c824f049c2f4405f93ca128421c801305be0c3c00581090bd61e14119894312f6017c031c06306f601e406d89cc80f30ec40af406391062b9c1378bbf088a02a406d875f00c604ba02fc4a100be17ac03c8127861e1e144a184c90f221adc08488b710f62f0c47f8bbf0f160bdc2228abd03de218405980d70b62006c3bd40798942017c18785eb0f0a250c264878f0de61e4449d897b021210e43c38013024e09cc03c887111020d1c1ee826d0c4610ec0f5895684e70c3c2f58785128613243c886a312761e1c469887504e6236a02fc9e5021210e42f5823300260e9c6048d6504de02a4222875f00c6017a1d3c3a703be21d21d3c3a70bd512d630381788943004c090404d82f62502005c04d001608ea076c4b11251002e005846f08b2004c25a8013001611bc22c846d009a10742b380ed031212842778189061e15b626b856b851e262c05b44ef861e06244a0890c894313bc46f40ed8312226444884d70bde03b43c788890e7e128450c456790322c1424288288017002c026823b90560c0411d8916830b0a340c283308477181c11d41c58a2214ea005c04d0016204c17c883480170134009800b0389132e40c8b05106620a4410830f0709002e23b84630016132c187888f1122135c2088abb10d9132e26588fb0ace36043664567831225e2265c189093a132c36a873f12fa135c54c88d68997062419882f91af909d6279874303cf24ec4bc400b9aa211dc23185e510322c144148821061e135c629882f001620a40f38816838b013400984cb04ea0714491427584ea253c1878301113509d6519878f0e7e1e1c4a5878512f620643db881d104e20cc187849b04ea18943118aeb09aa136c23085639042347c1f74537831213be1878940899701346c444c9807200ec0af448b9032019617c886c809b01346aa8c87009b01340098065091512d641b884f090a211a256c2f51161122e237809f9a2a027c26b848b013e11bc546848589ae33a204fc4591ad50196009804d08de1164032809f09ae1214245cce91109121626b860719d20f0a23cc6030c0a0ebe1af843486d7181c454402f805e0daa032c899112203b4055404d809a3554643804d80ca354423b84630026013441b8d61106a20fc4228847061e0e1442882d110960d1c1fe84d70822173c248861d0aea31442cd854d142207ac3d886c30f15013603280131aa211dc23183a1009a35ac1d78451937621ea1d7c30f075e21d41c28886875f0c3c14e82fb08a2233c47b88e1075e24840058d8300521ea4508400b8a9e002a026c3a11aa211dc231830f08f221ec45b88e311f6235414e84d718a6240416888ff051e25440e6869d0d7a258c11680eb00a6013407444798c1a0c3c1d184d708221f4c43a8c53136e220a228c98514a90e8e3e9887c80cb01941d18d5c8677270419d43a3945a01960098065061e21b40098179061e0e8a222c0f51445110e24d83dc80cb01942308d05087b0b1c03740658296004c0848065111e21ec3ea88b7120623542f582f70f0a1e444d5886112861adc05787930f1626ec06d81ef074e23fc55e80b301ae006c511877a80cb0194682443b871e0e2c11084ef06610f9668f8c2d0fd60e3c1c58221066213b431243df94661e3c39f878712961e144bd843a84db0aec0af8a3501b61344610826c84e707341478272834726cc0e68347157a2c2429180c501a61264249833917e23092000c78f0e7e0002032c01300ca048423c81a307be28cc3c7873f0f0e252c3c2897b07ca10ee3e0887110ea221c24d86250c46347c26a84db07df306c59343e594661e34392878f0de61e144a18cf30f1607ac4a083fd15aa05ec2228b0687bf0f7c43a81df00f10f7e0098065024228cc3c786f30f2224ec3c2897b0f0e0e9c03c88810aca33a43118a9504d90f761a38939161229f421281bf039e105406ac63b0cd2035203cc60700f10e9e0ef878d0e4a18bc1fe8ca30c2e0dde2648a2e83bf0bbc31781490b2a181c642412190da0bec177889b0157181c444406580260424032838308c20484055890310462402055c0ab058e22141d3891e8243077c48540ab91322244090889680cb004c1bb84790872042403289eb146602ac6bf412787ba17ac518891f024e237a1eec78701561f9446388f111062374014891880cb004c08483dd0bd6247c03288de87bb02ac1e9c6071ac9000668f8c2d0cb218fc12a866d000203ba1bbc89700ca22320d1c01306ee068c23184771aa217dc483887f11b2224c187884907a631fc48943d3853a0c3c1b985a318b509de1e68524836f15242a181b704ed0f1604b8684876f251c4a181f7047a12143da843a8763188c0f58b0686ef004c0d1846308ee35442fb8376875f0dcc57d86c106590dde1bb883505f621445c48d6086ef0ddc1c6c87b1356) (ReplayFast.packedGroup 6 0x26cc19d40f585b603d44ec410785b631f4030807719aa04cc09780330336041c0458ab5052a32dc1b34359802621b4092c01301570bbc055411f823e04940b580c7852a34da005c00b10fe002c0638c6c82ef2b9467440c7801629ea014ccbb08660d641bf8c71089a05dc64b400b8886113c6c8800b018e110c2278029110e0fac258c4310943182465e444f88860e7c014844300160bec4748431098a3392221c0c70052002c2218607013a285c46643d58c061cb206bc4b10986300a068cd7d0661029617c80a4818f00a4005801301ae0344063888510da0c3c242890f07aa0c0422743d5921e0bd44548431098a12cc304892a83cf121443e40d18052002c06380d110a20c044098431098a12cc3a0860905ea20e2068c0c70052035c005801301a1043e4a1897b13960af2068c885021221b4068810f029606241808921086210cc24884cd07aa0a1c243844706f62b24470410f82120344187881710e221dc44388830bd21e143c7894312f61bcc1748c490c4a111408784d109b61d8c03c84470896006c43a837101b6353c0af82bd054e18e2063c0290016031c50b89e0818f00a400581e7018d0f2e17988b0818f10c430180c683cf004c014800b07960c3c05285e90312079a1e5ca171032181c179888881af004c06b83cb08931c8c140c9e9061e0bec14043e5942e1e521e5c00b00520f9450b83ca87cb002c01480d707ca0c3c22482f9089f28cc6a088288893002c50b802887cb004c1dbc2f9142e2062068c30f01a229b41db878481af004c014800b0886357421c872307ca0bec42e883305ee10740848923119e1fb4435891d039a17a4497878517b2250c222810f177e0f6c3b880b303de006c06b43e582121124218843309220cfc1ac82fb061e248c47085ef0f0a1e443c7894312f624ec379873f177e0f6c0f983e4889303444f4444385f200a400580a5942e0292093c6bb024e1e4a1efc9850f2500a601483df1ab910f6593862287bf00a41ef883487431f5c5df4275882210540774065818a2cd2021c7b10d861e4a014c00b00520194193827509ae13440c4849d05f20c54187888310fa35f419886cd0daa01e439f8042862b0c3c18a427584ea0c9e17c887a84eb1274187818904e90196032802881d70a3c5b740e98b460a3c198867d0d9a100c1fc897b064d01960098064809b0a3c2d18bbb066100a6074845101d20e84026802901d50fae17a809c805300a400584db09aa0f9c187828f0c5a221c24d831507d61f0443888810afe260c30885a70f3e1c945b643158b462d9c618897709b100a626b82fb121e0bec26b84db07ce002c14783150c5a233c3f68921133e24745b9802911c103ae07483a1009a0c3c00584430c5a03ac4438883093618943d4894b133e184421dc57f11010fae4cf888281d7110c1f5869f133e360c17d88cf0fda23dc075890e87d7110c084843907d61a7c5b9828f061e10f4187896d051e0c3c17d8331119e23dc48e88e1030200a21f5c4390886267c53c892111e21f9446e849b087503a602680e907bb181c462809c81d301341d0800b002603a41ef860709ae21f404e82a3061e23b414784db09aa0f9c1f583dd0d7e250c35e87250d9a1eac1988623032213b42cf87c110e222045d1899487bb30d4187810909921bdc06d84d108920dc4441844f051e21c443a888107fa0d1c1c586f50dda24ec1ee43eb813a30d414784d1061e12841f586bf12861b3419884ed096b220c43a854f16d51286604888287d7027409386f687bb0cc427583dc87bf1f4c0264315851e0c3c57d85a30d7a1e9a074c04d0742181c04e830f0c4a1ec436186f701b60a8c52b831509921ebc39086f312760a3c177833103020644438887707be21f419680e907d62d921efc28f10e221dc44183df1685110e1878cb887bf0c3c2b583fd0afa06040c8877d0b3e19845bc83df19b903ae208829d061e0a3c1ef89510d3a1ac435e89630f322b3c55e80eb03e607bc4fa8ccd1635017e49689b300bd10f601c80370076323a21dc30f051e15ac1fe8cdd0afa06040c8877d0e6e1ce42cf865d128624e43378bbf185e031407743a187420132014c029068e0ff4376876d072616fc1c580530b4e168c3f543a180260e821efca650e6d0ec6122808a83ef07dc595405f839a2af406280d308463094291404d802601340c4805f106e2114427830f093a0e9e2f583498f0a1e443c7897b12761cfc16fc3310e5213da119c4d712f9017e02f88bd0099079e0f3879080bf013429b801311320c0444d84b5129d0136005810909420c3c026883110261edc40e882714661e143c3878f12f6252c39f805f1066126c50886250c462bac06884d109aa136c41780790ac5017e026883114661e144bd84a100be20a426b823280bf002c250804d1026209c4188a330f0a250c18781090872034441782df09a2136c03c805f10410b7e674883080bf017c2078a0c858f181c4b74281858e243a139c5eb04df2edc3c2426d86e21132119c30f0c4908860e78280841f272c37b407992f6250c03c41a3824e0af2031c5e90f0e26cc3c2897b0b960a9415387490c46148c2b4893680bf1e3c379878712721e4449d81f300be3014031407986f6113c06d8078824f036c225406387ce1e3c3798791127607cc0f7800100bf13ac2748331051a)) (q (ReplayFast.packedGroup 6 0x4c0318449014d018e009800100ae027c00580cb10da2214443830f0602205c43b88710f82086c17f8c4905d211140578763003601840f1807718ee00cc440833f06b617ac67487850f0e13544bd810f1366188c2e582a5054e018c51d877f0a3d032e000801300ae027c0058723083a0bec17c839f13de23a454680af088a1dc4030807714661e144a18bbf01b604ac225848d01aa032c0ab40a783a621b202bc0010016004c02b80d308de0b6c5238807014e021e043859081ab05b427240d38002015c06988170c0e2962069c62f098e185c30286030f722ca2043c2db08de01ac2b08ac5075a0d5404340a7900e2a7202bc057014a000202bc001024a1164177836b090a190a000c05710f6015c00089ba80af000408388870602002c0008057020e221c24d8013014e035418782db01a621f426b8385193e05ec43a806b0265034e00580570002034c08380130016000402b80a7102e0ba44438c4905b631f44438445015e21d4440876300c2078c0a8817b19da265c441410785f20bec00080570026002c05380d5061e0b6c419810705de243c04e83df01b60ba4056c06d015a04ba083c00100ae004c00580a701a60b6c63e883313de23a43f7844500da1dc4030807703c6054466a80330336022c1b3829507ae299a06ac0131a29034e31689ec814f217423b84630bca132c68a830f014e0bec43e838510e9029e187847708c60b6c3f7890f11c2221c17783df13de027406d806d014e02b4094816b052a348c11f85570d3d02b60308098814f01b40f1809994461dc202bc0010016004c04c885d1a2a015c4f584851ad5015e4f58d1505d2015c519879112761e144a1830f073e0bec4748bbf0fde02b406d806100ee078c64480d502a1026642e8d15014e074c17480578212221c44288170f8221c424d85eb013231243c385cd054e11140578939084a1d8c069833f00c2015c44040a7849227bc14088e9015a001c030807703c6047c12489ef11d2029c056c445015e2a12053c1e302a10006000818710f5021e2068087015a086405340f590fa2ad443a400186b20c3c000800b05b603d40c4849d05f2041c6768883026221f4524899d046504c655a887515321cdc4bd8d5e820f12740a5846308ee3544577887d10ea220c208823305a21ce4278888081eb0d64187800b00020b6c009813119da05dc441881701ea0e0443e859109ae29240358561158a1ebc1d68721079e103451c819b18cd03d616d85a310ee21c43e087c3156a03d463e887511020ff44da83470a16160c2bb858110a6181c083809d0ec60a8c5ee81a70f521ebc4d982ab0d521bcc291841307261bfc00f864082ef1f4c000410783c6041a098c30f08c611dc6a887d310fa21d450887af0e420cb41b988830aae2e2207cc0f90a6103560bd81950662022c13e8d3681330c3c519878512f6250c264878f0e7e1e1c49c87911276121406a400186b2000404c8885090a04c415181d4826321f4519878512860c3c0bb82bc81ab0c3c04080850576095415e40d38b9a0a942138425069e035204cc0990f99021626d808481330d64098835914661e14187800114a502060c88331013213da032c0d318dd0006032887b00ca22141ac806503ce0d641878a330f0a25ec3c7873f0f2224ec0328001102e062424e82de80031184032887510e210e41ac830f14661e144bd83e712861e1c040800b043604240fc8881068e0cec0ea8347061e28cc3c2897b07ce250c264878f0de61e1c4d987911276103c5f68ce90c4606a41328a3b00022dc45bc8393147a19820fcc59506ee361a040c35900ca02040e9c1e7110902061ac806508c2221400581f914661e144bd89430f0e10e4187821b021209441f384c9127221c4429887511020d1c19d81c103a6020420a80b3085109461878a330f0a250c4bd82bd146a13542e583e709921e1c4d9885310ea2204031834704a2147a031c87500c622020fcc439021207e414484911b0e18145d24289861e28cc3c2897b07ce250c264878f0e7e1e1c49c8c05185a0a2412a82bb0b9a0a941538425084e009404042898f1e1cfc3c8893b0322347c198828910b509561f382b1084e095413a42b187ce02cc07782558cde1974132862283f328cc3c289430dee0756303886e80cb01940c3c2ef1b15020631d86350cde03bc040807d19fd01963e6806506b204c6242813080cb1f34230843906b20fac306800b0212019412a81d5030e0bbc2214187837628cc3c2894307b62efc3c3893902120ac40fc80b1018a1054214833f068e061c540806d173a1d12158c2b117c107560ea82c283f30c3c519878512f60f9c0fc4255861e28cc3c2897b07ce250c1ed8bbf0f221adc2308439053a0bbc15980d3018a095422143e787d20f9c31344438c0e228212ac10914661e1c4d981f903f70ccc19c8523118507e61878a330f0a250c264878f0e7e1bcc3c8893b03f2136c0c080b683f303bc335866f0cda18d437381f903f60de431f8a3d13b50196519878512860f6c5df830f0b2a110c0d48785128613243c7873f0f0e24e41588d8709220194616842d01de009c12a866a88871e144a183db177e0c3c264878f0e7e1e1c49c87910d6e24ec4bd829d0566034c0628d870922305c61680ef0cd619bc3f981f90cba064416f43eb85ee0bbc30388548677) (ReplayFast.packedGroup 6 0x21f422f82d710da05dc366810702da1ec415186c3034505de43887c112f610f20b6c18f0662145c1458cc882d7000c43f80e1031e2214519878f0e7e01cc3c8893b0f0a25ec43887c1023e0494083401d86260c3c0c78a330f2224ec28b878f0e7e1e1c49c864d09e613dc6a38ac909ae100c520866d01e2046408a801d12a5041e1988293020d03e643a809d028a0c2c5b386231abe30dc59f404d81f20384001887f02d604f410d8d7d031e21c43e0896116921b3436888750e3225ec34e804d110630dc0b6822703d6151c2cd867d09d2189a0b6c37106f60cb443e416b800621fc07080f9027a04c20abcd7d10ea35e44648a988263086c6be818f10e21f044b086cd0daa25ec39f807309ee0fe42018090824b0c2c0ea40f9800621fc07088850002086c17185eb0f2224ec10d818f1afa0cc4183830f19b2309c43640e18002000c3fa40ab8aba2772048c62301561892043cccd0231000e0018063137501fe02382388093012408d400380c623a40318c6d00fe0c3c0318003060e0c4c188808705f6226c316839f13de0ca40488bb105ae2e1448e82cd05961a7c06d81eb0b460784595870b0cf1024617d88f7119e063c0678d5d04d202440de81cd039624745ae890f09ae2e6c0708403189a2d3a048c2fb11ee1fb4467818f019e024448e8a910092013c32c863f0f7e0acc35a86b30e2a24f45e788b481232d742ad8a79121e135c5cd80db05a607ac048892119de0e5c074c1250a4d024650088f90d31021e00089f080ff018c63680010006018c4f880cf0c5a0bec0c788cf11ee27bc07480f90e460a740d9807f0f6224ec35b864d0d8602444e1407f85f60a74635890f019e063c0d980e301be23dc3f688cf010e270c0dd8157123a31bc0e186350c821a445b3892100fe1b34367894312720aec1d081ff11c204c45bc8a7c80ff1a440c7851700fe19620abcb6712422e34092c59719c9021e067818f0366038c35a86b10e2a1cfc3688bcf010e126409240f9800218b44f880e91aba0bec0678bb105ae24745c2869f0b46142c5b387b10f5a19343858a830b0e14ea074c2fb11ee1fb4467818f019e0a3c5a48d7311c21b3436786d112f624b449c86771506046c5a7804901f206f40e6891d16ba243c31185a701c10136074804c82a3039c1ef413d86162932040c561148901fe03f818f147a046c3398677027a1cec5bc8080823f12641fc84f68123145c198811b0576024408f4107866210f426d8bd481f32f3c1598933146a126431180ab89b62c9a031c7d30005017e4ca8b270a1a198a001c05f1376017c00089f105f60e7c4f788e9019e245c46787ed11ee248c0c785eb0f0a1e444a1893b0c9a2a0c08d8063055e007c001830f057635cc51e80aa8007063c06785eb0f22193408d82fb119e1fb447b8063003e0abc0dd878712722a0c3c282f701f20c4c188810f1aba041c48e800300a233cc672855f12a9000e1898a410cda1a340ec8003035e03c42088778821f007c06781cd009e01540de8bf281f30bec0dd80cf0bd6063c3c8864d023624ec3f688cf1ae609f41118107123a33942cb8a66810f063c16f4063819e17ac3c38939179e063c3c8864d02362a0c3c7873f13661adc3c2897b0e32270c35782b30932043c07c8087009e01243df8a4100c504f64a1897b0576188c2d481fe82630c3c2d586230f6224ec3618ad90661049618786ad0d6a1ac44bd8a610da2046c51e843c80bf1f3402f8a7a8197046c6608330815706a41308abe80bf017c00085eb0f0e24e406a87910c9a032c055818709220bbc2f587910c9a24ec3c289430002181c3fc883913fa063c56380cf008e04944568107056a0c3c1ed892f05c20cc40f58cbe824b16546c3411f803e06a455f410f8b9a0a7c1508a6f004218d4318866b0db60d4c1c4838709ea0cb45d641078bd61e3c39f818f019e1e4432681e1158e1e1c49c86b70f0a03e403282b30386043c1898bf5020d043e2f587910d6e033c15981c300ca19340f0878712721e144bd810719fa2fd2083ca6f0a361de207cc5cd053e0a845258a6f069e18d4328866b00b601f45fb8ccc81570bbc00085eb0f221e3c39f893b0f0a25ec055830f05be063c50f40ab800217ac3c7873f010a017c177878712721e4432686070ff2229c0c78ac703c2033c6a386af154e13dc00f8093085a03c41c4866f0caa016a02fc2f900be0b1a031c6230ad21bea02fc0010bd61e1c3c8864d0f0a25ec4a1806301f202ac18783db07ce07cc0f786071786077c49c80d501961264249805f101609640c78ac700922d0207cc2ef0f0e24e406a87910c9a032c3c7873f1276305c04286070ff205e45e1818f1a8e02043578a931a65018e15a806309220bbc303813d13f9035619b8333116e29bc3fd40d3879209da031c2ef0c860bbc00085eb0c0e1e3c39f80850f0e24e43c8864d0ff2018c5e140cb80721f540f087b2815b135413340a7860e0ca46144087839a352c2928521004a309467080c51009018e35781e11a92072c0de8bf480af156c29440138c1618241d7400180023554000887f000229ea005c55d0b2a079407c400180ae0004005801300c60b6c523809f0702021c00080630016015c16d809f014e0c3c16d846f05f60e7c4f788e9015a243c06d83de814f015c0098722813f18b44cc406380ae))) (q (q (ReplayFast.packedGroup 6 0x1b4c392828b10ee21c43e080ab080616f42cf816d16f222040e086408157000420e80030fea063c002800b110e049402d80b90d9a1b5439f811f00e625ec43887c10121021608f8073032a021202dc41d0006000400288870fea03c441a800b024a063c43b88710f82214c0648131013a016c24984990156220407286cd0da225ec33b80f917c60242072c835031e21dc43887c10662145c14980910f621ebc3d6864d0d861cfc39281150236007c08384db062e039405b886d01eb0b5c07a4107932a2c9c4a985770239016e0c7805a819310740018853001600043fa8005110e049407888350192063c43b88710f82030c0668131013a04dc2498499083e02ac44081d718561b3c39c87a9020d04de0c78195026e1b3436786d512f624e439f8186826f063c64f84d509b6065406185170cb219fc6468139055206ac17386c70d8a1cfc3d482de826310740018005139d021604281768193063c43b88710f82032424e805b8312016a078c41d0006001444380010fea049410d8d7d16922584366897b01d7181c07c40dd818603740d340ad8bd61e1c49c8be1015902e60c7824f066102b60c7878f0e7e01cc3c8893b0f0a25ec1a48499020d016e0c7819502e2145c32b864f0662327c26a80ad0e6e1d0c39c897b0c9a24e4311811b00b610b2056c18f032a05c428b8a99023e041c3d8864d0d1e046a053c7ff06e20e4200ec73f17d1001620e80030002126c3fa818f000a00741d38884803b1834316841d0006126c00087f5031e001464f84d509b618340e94005815a000420e80030fea21dc3e0849b000a2214171821b0039001620e8003061e21b405680010fea002c0dd82d7106a0ca40028881031e126c306862d014e2d742ad887d1586104468485750e222c6429840a790ea2a641fe80eb0e7a168c25a4005861e0c2c0c7887710e21f0424d81cf037e029c31d82ad000a2b0c20884d70a3213cc39f8708800b06fc0e780a70c6e290431d866f06260c3c002874301e2193469d40a78936030c20a8d47014e1c3438880b90f3a1de428c8610800b32bc30f849b031e13dc03981bf039e0c3c18883130652190431d80050c6e1ba43378695148203c469d8d1f07f604f43398375184a32b410040ad8002107400187f5031e126c09888850bd624d43c2878f12f61cfc04280ad09ee0d2443887c1062206ca098c41d000604c441a849b00021fd40c78137193e135c26a84db0c1a03d400087f5031e077c54c4131883a000c24d80010fea04c409bc41d00060c3c43683070596002c00087f5026e20d4105888303d6126c0ab8cf71101055e3068a04826f0c3c4368307059a036c16581eb06260c440c7887710e21f0424d860d065204f409b8880827b06fc0538c8d0cb234ec027864a814f126c05341378c5a17ec4c6855b110621d42d180ea814f2a0c33a89391a721474216400b883a000c0058137014d00e601c8c68809303340244137910e126c00081e1060e0c3c436862d026e0b5c5d882cb110207ac1058cf7110504de443849b0fea063c41a815706160c3c436831106260c1c443849b031e21dc43887c10e6e1d0c39c87190c9a1a8c49c894b1a8e184418083290352079c69d8c1b0af2197409e8681026d055e65784d710fa35f40ab81c303b106a626b841115e610fc08681a883cf036c07882d30cde07ac32e804f04490786443849b00021fd40c78c9f09aa136c31681d383a6077e443887710e21f043a187391276252c6b987d10c21074e44387f50936063c64f84d710fa21c43e0811f1532074c43a81d996ba22020eac0ff08950406080844a814f0004001800b014d074e64f84d5032a15fc04889fb0c21070e24d857f0c22260c3d0861f0e7e32ba0d9c579117106a65d58224814f1fd444387c110ee22140c7849b0bd61e143c8878f12f624ec39f80a70436007416f40a78fea063c44285eb0f221a8c41a82e312820c3c053886c834f297c19841718daa1cfc0c7817083470f9c0b58cfe83370cc462586d2832b0a4c2018a9f0661016e1998021051e2c9c1a0805a830f327c26a811f180a02420b8c4f700e61b3436786d112f624e433b8c11085a3034199809082d7315440f413d96a2265427984130cbe1ce2026c6071939002e0b5813d000621fc070804d106a05ac0c788710f82002c40b80c9093a061c39b87430e7225ec49d8939066205c42168293067e06544408bcf069a02420cac55d0b2a14aa0c3c49d0192063c0398233010a13dc08f8a9910fa100c43a845f0ac205dc3398bc51079002e001887f01c2013441a816b031e21c43e0800b0932124c0c387370e8625ec49d8331052602420c3c00310fe0384026883502d6002c2498499031e21dc43887c1032a21d40b688810c0e027407c87b112761b0c0cd887d095203940c3419b831e21dc43887c1156a0b5c4368317030d0656001887f01c2013441a816b0016124c24c818f10ee21c43e083fd016e136c0b68881068e061c36686d112f61bbc15c8090830f0cc428b8107052626543d489b317a105b641a8607166202ae0f280aa8017052c0c788770f8218340c387370e861ce44bd893b066209f4145829310a6002c1c180f905ca05b40c4c4db193d002e43a8305001616540f28d3c830f063c43b88710f821834039808509e613dc08f8a9909a2135c201887501ea) (ReplayFast.packedGroup 6 0xb4c10080db0d221a546468083009e044a09cc7a30f3a1e7c35187110e961c945bf822b0306170402781310cb2128c1a68c8d0c6a1054215412d848a13e40aa41079872041c08bc13505a1026e01b8111181a04c201ac03510820a3c07e403584f2016c00284e7006a345c17d82ff05ea0c0404e8117102e067442981250922026a092c0af02b2054c03b81410ec5045e2ba857f1102153c5c6852710a6205c01880af033a1d8c064c14101e2054a04dc611051e2f242d387970f461e7c4bd893b0d461c9419885c102ba025c3428059806e00ec115403580b60014183830f00b200d43d987c508ea0b6416682cb01ee03cc10982110d96022c0cc805d80ba04ca02cc30f00b6001417d82ff10da0c1c14787f505b20a6416682cb019203dc0f58213011602345208653110215fc43880590946125c03ac31106261964352830b051e2cf459389250a1a1dac3b6856f1366330a02cc57f0c221e8c3ce86a30e221d2c60a822b187e016202dc05b00ea21443f688cf11ee248418a889b05b2217c4438811013a026c08b83c119c9045e17b85a3051e00142738b6719061ec43d6893b0d461c9419885bf02fa062c08081cd039606f415781170e06196420281f500aa08aa08bc7270c6a162c20a836e813701d402d885112420c5444d888705b2204442f809d073e0ba420e826919ca0f041c187ed11ee0c5444d828f10be0274195831306220c1c17c80cf0b460014273809b009e339408b812d045a24b434c86a10566251c53085cb0a762eac08941178376073448e855b12a9026e18983110b460a3c00284e71482196433086df0dc21cd438384050b7e1dac3bb876d128e25ec351893917ae026c23f841309ba10ac62e850b17c9026e2538af309c101d66ae8d7f00b601d416c828f000a139c2d1885f05fe03e407e82e905f61fd4438809b16ce342c64187b10f521eb42bc85850c1e24ec35189390e161c9419885bf02fa062c0808117165e08ac0fa8659132a1a2c646841303b6009c21541178222087c21385c90a7504061478a01045a07d4098409b813a0bec1808817015221c43fa828f01fa168c07c80050656182408b81250aea15e42c2860f027206ec09d85bf0ed61dd44bd8bd702020234027809b00e204de12e825b048a0a6a080c4d10c120c443e18871167a04dc585847d10fa2ca422d8101155e10241d8413b8276100402b887482770fcc4388b3d026e11f42098bd716521ea425f807b0e1e0f8209cc8710fea168c14781390b7e1dac3bb897b0d462f5c6bc822d009e2cf409b847d080e2ca209cc31306220a3c27383f3026208b434c897b17ae04dc20088750c16156c2938357165104de268831110e22cf4585847d10fa2ca422d81d5097e01ec1f083630ec504c602780550f0504b634d876d169a08b42df804f0f050496183828f01fa168c07c82ff0b761dac3bb876d128e1934351894b1836184424b812511ca013c10f81c51679049618983110b460a3c500822d03e2013c59e86590a22198c3528240822f220413d857f0a1616ec3b587770eda251c32689b312962cac28f8611043e108c08d40fd97e2260460740f9807a00dc01d8217045503c625784bf0c31016e6ae805b00eb35fc18a8d1480b735746bf805b000a1074147885f013a03c444380cf00ea041c4708055073e0bdc435806d171e036c125811703d619cc165897b060e2d9a03ac8f7119e1fb4147885f013a168c084829909ce24743ed82470a1606940e6886b0aea16041cf840b01fa07ac0fa817505960c1c19184f9011601d404687711326006c21c8bb50e0a18fc202817d0cf903c600280f100d2041c17d82ff051e1f04438887710a602a45c780db10ea015407c811d1abe1ec449d86a3066208ac597817d031607d42d7411d860e0cac165867b0231041e238855b0bfd03e602a81170ce619e44bd86490be6357a034c301027d016e6ae8069000a016c408888708ea217c04e82f710d60be4419819d015e04b409980f30ee233940f4802d19e9016e6bf8069000a139c14785a31a3211d42ff80a30ab60bec18087c110ee21f443a88170822016c1b98291033a07ac0fa8b7b025a0b2c26f80db060e1a1463281fc80d3357414c800501f220444438921123a11d40e6828f0b460bbc04e80a31ad61104470806906460b2c0f580fd96562b4c3cc40f99afe03c61478d111aad03ae07e813a80b721d41b9805b15462f7a028c2cb01b607ac02840e581ca160c1f8876c81cb0a2c65040d195b6358c0a940c988ea30e2034c473033204b409980f700d102e623a8c7c815b2d9c58a8a6c81570cd419c85388123155c47a813512d102161b985a3170616fc2dd8539078e1004288899480a3168c028405b9106168c43a805186e62bb43ad853e800b001420e800310fd002e0c58658800b1074001800100161fd43e0887100a2221402d80050bd61e4449d8785031e02e405680c3019a0d240eb841f035a06bc3bc405b8002107400187f500a222142f587911276063c10d80d1000b10740018005024a221a028c001083a000c3fa818f10e21f040028887001606ec09280f1106a016c05c86cd0da21b544bd86770e7e01cc08f80ab010a046c048805101d502ae2ba858312fe2202042c001083a000c3fa80cd0186063c002800b110e0494078805b01721b3436a873f010a)) (q (ReplayFast.packedGroup 6 0x1eb449d86c312961c9460d8611092e044c1498283006a017c07182bd02be172c15281ff0d221a9437c82410d05017e041805f0d4e090415281b10575052628f86890a1e1ed437c81178d2207fa01ac59f164e1be40718691006a0af2089c2d710da0c3c3e088710afe0cc40be818b07de16ea03cc2fb10da0c3c01680f71106155c180881710ee1f0443882ff0afe188c312859b0b3e169c26880791836184424884970df21b8c0058113052616dc1f78b0b02ca21f41bc8117164a21d208bc34717520e2c2e589310dd5044e1878883005a001419886d30e4a155c3e185c102460fcc28084f904121512005c17d001501e626885a70b3621b4187802d1106155c3e08871043600143cb87a30f3a24ec37787110e96045c19882930b6e048c09f8875022601e426f887c827f0d1c54383930a3e337c025850f0186075a091c1350a85045e3ce874b0e221e5c436830f110621dc3e08871000a05f40c581130cb20d1c28f8cdf0a1e3232089c7190f8221b443a8b6508e201e4186887c81ef15fc01680050b46142c17d886d061e2d9c3d487ad13661c2c3928a8b0a3e1ae42dc8875067e0dc41f9856108e20e92065c0e9005a001406582fb06020ba44418817194a33b427e84fb0249032e2bf802d0a66142c17d80ef1a16357c19787b10f521eb449d864d1366252c3858d010a3e184459681bb084607ac06540ef85f60c3c1948d1110d903a601680e905b63462074c02d000a03a4408888708ea33b4490824710d60e7c054c0a9033a04cc03080c90ee103a6016800501de0bec3fa80e9110503be29982fb06020ba43fa881708ea02a40ce8133024a0184078876281d311d467640dd96ce25dc2fa409b945e1664598405d897a166430b403f90fa17d41b9803e805b00b43e9805c812f045c4cf405d805a001402dc62900b6214c303886f03a21304560405b849a0522021c6f70d7a1eac5788542806b057c15281fe806325ac37b402d883a016c0188851005a00d402e82f710d6010c2a78bd9012e03a41ab8ce4812f2f64134839e80870a3c47b88cf0fda001420e891d0fb62384177809d01362b3c02380970085026e0e680cf051e1a6434d869d12f624b44d98ce10566172c14f8623044218dc2d38d2b013305f45dc4097880e339202ec035005a00c4428805b083a0c2c04e805d13de0e7c13483bf19c901f65978aa880bb0c2c04e80cf051e001420e891d0fb623841958ce5080e010c0238a908087048c19f8bc0805b00c442888f7119e1fb402d8005083a204423a803500ba0be44f7839f17b20674036809b1136010c48e854f188601f42a2859b005a036c1f68792805b01b4095802d03d20262016c54f171a14b42cb802d07360da203ec21519ca09c413585971a7d010e14780dd000a139c04b8581051e0cc40e6829d008601f451e8acf0d321a6c4a1897b125a26cc3c587930c4a2af4032842103de03143bc863b184a19bc26e80ee81bb1b3436889430d3a1e4c5808ace812f0a3c198809700870a74476868502ba056c0214097851e0cc451e80970ffa2b3a04dc19d05b2034425f8ce480bb11d43f78307061e226c16c82cb059a084c10880f701e606643b8805d011500d644380319aba0a3c07e82fb006a042402d8533000a1074018811301360b74083409b851e21c43e088810afe03745e483310b4e05f40c5809b07de125c30840dd8d9a1b3c4a189b302ae037426487c481bb0a3c36987250b821b3c4d9818304be1b4434e8bc90b4e026c30884971836167c00284e701ba1bfc37c86fb0d2e1c0c0aa8aad0809026e147800509ce1e8c3ce879f12761a8c388874b0e4a0cc40c185c102fa062c04d822b0076020c34a8201027e055e19983390a3d055636686cf128626cc12f81830c6e037c15382bc827f1e5c3d1894312761a8c1988b7f02fa062c0b586588227016c01a803105ea0274180828f02120014089854f05d2205c057813d0a9215141b881350b36188c3d887af12761a8c390833102f62f242ba8527171a06ec0f48d790ec616341ca80f110fa14042088c3c827b1f0c10984f90273182c304812d965212fc092411388760ad41478533000a139c43887c111022f242cd859f0b4e044c60d8611092e04b459981cf01b904b643886330e021f041478875025a2654202817d033504b60c5804f06621b445aa869d156d044e14787a30f3a24ec3a58331030605f40c5808310ca04e206ec28f1792169c2cf8055068e2ccc64581bf07ee10040898611092e1bec4ca863702fa0372089c7970f461e744bd893b0dde1894198838f161605f43f54031806a016c187803110d902c630c807b1a3500c6185809d060e0c0400280b10aea15fc440854f171a149c01887c305d2205c67780af0c12182c19e8b2901e2050403d812d05d902c6185809d06560c4c188830f06020a3c08988810a9e0ba440b8cef015e18243058b290b2e2e342938257077a06ec19f887506fa1d8c21c80b100aa322c200803918f5044e185809d06560bfc1898311061e0c1c180828f0a66001427388710f861f0417488170276306c3088491092e01d40278113018603342118125184a13e428f89e310761d42089c04f10e20a3c299813d03d60b4c06d81130cea19e44d98725030624941d9413d809e08ac3508a61180d04ee3d1879d027219343a581eb0306) (ReplayFast.packedGroup 6 0x182c594807b097e1f0c09280c709f101663fa8bd9000a0c0417f809c806300b4315800509ce00c404c88510fda248c14785e90f0a1e443c3897b12760be449c82ef1166025c1988059019e05f40c580d58c4618942d381c680b3016442840b9811e064c0f686370d0d016601689230bd21e4449d80050f0e24e417788b3012e0a3c19888f705f21a8c3c2897b09ce2d9c311815d1242169c0478acf00b1025e3f688f7119e0be432686b706220c4c04b80cf180e0cac5208049158e1efc08782b2812f20cc40882f7033a025c435409985f600c204bcce5097e29c2018c031110d016648e802d124617a43c8893b051e0cc4408878d0e4a1e3c37986a30f0a25ec47b87ed000a139c311862502ba169c02c83c5011e17041168575037614bc5fe833f0726238203cc4910e390166268817b11ee1fb4273841d029605340a78185154e1984487873508ba1384281850708fa0f442674031906a02e4018802d0c560014273828f00f2010c2f487850f221e1c3c680fd12f624ec32686a31272252c39280991282188c312817b09a2025c3078c0500b2169c0c5817d051e002c1f78bfb02222cbc646409985fe1454147830f06220c4c1958c1100920264115822d165e076c58182008133306c147804f00aa04c469985c10b7e1b7c3078be5180a109420983ee80f30a3c016862b008617a43c887870f1a03f435189b312961c9417f8c1b013201e444040998bd21e1c4a58c1b0f1a1c943c786f312721e44351878512f60a3c07e80051282188c312817b02fa062c2cf85a709a2025c2bf860f0b661f8446188ef01322c2c2098bfb0dbe1fac212811107222f9203cc28f00f102e641a8005051e010c2f4879112760c0417f80b906620bd40bd886f10a604e440b40cb8c122ca205cc2ff06020c2c3fa886f013b214c40b8609033a182c096408f806e023a04bc9350b8212445ba4079924a0c44187828f0afe24d40ab81830b82125c37f8697040208ac01b809300e9010e0168884806300c40218887106a168c28a802d000a139c14780f905fe03f444285e9015a1e143c887870f1a0c4418989470c9a1a8c49c894b0e4a02ac60d85bf0b7604c40808b2f0656183c0248d470b41010e443802d0c56010a02bc30f04de27fa028c31510d9010e41a85a3005a001414788850bd21e143c6897b0e4a2f745eb83010b7e13441f987f510de205c304819d0c16141425f8b28806b211c18a88908063221c01685a3110a22046be85e90afe05ba016c031006a001420e802d0fa618a403c88830706025a016c031005a00d42ae804300a224844f788e903ca1ccc5c683d70b1e338a028c2fb008700c401680350aba220c4438c4905d207943998b8d07ae163c01fc60b165100c601887d3007e00d4016803119e60bec4f788e903ca182c02b85970b1e0a1a01fc02d007e010c16b853307060dfc018802d006a1574002841d0e460c3c04e845b09c6032c4f74043807e00b401a855d000a0144021809d8062033c084802d006a157420e85a30c0210441b98b83176e19cc386876b14260bdc53780d50e5e0cfc17d886b03ca14c44a685750a7216ec3ab8ceb05261eac26f843c8087001401a802d0aba014418780310c02010c391403f806200b401f82db13e100fe0028035005a00c405c89f0806300b401a855d000a00fc3148c41176221f4074886d01ce181c04e803117b903a62ae80e9134e1fd201fc02d006a00fc443887505fe214c62481e50c16015c072c5970b1e2ca201fc533005a00d42ae8005083a0e0c1bf803f08b6138c44382ff10a6032e0f285290fc6165c2c7800c807f00fc065887d01ca14cc4368c9112ca357a072c30f10d9032e0168035000a2ec42ae8a4509f613f442f809d110e0ba41808125102d014622d85fe807f00b40748035000a02e43fa4035807e00d43e98880808700b416b830700a20b3201fc0350fa600d401f804280f318a443a888308e22ac2021c005005a01e431488830aae02442fc8c4110da04d443e830f01ce181c021809c807f00d406580050c5200b401f845b188215842a084e310ea168c07288530c0e027417988170982343402e8b28807f00fc43e84110a1621b418786ab0546293201fc005005a017c43a887d06e610441a3803f0bea26f408683a88197001401a8629005a03a455c80ca81d30b6c3fa40cb800a00b401a80e910fa21d400280cb10da0c3c06e40e98c5227b43fa40cb8c5229d43fa4035806a2f6203cc7f5110611d457b40359b0a00b400280e9006a221c06580f71242024444d829d005a155c002807911c2044c3d886c313920e844874113853a033c00284e70c4618942cd859f164a243c20889c905f21aec49c851280f30a7406788f7119e1fb41c1834700f2188c312859b09a2044c09181550d76049c4e4890e82ab24b449c88028227150c09a837d04a6049a07bc0cb005a001407b889b053a23dc46787ed16ce1ec43d680790d861c2c47082bd13921ae423880db04da243a07bc8f7119e1fb402f88e116ce01e61a380cf0f621ea435b89391366292c03c8cde819723dc46787ed005a0014183830f11360b5c16581eb04162484596875d0eaa1adc49c89b300be23845258a8b00f31734401405f88e2020201ac0e905ca00b410d857f01960b5c07b82fb05fe21c43e0887710da0c3c03c87b10f52)))) (q (q (q (ReplayFast.packedGroup 6 0x22c4189831110de0cac02180c10bd61e443268ac70f0e24e435b893b019e228c3e3889d180e00dc0248c1f1a65020e10582d280fb168c5eb85bf0126071a03ac5d1008617ac3c8864d1426010c2e885eb0f2224ec04c878512f61e1c49c864d000a139c018860d012d01ce4a184c901ce2724036815f054a31542d3811680db17744bd8622808f012408f8073124a1be434880470a3e317c2914047867e0eac1d2804707e6302c03e406586f61532022c607006300c406085d90bba1744442886d1106011441a8b85012218b2022cbd90062030402188870602205c147821b06da176444185dd10da17444428109083a019417f8853008a153c2c682d110ea0dc45a3805510fe116c09e85450b3601b42dd8575171a149c0dd833f1af22c7c1c7406d8ed61ddc3b7872512f624ec37785c50c4e0cc41c8849109a205ec1214045806203044438065008a0db42ec88830bba21b42e88885110215fc0368c37172621d2036c043051e176c2ec85c300aa01b2032c031018217744368043110e0c0440b821b06da176444185d1110a0c1c03288810a9e163443a8b4710fe0bfc42980af0c1204f430582d3165203fc23d876280cb0c4418980310c360c1c021828f01821f0443b88710bba21b444385d90b8615fc0e182ff0b760cac3bb876d027619344d98c1b0c22147c24b8423180e01d2022c03101820db42ec88830ba22214022806500860a3c10d80310bb2030444185d1110a221c2ed85c3083a2d1c02a887f020e22042bf806d868e147c64587510e9e1d2c200893b0de61dbc198838f0b7605f42d387ea808b00c41b685d90182220c2e88885008a01965b48874808b00c406085dd10da0c1c16680db00860a3c02a811c8087010c2e880c1110a019402185dd018221b41b682d90089019602180c10fe9011623180a28087010c02286d112ea28cc07e4045805a01b40028043010601940888045146602743c2894307b607ac05c80db12f62d9c312862309a2166c177808f115d02760368043005a0014022811101060194519878512f6250c437840f0dee18943118d5f03d6036c268859b011f2c443b9406580ca010c421408380861fe404e87f7054600b4407806d00ca001427380f90fe228cc3c287870f1e1e344a1897b0de61c9420786f706362f740f5831d101a020c149808f0661020e4bd88010f66020c32e86950cde2d9c13a81ff036a1aa2047c8010f66031c04785bf0b3615142a68559014d019607c800509ce01b4147804302220c540898a330f0a1e443c3878f0f1a250c4bd810f12761adc35189b30de61c9426483e706620574063808f0b8208b45978575037604341778065115e22b45fe852f02462282086c1bb0aea21bc438888305461bdc086888117fa14bc43a8123867e0e4a086c519021a1aa433582748227010c07c8031005a00144078831033a13045e389268223010c04e888905de21b2087c97b17d504064bd894302c6058451a82bc81ef154c5cc409d80da010c08782ef116217a43c2897b01ee02745b388af0202188a087c0f7013a01b401688850bd21e144bd86231abe04062cd820b05aa296c3b9409d82021b5c02180f7000a00c40878a2913fa0bbc0ce84c10139043e021806d1afa0cc4421886f05e200c400280f9008621bc4388d7d02020ad430684e700da17a43c287910f0e1e344bd86a30e4a0f9c0428b670636188c0ae859f018e023c2e0822d165e01f43488727021a162c301860507822ca2086c1cf0a320aac31a4101808603f6016804481f3010c08240f780862e02078c57f1a8503b62f081f681d30b644cd4037806e043a06acae10901034622a8b90818f0f8c1e240c58bbe32ca00cc0110031030e2e984fe817303043c940a9897203b2017c3d9005d01960e6806506660ce42914065851e0cc41f3800509ce07343cc8acf147a02a41598065018a057405c40a98b960a840ae8221017101b6036830b0062001402187f9103613040ce886f05ee2154185809d8c06181453888c080db0be40364085806e00ec3dd828f045501b6185886f0087181c01840338616190a018c02d000a139c01880430fda248c01985eb0f0a1e443c3897b1276193449c806d019e021404c82f9012f18945ff80d4810b00b449185eb05de22cc3c68725060e0c3c44d82f9106601e406d89ef0652339416682d3041608c411789211766299a03cc0cf0bd61e44326832b022901b6021888680b3104c2704033805a010c4918031000a204402c888713de0e7c474819d00da021444d8097121e03243b8806103c601dc0198159067e01e204bc19d08ba17a422287850ee2250c0308bbf01b604aa042c06d033a1fbc16a82731242082c06881b901e22c843b84059902200b449188f7119e1fb4002830706160c3c18883131166226c53982d5121e2aac50189210f0a1e344a38725110e27bc1cf83290152021423988e080870bec0188059012e0bfc02185eb0f0a1e443c3894312f624ec32689391366252c5f886250c46306c2cd859f0b4e026404e80c3019a21c43e08d5f161621f406381eb041621b40af82bb054a2afa063c7c110e2086c2a5897310ea22041a3857f150e147c28781d6813b2ffc5fd8be68133062c1498330812f0c2c437803105fe0c04002881710a602bc304860b165212fc03d809703c6346c3b140978c12) (ReplayFast.packedGroup 6 0x17445840798aae17e202ec07900ba223203cc079054627241d140798d7a1eac032c2ef1abd0176448889501ba225a02cc0450012016404985dd005a029c43d84e70c52116c620855d0a82155c47f84e31202091c17c88610f96017468680a080b301e4004404580b200240228005108a115c50b86070796204a022c09d00b2027c004803b0212035422b80450146181c03288b106e2031c04a80888147115c16e80a2808b115c02240d58012033e30380ce816f001405b40cf800a2f0a04ec0590012027406788350182000c22b83e4819f20d4060802d19ce211205bc87b0182029a04ec03b00b2027c00480d5019e115c50b8a0716960a3c19886d50e7e08ec04a80b706e20272067c0cf00aa001414788ff0faa22dc47e8961031e0ff424186d3127e15ac33e83430a3a1c9426d84d514862c9a06ac0590012181c4588ce7000a18a427382f305e21f2c4308d0d00ba0c22067c00511a9033623380458972180c302804480b3027c004803b0c0e22c402c80c785de21d2053c00310f50166303805910860bbc0534059818e12e431482ef00b1031e1b6802d1189029e43e80a710fd02e643e8d2510fd029e0c7856c814730e41bf8c9a813f00cc0044093807a0304001802d10f20b5c447407986da00b41ee40498fa600f2004c00913d5006e01784348013006c024800900f2024c2a7809f058a241204fc02d0182221a049cbcd005a241422b802880f3006c024800900f2217c4584079922e0df403c8cef124101e64878d2311c1012600d8005120a119c01ac049110d006e004803b00da027c00d855d058a024c6a982fb154a21b443e830f01ce135c655401b80da002400d84ad003b1824305835f0865006e04f806d001200ec25682fb08ae0df400d80a30212007406a801b003a115c03c803509ae28443d887af0d861c84658886c806b115c00d8035121501e646c890711260afc489401d88ae2a9400e837d061e0c4c1888837111a222c3e28891112601540c78079112e028e2a78543036e2e34296857100fb182c1af407989ae0dcc03e8079192a0fd41ff859c80370bec22b837d0146153c59d85430b36006c43f818f10ea20d42b6887c8037115c20e830110fe063c40b87c110ee21d441a887d00aa135c62387b10f5e193439f8bbd023213d405980db07fe290433380d90036288c3b140a388ae164443f409f85f6027a03ac0e700e9027e04f84ac80eb250c38c8074813f01b423380090c12182c02384b7165102762688c70812718b45d8406d85f600f2031c87b06da00b2004c03b00c601b404e809310a2028c48b8109013e226c18780a7121e115c00440a78182054204fc2d7013e243c48b88e10c5a2e146b640a3813a01b40518062812701b404e88e10076018c05182ef05f222c404981031065024e48b84570126243a051c46705f22644419409d85f601b200ecbf111d61ebc0c7801c8127135c452406d80da221a048c97b1286083a036c06d110101d665389c880db018c01d8109060201d40488457106a205c049809f05ae0026036800881230c0443e8817012221b4187809310fe025e26b8a11130a2594658409190fa20d416b809110fe063c69788830416155c3388a8f0f61024641a82d710fa21d4048888301de037204ac28f10e62a6c4b0409388ce264203ac2f511620c040318075011f205c2508cba80eb00ec031887d00ea21fc0c784d710ea15fc14783fd0ed101f626984950c8d01e627a8c79072101d6180846700e7264440b406d8a82356a004c457001101966388b97090e10c2031c03d018200b44dd406186960e3a02dc0e7128601b4164815e807700ec44283c30c0e00ec4f540478c12182c022c35f085d00ee5108045008e0304000803b0fa601264c8839e808f01240008047110e18a425c80598c0e2d12028c051106901262ec85dd06da220c074886c808f0bfc4298c490602205c0ce84bb0249011601e80c1005a0bec3e98904807b001443d403b88c611d41b68000806f168c35c875d0eae1b0c3d580b915ca189a018c06b00c2344a015c03d007614f2005c5890a3d00160218037000a033c00582f900e9002e00280450785001601b8045006218340218109083a21c443b87c110de00ac2e885eb000a02b43c287910f0e139c441894312f624ec18d86230c4a0264179859b102e01d42608047009205f4085800b0cc21bdc646873510da082c4b988811856104402c4049883a010c08480310c1a011401b802b0ba217ac3c8893b000a21bc17988170982011c10d8075019a1e144bd86230b361e3c3798787136624e44a180ad11061f044388331051616d42db8b3101ee220409f8875009221b4039840f10fa07ac2a54049841601943b940479afa0e7404a402b806e010c442802d0bb2176c2ee836d110621b4023809105ae082c07a8557164621fc54b83fd0b36063c33e827d051608dc015885303ba1d8a023c885005a177443685d911060db42e187c110ee21c401b80431afa20d4024887f031e2d1c4b08c3710ea1b3c36886d30daa117c5c5837b127226cc33b869d0e4a1cfc02388808093221402d8030806f0114018860d00861074183831306220c2c0bc886f11621f1c06080cf00c617ac17c807909ce0ca419587850f221e1c3c680db12f6193449c8725158e01f445780370106210a01bc0450616)) (q (ReplayFast.packedGroup 6 0x27fa04ec78f0e7e1e1c4a5878512f612546a28064812f127c60c408f8ba2137c58b407581b601d2045c5d30bda1e144a385f480e303dc223406b83020644089404981ee0122033c0fd01c1017658a8c4680b303d40ac402582fe0c84012400b8b92002a012c0e30202136c0b3402186a20094010811a803702a4051801a8087035407b856500b100b601688530c0e27ba018c3cd0a3d00b64fe8852805308742dd40198f361842008c0bb01ce106a000c1090052004401680dd000200c2008c02d01ba0b540978cd5026603cc07480110ec6006417e401185aa00b406e813301d200440f182fc80230b5401680dd19aa04cc081808b01d2017417e40018012000421c82d50212010c43d801106fa21d404e80a10f0a29b2016c00109ae000c44285d50bce1e144bd8c470c4a0c1c2d1809e800301bc16a80fb138a000417282ef03a22cc403589a30ec5000616a80fb138a00044378b31145201ac4d1889e80030b5407d82cf010e031401682d501f629cc1928d290116019c03880c1000204a2038c713102d01ae16a8a5b040e025a02ec2950e2d0046035805d00e2004404740eb851a313a04bc0f30e2603ac045408f811e03cc04b40e181c2022a02cc37d00b101ce039862481e315fc0788adc82770d4409cc6df022100ce36e8350801700cc00541378066052201cc033007104d60198638826300cc62e412d80662db2095c033063d049e0198994824b00cc2524123806618f208fc0330df1047601986fe822f00cc330411380661962088c0330df5033e0198abe8147033c05184c308f1028e301860506be044400a8017014504463028603001a130c21a410f802a005c00680a2814f172c15b853c80f301e451340898112029a086c0f70861042e14789d4806700cc43b40918bba0242050c5d9014103462ef80d08203177408040a981aa02a2083c4e709c9040e0d082ea81fb065c17540f989560baa07bc45305d503d627e82ea81df12ec17540e9833a0baa070c19f05d5037623482ea81b312e417540d788ce0baa06ac46505d502a630180a8808301541c880410bd900ce019800881a335ec5054033818200cc2f440cd99ca13141b0843481930a5c14a808a818f11b469840a9815210c2062c05d001e336a050c9470b460dcc57f80a0813f0b5404f4007800e1e0205cc007077102de00383ba8117001c04540a788aa111a052cd750147028c00380050f021dea051c007000a1dec1da83b907761cb417989668143168c06280db0a122eda039c5d10011016e02d80728107020c039409f955601ca04ecb8700e5025e1068072812b278c0394093967601ca047c23500e50236102807281130dec0394087841601ca040c55300e501f62ac807280f3154403940598a8601ca008c5330701003e299837e800f001c3038058800f0044003800f1371018e02a8b4d14a2018c1144075831a021a013c0c3004e147a039cd6707a62482038c46d028d01b622c843080cb1254308406384c21faa02fc5930a410176035845905aa03ec097400b8832105c62b8937001501664fb87c2809f16940fa853e80930c6404840458c1201f2001c5e500050066101801880030684000403d80960d141c9403b8b1e14a201bc5e300e900d617182cc80671e144bd8bf0805300a40028805005a209c0ce8033098200d4430887b135602bc0ac80c916b500d600282f710f500ce0028450805b001419340298012174407040098012000c4f2400993d6000e004800308be01b40168ce719360dec0148009000600cc22f806d010200b46738c9b06f60dc401a803b05f200dc50b882c806f00dc50b882e806f0c3c01b403b801200cc001845f00da02040168ce719360dc41bd83b7006b220c440886d061e0162001c009007a00d4022846b0076000c1878079012e0122001c03500061f344364049942e050a01ec0490079000e004803305ae2cdc02f800280670024031806d08d602240198c9b06e20dec0278837061e00a4426884b00b3331c35c404f8012022401d810900c601b40198c9b06f600b4235807305ba2e546658399085e131c02781d11161013e0c7804f061e122a027cae1051e258436686d10da61b544a1897b176e1a7439288c70fca225c48c8b7f021e068c046804f17de290c02c893f00e215d443381bb026d00ce0368089001200b402e80330f9a20d202ec05d16d100ce01d8063005a00cc03c860711620a3c4b086cd12f60192044c0891086181c01640898112023c01d828f12c21b344bd8a11005a256c321408f80c601e40164089806600b203cc7cd10fd01ce4898315112501b605b8063805a0024024804588e2263a016c009006a117c0228887018200b448288e905f201ca022c035008a02dc17d8c490602023a022c009006a117c022806c806b018c44380350012000c17788b105f211ac039c60912ba10c2031c009006a000c23582fb18920c042588816806b00f40048471006a00f40048471008b0bec1808072807b00f417d804480070db4001806280bb15540684045920a2ebc0164009808a221400483c280b30a140e4893e8013181c0044045801201640228457014a035c2184045801200ec02e804500b203340044045801200ec022805d8c0e22c4177887510fe063c0a2899d0171011602c8045013e002401d862908ce17f416b80790c0e) (ReplayFast.packedGroup 6 0x127c0678a330f0e26cc013850b0a3e007c3c687251449007e067801914661e443268785128e001403d80210b521b6c070805d0db20dd200ac01901360054002838d002200a42e885e90f1a1c943c2897b126a1f0424a802506260c44194812c802b0044014809b056a00141c6802f1442006451987910c9a24ec3c2897b031e005402a811901b600d45088d73180201cc13f84db0071005651080cf003228cc3c389b30306063c3c8864d18221e3c39f878512f624d424f8495000a017c00a81cf06260c4401a801f00ea00ca017c029013600640088a330f1a1c9449a849105ea00141c680f5106a021c437808d00ee00bc018832915d100c600c8a21031e28cc3c8864d18221e34392878512f6026c49a849f092a174403984db148610f2017ca21019e006451987910c9a1e144bd818f000a03d402f8875037601f400a803501b605a408c80c900fd005600c8a1100e6134400a402580322844039887d09a2116457a401180321744067809b004a142c01480110bce24d417d87850f22127c4a386a3005621b404f85a9005d004604d82fb004a004451080631069004601280290136174451989350f0a25ec43687c1061e00442d48622805f251c4bd8d0f0032033c1878b61047a2d440298c44804b026c00c85d1019e00141c680250bd21e143c887870f1e25ec49d89b312961bcc014893503060bec032802f144221b43e0830f090a188c039887d09a2136c2758459002a0cc4662827f051a0cfc018402f819e174400c85e90f1e1bcc3c886a30c9a24ec002838d10da0c3c242805b180213440308014804b00a40128a21009a026c00c85d1019e00141c6886d061e121443e84590bd224d43c287910f0e125424f8cc500b6250c4bd893b13660cfc2758623016a098c19840258052026c00c85d1009a17ac49a87850f22125424f897b127619340c78c1110da0c3c0128099087900a6160809a803f1f042e880190bce1e4432684d109ae13ac00f80150dc6015453b8d350c69007e2e8801909a2135c27483790082005643e808910e9004600c849f092a033c2858a330f0e26cc3c8864d0f0a25ec24285d1000a048c088811f0dbe1b9401780110d520a941538637002a0d2c025802913810056067801914661e1c4d987910c9a1e144a38485000a0dd401080671382007c08c40118022005408a402f8032063427580de8053008c08d40198166002404d802f019e17442f2821b01ea15fc066808b01ee037406a85e70aca0df43c2878d0032251c3928029006e024c07282f510de01dc04a80588053033c2d180c3005233ea00cc02f019e28cc3c389b30f0a25ec0e685d104361074078857f06062f2c0fd8bd101a6049423f80190c42166c021402f805e09e404d402f805e029606a808b813600f618080ea805f00f4017809a807b107407a80cf01360024510857f009a24d418082f5092221bc0458875011a00f4436807700b2043404a4077816204a40538077014900f6067809b0afe00242e885e70f0e26cc0ab878f0de61e4449d878512f6250c1808935061e016c04c86230dfa11fc2d3812507ee0d0c01e8cb50b9602a204ac0ed012a0c8c05e82ec811721d4067857f126a1244045810d10f9018e05d830f00c500be18080e9005d00de510804d00de048418780c5006e1e12005c5a9001503d617f809a81bf177409586248067049c08980330d11017e2f78787129601944d987910c9a017c2928521093e143409c802080c3063c6088005009a015453b811901be01840e789f281c701340858874805f039406e802e819b0c0404d4063815a000a030c05501be038c073822900c6018409a409b80360134443401b801202cc2f280fd013603d45fc801a81370134303809a805f00bc066403580121794183830f006a21b207ec607020903d630b86050c06130c08740cf809a220200dc3d50c2e10c400d80f5025100c651d8117023a2dc41ae89b10fd614d4018402f805e04a2054c50f019e0af201fc0d501d500ee05480fd007600fa079c2ff139d03ae072843081af024421840cd81ca10da05ac157026d02c60a98a0e80ef01dc50740af898a283a053c141141d013e2ec804e8087035c02140498bba0122013c50b004d01ee199813a80cf171c053405b99d20022029c05301d501660338a0e801b016c079800c809b00242f280af05f2283c05984c705ee0bbc0268bf90c061814006807b00b102be17c8a0f05ee23a405782fb016a02c40668770816700141c6403980aa29dc08c80b3007103e606e80f9086104a60ac8a0e820303cc08040ef81fe123c05f405d8ba201742f540918966283a034c0ef00d1020e18c8090806b020c01a400380062212081c2ff110d03060608a628163122405840e981d2283a072c0ef141d00664d9894b0032334a05ac0051209005605a865a801b005c00a800d014902c630580b0805b03940164101983a00b2058c0b100590326064802c811b0234016403b807600b207ec915005902be057802c81f729a401640f38b1e00b203bc077005901ee03d802c80b7165c0164037806e0dc402d40ed848a00b204fc0ed128e027a02cc059142d015e02b800881c3174c55940c5800628cc44240bb800221b2027c94711f2168c1fe840307f2135c26d81310a222d44622804e8153079401640a38bda1e24574409f8f0a))) (q (q (ReplayFast.packedGroup 4 0x182400380110c16005a003c001001e001c05780911652007c00a80b6800f0004007800d002a001a011c04f0b7d00860288001816601344388000802b008407f8d21002a02fa006c00d0869008607780b88003006c0268000801700ec005401f8202002a009c013001500761af800a802303ec005400d86ca002a001c55f0015000644382ff0022221c005800d000220d400187c11afa0bd4437860b005a01e443a801d01ba00f200ec5d10bd21e3439287871296025c0518ad50af202742d3811f00d6183c564401582e6041a006c2ff00161fd400182f510de00543058835001a01e407181bb008a14ba008c011110d0066063800a8023004400187f510da0304005801901ba0bd4034804710dd00660058003090a21f422c85ed0f0a020c00e886e8023221c004810910da031417a810310de005441a87910c9a24ec3c28943061e0c04600801901ca0294008887500de015407389c915ae023c0af82a701c6008c09a4019861e35f46b940158016020401d4011809221bc00580f7008d002e066800900160134438400b8036026c17d80290136004400c85d1019e00141c680150a16007c0008835018629b449a81cf037e1e143c38491128e26cc015843108da116443a887d09ae017400580d0803f005404d8a210032063c0148935092a) (ReplayFast.packedGroup 2 0x17bc3c2897b17ba03cc43740038166000400485e500060b8c51987850f221e344bd86a30e4a2f5c2688007007e003c50e804d004201c4050806e800f00042ec85a3128e02ac02680851afa008c41a40038002002400180e5015a01340098d8e8007000400d80090b460174037804d00ae2f64436800b0006)) (q (ReplayFast.packedGroup 1 0xf4443400181360134000800300320bd4180886f1a5e000c22c806d01ae02bc06540038002000c02680c50f0a25ec5ee89d2800700040048003009a) (ReplayFast.packedGroup 0 0x141c68003000203e406e800701b210dc301801c800f0134001800101ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h28 h30 h32 h44 h52 h56 h58 h63 h74 h89 h90 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3949,(R u1 Z5 1),(R u1 Z5 1)⟩,Z943,(R u56 Z2030 56),(R Z3104 u122 122)⟩,⟨⟨(R u7 Z314 7),(R Z4028 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u56 Z1189 56),(R u37 Z2281 37),Z3446⟩,⟨⟨Z538,Z4135,Z538,Z538⟩,(R u32 (R u30 Z1516 30) 32),Z2483,Z3689⟩,⟨(R u32 Z768 32),Z1817,(R u56 Z2765 56),Z3841⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3968,(R u1 Z39 1),(R u1 Z39 1)⟩,Z976,Z2126,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4053,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1245 57),Z2345,Z3514⟩,⟨⟨Z581,Z4160,Z581,Z581⟩,(R u63 Z1572 63),(R (R Z2563 u52 52) u58 58),Z3722⟩,⟨Z802,Z1854,(R u56 Z2810 56),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3988,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1044 u5 5),(R Z2194 u44 44),Z3327⟩,⟨⟨Z443,Z4090,Z443,Z443⟩,(R Z1366 u28 28),Z2371,Z3578⟩,⟨Z631,Z1723,Z2630,Z3763⟩,⟨Z871,Z1905,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3903 u90 90)⟩⟩,⟨⟨⟨Z181,Z4008,Z181,Z181⟩,(R u7 Z1135 7),Z2258,Z3390⟩,⟨⟨Z497,Z4112,Z497,Z497⟩,(R (R Z1443 u90 90) u96 96),Z2404,Z3642⟩,⟨(R u7 Z716 7),Z1756,Z2693,Z3803⟩,⟨Z897,Z1957,(R u57 Z3014 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3953,(R u65 Z21 65),(R u65 Z21 65)⟩,Z950,Z2052,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 Z330 71),Z4034,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u32 Z1196 32),(R u125 (R u101 Z2310 101) 125),Z3488⟩,⟨⟨Z546,Z4141,Z546,Z546⟩,(R u32 Z1554 32),Z2487,Z3701⟩,⟨(R u32 Z774 32),Z1831,Z2770,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3972,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z994 u28 28) u52 52),(R (R Z2141 u44 44) u58 58),Z3302⟩,⟨⟨(R u71 Z368 71),Z4057,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1253 57),Z2354,Z3540⟩,⟨(R Z593 u74 74),(R u32 (R u30 Z1608 30) 32),(R (R Z2589 u113 113) u122 122),Z3742⟩,⟨(R u1 Z814 1),Z1867,(R u63 Z2817 63),Z3882⟩⟩,⟨⟨⟨Z155,Z3992,Z155,Z155⟩,Z1058,(R Z2218 u105 105),Z3335⟩,⟨⟨Z453,Z4094,Z453,Z453⟩,(R Z1388 u89 89),Z2375,Z3599⟩,⟨(R Z651 u69 69),Z1727,(R (R Z2644 u113 113) u123 123),Z3776⟩,⟨Z877,(R u37 Z1910 37),(R u57 Z2926 57),Z3908⟩⟩,⟨⟨⟨Z185,Z4014,Z185,Z185⟩,(R u71 Z1158 71),Z2262,Z3417⟩,⟨⟨Z509,Z4117,Z509,Z509⟩,(R u125 Z1489 125),Z2437,Z3651⟩,⟨(R u71 Z736 71),Z1760,(R u37 Z2703 37),Z3823⟩,⟨Z909,(R u37 (R u7 Z1974 7) 37),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,Z958,(R u57 Z2067 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4042,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 Z1201 56),Z2329,Z3500⟩,⟨⟨Z557,Z4147,Z557,Z557⟩,(R u63 (R u32 Z1562 32) 63),(R u57 Z2499 57),Z3710⟩,⟨(R u32 Z778 32),(R (R Z1843 u44 44) u52 52),Z2788,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3977,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1001,(R (R (R Z2166 u74 74) u105 105) u122 122),Z3317⟩,⟨⟨Z387,Z4062,Z387,Z387⟩,(R u30 Z1305 30),Z2361,Z3566⟩,⟨Z597,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2593 u122 122),Z3754⟩,⟨(R u1 Z823 1),(R u37 Z1885 37),(R (R Z2856 u120 120) u127 127),Z3886⟩⟩,⟨⟨⟨Z159,Z3997,Z159,Z159⟩,(R u30 Z1094 30),(R (R Z2222 u105 105) u123 123),Z3352⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,(R Z1392 u123 123),Z2382,Z3616⟩,⟨(R (R Z699 u74 74) u94 94),Z1734,Z2676,Z3783⟩,⟨Z882,(R u101 Z1933 101),(R u63 (R u57 Z3000 57) 63),Z3916⟩⟩,⟨⟨⟨Z247,(R Z4020 u90 90),Z247,Z247⟩,(R u71 Z1167 71),Z2266,Z3430⟩,⟨⟨Z519,Z4122,Z519,Z519⟩,(R u32 (R u30 Z1502 30) 32),(R (R Z2456 u44 44) u64 64),Z3656⟩,⟨(R u71 Z745 71),Z1765,(R u101 Z2729 101),Z3829⟩,⟨Z921,(R u101 (R u71 Z2000 71) 101),Z3095,Z3940⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3963,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,(R u57 Z2080 57),(R u63 Z3228 63)⟩,⟨⟨(R u7 Z344 7),Z4047,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1232 u96 96) u120 120),Z2340,Z3508⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4153,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u63 Z1566 63),Z2548,Z3716⟩,⟨Z791,Z1847,Z2799,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3983,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,Z2170,Z3322⟩,⟨⟨(R u1 Z401 1),Z4086,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1362 u28 28),Z2367,Z3572⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1678 1) 37),(R Z2615 u52 52),Z3759⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1898 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3898⟩⟩,⟨⟨⟨Z163,Z4004,Z163,Z163⟩,(R Z1126 u94 94),Z2253,Z3384⟩,⟨⟨Z465,Z4107,Z465,Z465⟩,Z1430,Z2389,Z3620⟩,⟨(R (R Z704 u74 74) u94 94),Z1752,Z2683,Z3789⟩,⟨Z887,(R u101 Z1938 101),(R u63 (R u57 Z3010 57) 63),Z3923⟩⟩,⟨⟨⟨Z291,(R Z4024 u90 90),Z291,Z291⟩,(R u71 Z1175 71),Z2270,Z3436⟩,⟨⟨Z526,Z4129,Z526,Z526⟩,(R u32 (R u30 Z1512 30) 32),Z2464,Z3663⟩,⟨(R u71 Z751 71),Z1791,(R u56 Z2755 56),Z3833⟩,⟨Z928,(R u56 Z2025 56),(R (R Z3099 u122 122) u123 123),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3950,(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,(R u56 Z2031 56),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4029 u90 90),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u56 (R u32 Z1191 32) 56),(R u37 Z2291 37),Z3467⟩,⟨⟨Z540,Z4137,Z540,Z540⟩,(R u30 Z1519 30),Z2484,Z3690⟩,⟨(R u32 Z770 32),Z1818,(R u56 Z2766 56),Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3969,(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,Z2135,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4054,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1248 57),Z2346,Z3515⟩,⟨⟨Z589,Z4165,Z589,Z589⟩,Z1590,(R (R Z2565 u52 52) u58 58),Z3724⟩,⟨(R Z808 u96 96),Z1858,(R u63 (R u56 Z2811 56) 63),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3989,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1046 u5 5),(R Z2195 u44 44),Z3328⟩,⟨⟨Z444,Z4091,Z444,Z444⟩,Z1373,Z2372,Z3579⟩,⟨Z632,Z1724,(R (R Z2641 u113 113) u123 123),Z3764⟩,⟨Z873,(R u37 Z1906 37),(R u57 Z2920 57),(R Z3904 u90 90)⟩⟩,⟨⟨⟨Z182,Z4009,Z182,Z182⟩,(R u7 Z1139 7),Z2259,Z3397⟩,⟨⟨Z499,Z4114,Z499,Z499⟩,(R (R Z1446 u90 90) u96 96),Z2409,Z3644⟩,⟨(R u7 Z720 7),Z1757,(R Z2695 u120 120),Z3806⟩,⟨Z902,(R u37 (R u7 Z1962 7) 37),(R u57 Z3015 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3954,(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,(R Z2060 u120 120),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4036,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2311 101),Z3489⟩,⟨⟨Z547,Z4142,Z547,Z547⟩,(R u63 (R u32 Z1557 32) 63),(R u57 Z2490 57),Z3703⟩,⟨(R u32 Z775 32),(R (R Z1839 u44 44) u52 52),Z2778,Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3973,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z995 u28 28) u52 52),(R Z2142 u58 58),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨(R u71 Z369 71),Z4058,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1254 57),Z2356,Z3559⟩,⟨(R Z594 u74 74),(R u32 (R u30 Z1609 30) 32),(R Z2590 u113 113),Z3743⟩,⟨(R u1 Z817 1),Z1868,(R u63 Z2821 63),Z3883⟩⟩,⟨⟨⟨Z156,Z3993,Z156,Z156⟩,(R Z1075 u69 69),(R (R Z2219 u105 105) u123 123),Z3337⟩,⟨⟨Z454,Z4097,Z454,Z454⟩,(R (R Z1389 u89 89) u123 123),Z2376,Z3613⟩,⟨Z652,Z1728,(R Z2645 u123 123),Z3778⟩,⟨Z878,(R u37 Z1911 37),(R u57 Z2927 57),Z3912⟩⟩,⟨⟨⟨Z187,Z4015,Z187,Z187⟩,(R u71 Z1161 71),Z2263,Z3424⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,(R u125 Z1493 125),Z2439,Z3652⟩,⟨(R u71 Z739 71),Z1761,(R u37 Z2710 37),Z3826⟩,⟨Z917,(R u101 (R u71 Z1988 71) 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3960,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,(R u57 Z2070 57),(R u125 Z3186 125)⟩,⟨⟨(R u7 Z341 7),Z4043,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 (R u32 Z1202 32) 56),Z2330,Z3501⟩,⟨⟨(R Z567 u28 28),Z4148,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u63 (R u32 Z1563 32) 63),Z2511,Z3712⟩,⟨Z780,(R (R Z1844 u44 44) u52 52),Z2796,Z3866⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3978,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1006,(R (R (R Z2167 u74 74) u105 105) u122 122),Z3318⟩,⟨⟨(R u1 Z389 1),Z4063,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1312 u28 28) u58 58),Z2362,Z3568⟩,⟨(R Z598 u74 74),(R u37 (R u1 Z1666 1) 37),Z2594,Z3756⟩,⟨(R u1 Z825 1),(R u37 (R Z1888 u5 5) 37),(R u56 Z2862 56),Z3895⟩⟩,⟨⟨⟨Z160,(R Z3999 u90 90),Z160,Z160⟩,Z1115,Z2250,Z3353⟩,⟨⟨Z460,Z4103,Z460,Z460⟩,(R (R Z1393 u89 89) u123 123),Z2383,Z3617⟩,⟨(R (R Z701 u74 74) u94 94),Z1735,Z2677,Z3784⟩,⟨Z883,(R u101 Z1934 101),(R u57 Z3001 57),Z3920⟩⟩,⟨⟨⟨Z284,(R Z4021 u90 90),Z284,Z284⟩,(R u71 Z1169 71),Z2267,Z3432⟩,⟨⟨Z522,Z4126,Z522,Z522⟩,(R u32 (R u30 Z1503 30) 32),(R (R Z2458 u44 44) u64 64),Z3658⟩,⟨(R u71 Z746 71),Z1773,(R u125 (R u101 Z2740 101) 125),Z3830⟩,⟨Z922,Z2011,Z3096,Z3941⟩⟩⟩,⟨⟨⟨⟨Z35,Z3964,Z35,Z35⟩,Z970,Z2086,(R u63 Z3229 63)⟩,⟨⟨Z360,Z4048,Z360,Z360⟩,(R (R Z1233 u96 96) u120 120),Z2341,Z3509⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4155,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u63 Z1568 63),Z2551,Z3718⟩,⟨Z795,Z1848,Z2806,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3985,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1020,Z2188,Z3323⟩,⟨⟨(R u1 Z402 1),Z4087,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1363 u28 28),Z2368,Z3574⟩,⟨Z626,(R u101 (R u65 Z1692 65) 101),(R Z2616 u52 52),Z3760⟩,⟨Z864,(R u101 Z1899 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3899⟩⟩,⟨⟨⟨Z164,Z4005,Z164,Z164⟩,(R Z1127 u94 94),Z2255,Z3385⟩,⟨⟨Z493,Z4108,Z493,Z493⟩,Z1440,(R u63 Z2392 63),Z3632⟩,⟨(R u7 Z710 7),Z1753,Z2687,Z3791⟩,⟨Z889,(R u101 Z1939 101),(R u63 (R u57 Z3011 57) 63),Z3924⟩⟩,⟨⟨⟨Z293,(R Z4025 u90 90),Z293,Z293⟩,Z1177,Z2271,Z3437⟩,⟨⟨Z529,Z4132,Z529,Z529⟩,(R u32 (R u30 Z1513 30) 32),Z2473,Z3665⟩,⟨Z758,Z1799,(R u56 Z2757 56),Z3835⟩,⟨Z932,Z2026,(R (R Z3100 u122 122) u123 123),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3951,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z947,Z2033,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u71 Z320 71),(R Z4031 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u32 Z1193 32),(R Z2299 u61 61),Z3469⟩,⟨⟨Z541,Z4138,Z541,Z541⟩,(R u30 Z1525 30),Z2485,Z3691⟩,⟨(R u32 Z772 32),Z1819,(R u56 Z2767 56),Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3970,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z991 u28 28),(R (R Z2138 u44 44) u58 58),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4055,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1250 57),Z2351,Z3519⟩,⟨Z591,Z1591,(R (R Z2567 u52 52) u58 58),Z3733⟩,⟨(R Z809 u96 96),Z1865,(R u56 Z2813 56),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3990,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,Z2205,Z3331⟩,⟨⟨Z450,Z4092,Z450,Z450⟩,Z1375,Z2373,Z3591⟩,⟨Z635,Z1725,(R (R Z2642 u113 113) u123 123),Z3767⟩,⟨Z875,(R u37 Z1907 37),(R u57 Z2921 57),Z3905⟩⟩,⟨⟨⟨Z183,Z4010,Z183,Z183⟩,(R u7 Z1148 7),Z2260,Z3412⟩,⟨⟨Z500,Z4115,Z500,Z500⟩,Z1447,(R Z2432 u127 127),Z3645⟩,⟨(R u7 Z723 7),Z1758,(R Z2699 u120 120),Z3810⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),Z3052,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,(R Z2061 u120 120),Z3158⟩,⟨⟨Z334,Z4038,Z334,Z334⟩,(R u32 Z1199 32),(R u101 Z2317 101),Z3491⟩,⟨⟨Z548,Z4144,Z548,Z548⟩,(R u32 Z1559 32),(R u57 Z2493 57),Z3707⟩,⟨Z776,(R Z1840 u44 44),Z2784,Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3974,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z996 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R u71 Z370 71),Z4059,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1256,Z2358,Z3563⟩,⟨(R Z595 u74 74),(R u32 Z1614 32),(R (R Z2591 u113 113) u122 122),Z3746⟩,⟨(R u1 Z819 1),Z1869,(R u63 Z2824 63),Z3884⟩⟩,⟨⟨⟨Z157,Z3994,Z157,Z157⟩,Z1076,(R (R Z2220 u105 105) u123 123),Z3339⟩,⟨⟨Z455,Z4098,Z455,Z455⟩,(R (R Z1390 u89 89) u123 123),Z2379,Z3614⟩,⟨(R u30 Z664 30),Z1729,(R (R Z2646 u113 113) u123 123),Z3780⟩,⟨Z879,(R u37 Z1913 37),(R u57 Z2928 57),Z3914⟩⟩,⟨⟨⟨Z188,(R Z4017 u90 90),Z188,Z188⟩,(R u71 Z1163 71),Z2264,Z3425⟩,⟨⟨Z514,Z4119,Z514,Z514⟩,(R (R Z1494 u89 89) u94 94),Z2444,Z3653⟩,⟨(R u71 Z740 71),Z1762,(R u37 Z2712 37),Z3827⟩,⟨Z918,(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3961,(R u65 Z32 65),(R u65 Z32 65)⟩,Z964,(R u57 Z2074 57),(R u125 Z3187 125)⟩,⟨⟨(R u7 Z342 7),Z4044,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1209,Z2332,Z3505⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4150,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1564,Z2541,Z3713⟩,⟨Z785,Z1845,Z2797,Z3868⟩⟩,⟨⟨⟨Z88,(R Z3981 u90 90),Z88,Z88⟩,Z1017,(R (R (R Z2168 u74 74) u105 105) u122 122),Z3319⟩,⟨⟨(R u1 Z396 1),Z4080,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1341,Z2365,Z3569⟩,⟨Z599,(R u37 (R u1 Z1672 1) 37),Z2606,Z3757⟩,⟨(R u1 Z827 1),(R u101 Z1890 101),(R u56 Z2863 56),Z3896⟩⟩,⟨⟨⟨Z161,Z4001,Z161,Z161⟩,(R Z1123 u94 94),Z2251,Z3355⟩,⟨⟨Z461,Z4105,Z461,Z461⟩,Z1428,(R u63 Z2385 63),Z3618⟩,⟨(R Z702 u94 94),Z1749,Z2681,Z3786⟩,⟨Z884,(R u101 Z1936 101),(R u57 Z3002 57),Z3921⟩⟩,⟨⟨⟨Z287,(R Z4022 u90 90),Z287,Z287⟩,(R u71 Z1172 71),Z2268,Z3433⟩,⟨⟨Z523,Z4127,Z523,Z523⟩,(R u32 (R u30 Z1504 30) 32),(R (R Z2460 u44 44) u64 64),Z3660⟩,⟨(R u71 Z748 71),Z1787,Z2753,Z3831⟩,⟨Z924,Z2022,Z3097,(R Z3942 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3966,(R u1 Z37 1),(R u1 Z37 1)⟩,Z971,Z2117,(R u63 Z3230 63)⟩,⟨⟨(R u71 Z361 71),Z4051,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1239 57),Z2342,Z3510⟩,⟨⟨Z578,Z4156,Z578,Z578⟩,(R u63 Z1569 63),Z2560,Z3719⟩,⟨Z797,Z1852,(R u56 Z2807 56),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3986,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1021,(R Z2191 u44 44),Z3324⟩,⟨⟨(R u65 Z424 65),Z4088,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1364 u28 28),Z2369,Z3575⟩,⟨Z628,(R u101 (R u65 Z1698 65) 101),(R Z2618 u52 52),Z3761⟩,⟨Z866,(R u101 Z1901 101),(R (R u56 Z2883 56) u64 64),Z3900⟩⟩,⟨⟨⟨Z178,Z4006,Z178,Z178⟩,(R Z1128 u94 94),Z2256,Z3386⟩,⟨⟨Z494,Z4109,Z494,Z494⟩,(R (R Z1441 u90 90) u96 96),(R u63 Z2394 63),Z3633⟩,⟨(R u7 Z713 7),Z1754,Z2688,Z3792⟩,⟨Z891,(R u101 Z1940 101),(R u63 (R u57 Z3012 57) 63),Z3925⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4026 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1182,Z2276,Z3439⟩,⟨⟨Z531,Z4133,Z531,Z531⟩,(R u32 (R u30 Z1514 30) 32),Z2480,Z3666⟩,⟨(R u32 Z764 32),Z1813,Z2760,Z3839⟩,⟨Z938,(R u56 Z2028 56),(R (R Z3101 u122 122) u123 123),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3952,(R u65 Z19 65),(R u65 Z19 65)⟩,Z948,Z2048,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u71 Z321 71),(R Z4032 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u56 Z1195 56),(R u101 Z2304 101),Z3471⟩,⟨⟨Z545,Z4140,Z545,Z545⟩,Z1553,Z2486,Z3696⟩,⟨Z773,Z1822,(R u56 Z2769 56),Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3971,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z992 u28 28) u52 52),(R (R Z2140 u44 44) u58 58),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4056,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1251 57),Z2353,Z3524⟩,⟨Z592,(R (R Z1603 u96 96) u127 127),(R (R Z2588 u113 113) u122 122),Z3735⟩,⟨Z811,Z1866,(R u63 (R u56 Z2815 56) 63),Z3881⟩⟩,⟨⟨⟨Z141,Z3991,Z141,Z141⟩,Z1054,(R (R Z2217 u105 105) u123 123),Z3333⟩,⟨⟨Z452,Z4093,Z452,Z452⟩,Z1384,Z2374,Z3595⟩,⟨(R Z647 u69 69),Z1726,(R Z2643 u113 113),Z3775⟩,⟨Z876,(R u37 Z1908 37),(R u57 Z2922 57),Z3907⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,Z1151,Z2261,Z3415⟩,⟨⟨Z503,Z4116,Z503,Z503⟩,(R Z1473 u61 61),Z2435,Z3647⟩,⟨Z728,Z1759,Z2700,Z3811⟩,⟨Z906,(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,(R Z2062 u120 120),(R u30 Z3178 30)⟩,⟨⟨(R u7 Z339 7),Z4041,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u56 (R u32 Z1200 32) 56),(R u125 (R u101 Z2322 101) 125),Z3495⟩,⟨⟨Z551,Z4145,Z551,Z551⟩,(R u63 (R u32 Z1560 32) 63),(R u57 Z2497 57),Z3708⟩,⟨(R u32 Z777 32),(R (R Z1842 u44 44) u52 52),Z2786,Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3975,(R u65 Z68 65),(R u65 Z68 65)⟩,Z998,(R (R Z2164 u105 105) u122 122),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z386,Z4060,Z386,Z386⟩,(R u30 Z1293 30),Z2359,Z3564⟩,⟨(R Z596 u74 74),(R u32 (R u30 Z1620 30) 32),(R (R Z2592 u113 113) u122 122),Z3752⟩,⟨(R u1 Z821 1),Z1870,(R (R Z2853 u120 120) u127 127),Z3885⟩⟩,⟨⟨⟨Z158,Z3996,Z158,Z158⟩,(R u30 Z1087 30),(R Z2221 u123 123),Z3351⟩,⟨⟨Z456,Z4099,Z456,Z456⟩,(R (R Z1391 u89 89) u123 123),Z2380,Z3615⟩,⟨(R u30 Z668 30),Z1732,Z2675,Z3782⟩,⟨Z880,(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3915⟩⟩,⟨⟨⟨Z190,(R Z4018 u90 90),Z190,Z190⟩,(R u71 Z1165 71),Z2265,Z3427⟩,⟨⟨Z515,Z4120,Z515,Z515⟩,(R u32 (R u30 Z1501 30) 32),Z2450,Z3654⟩,⟨(R u71 Z742 71),Z1763,(R Z2722 u61 61),Z3828⟩,⟨Z919,(R u101 (R u71 Z1999 71) 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3962 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,Z966,(R u57 Z2076 57),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u7 Z343 7),Z4045,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1220,Z2335,Z3506⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4151,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1565,Z2547,Z3715⟩,⟨Z788,Z1846,Z2798,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3982,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1018,(R (R Z2169 u74 74) u122 122),Z3321⟩,⟨⟨(R u1 Z398 1),Z4085,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1355,Z2366,Z3570⟩,⟨(R Z620 u5 5),(R u37 (R u1 Z1677 1) 37),Z2613,Z3758⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),(R u56 Z2869 56),Z3897⟩⟩,⟨⟨⟨Z162,Z4003,Z162,Z162⟩,(R Z1124 u94 94),Z2252,Z3382⟩,⟨⟨Z462,Z4106,Z462,Z462⟩,Z1429,(R u63 Z2388 63),Z3619⟩,⟨(R (R Z703 u74 74) u94 94),Z1750,Z2682,Z3787⟩,⟨Z885,(R u101 Z1937 101),(R u57 Z3003 57),Z3922⟩⟩,⟨⟨⟨Z290,(R Z4023 u90 90),Z290,Z290⟩,(R u71 Z1174 71),Z2269,Z3434⟩,⟨⟨Z525,Z4128,Z525,Z525⟩,(R u32 (R u30 Z1511 30) 32),(R (R Z2461 u44 44) u64 64),Z3661⟩,⟨(R u71 Z749 71),Z1788,(R u56 Z2754 56),Z3832⟩,⟨Z926,(R u56 Z2023 56),Z3098,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3967,(R u1 Z38 1),(R u1 Z38 1)⟩,Z973,Z2124,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z362 71),Z4052,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1244 57),Z2343,Z3512⟩,⟨⟨Z579,Z4159,Z579,Z579⟩,(R u63 Z1571 63),(R (R Z2562 u52 52) u58 58),Z3721⟩,⟨Z799,Z1853,(R u63 (R u56 Z2808 56) 63),Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3987,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1022,(R Z2193 u44 44),Z3325⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z4089,(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,(R Z1365 u28 28),Z2370,Z3577⟩,⟨Z629,Z1712,(R Z2619 u52 52),Z3762⟩,⟨Z868,(R u101 (R Z1904 u69 69) 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3902⟩⟩,⟨⟨⟨Z179,Z4007,Z179,Z179⟩,Z1129,Z2257,Z3388⟩,⟨⟨Z496,Z4111,Z496,Z496⟩,(R (R Z1442 u90 90) u96 96),(R u63 Z2401 63),Z3635⟩,⟨(R u7 Z714 7),Z1755,Z2689,Z3801⟩,⟨Z894,(R u101 Z1941 101),(R u57 Z3013 57),Z3926⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4027 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u32 Z1187 32),(R u37 Z2278 37),Z3443⟩,⟨⟨Z535,Z4134,Z535,Z535⟩,(R u32 (R u30 Z1515 30) 32),Z2481,Z3670⟩,⟨Z765,Z1814,(R u56 Z2764 56),Z3840⟩,⟨Z940,Z2029,(R (R Z3102 u122 122) u123 123),Z3948⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
