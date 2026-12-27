import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2480832 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260687) (lf 155653) (lf 155653)) (lf 24741763391523) (lf 35738356211743) (lf 12913153249393756520478)) (node (node (lf 11678236816) (lf 3342691) (lf 11678236816) (lf 11678236816)) (lf 22542605918217) (lf 1026937276964839556) (lf 468429893160960036)) (node (node (lf 47830433718291) (lf 109964048269376) (lf 47830433718291) (lf 47830433718291)) (lf 7449600047) (lf 15101206673) (lf 1639370194860736556)) (node (lf 2214846487) (lf 101716973740181) (lf 53332287332377) (lf 974951))) (node (node (node (lf 10000343173) (lf 3277089) (lf 10000343173) (lf 10000343173)) (lf 88253503491431971867082756) (lf 140200551833775) (lf 1144037465621446814)) (node (node (lf 11879587985) (lf 98966247473176) (lf 11879587985) (lf 11879587985)) (lf 8560118009301034123428) (lf 3837319128084159971336) (lf 127008828350631)) (node (node (lf 118209782210711) (lf 123159530176596) (lf 118209782210711) (lf 118209782210711)) (lf 35737416605737) (lf 981902380739747986) (lf 17114718443)) (node (lf 12819095703) (lf 531458844581478422) (lf 119311307448473) (lf 8523833451))) (node (node (node (lf 40134926016521) (lf 3326269) (lf 40134926016521) (lf 40134926016521)) (lf 125906229502117) (lf 35738289045536) (lf 123709890961617)) (node (node (lf 12013756563) (lf 117659019165736) (lf 12013756563) (lf 12013756563)) (lf 128654538801323) (lf 1925325) (lf 57731139051561)) (node (node (lf 119309428007063) (lf 139653412798566) (lf 119309428007063) (lf 119309428007063)) (lf 12953460909) (lf 990910679573217428) (lf 15906513073)) (node (lf 12953329823) (lf 106115288719513) (lf 14967087323) (lf 572022031244836926))) (node (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (lf 10847144912193109418018) (lf 46734143692805) (lf 7181475939)) (node (node (lf 12147925139) (lf 105565196386356) (lf 12147925139) (lf 12147925139)) (lf 130303739076749) (lf 15906480325) (lf 7315742763)) (node (lf 10805797013) (lf 12282405043) (lf 9076770979996205891734) (lf 811059)) (node (lf 1335331) (lf 549473243426603050) (lf 15101305051) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 1204357) (lf 1204357)) (lf 55528357404707) (lf 4228309039) (lf 140202833862875)) (node (node (lf 2214731785) (lf 3309933) (lf 2214731785) (lf 2214731785)) (lf 468396903785332744) (lf 179227241021511) (lf 1062977070778040516)) (node (node (lf 47832446984211) (lf 125357211287616) (lf 47832446984211) (lf 47832446984211)) (lf 12819243183) (lf 6107603027) (lf 15906676941)) (node (lf 4228112411) (lf 828761849185206420) (lf 6510288969) (lf 8523800663))) (node (node (node (lf 11074117765) (lf 3309863) (lf 11074117765) (lf 11074117765)) (lf 99517145063587) (lf 1144019871287656606) (lf 53332690051105)) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (lf 8560118009301034107016) (lf 114912455598217) (lf 9076843046387410583718)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 11215841098488869093392) (lf 51132995510293) (lf 17114718383)) (node (lf 1318945) (lf 135802505322663) (lf 977398781112287384) (lf 1007707))) (node (node (node (lf 92918464454789) (lf 3227973) (lf 92918464454789) (lf 92918464454789)) (lf 8412490009117514285188) (lf 141300197744817) (lf 141302345474209)) (node (node (lf 29138736029715) (lf 1376296) (lf 29138736029715) (lf 29138736029715)) (lf 33538393350187) (lf 5436448837) (lf 128108608659625)) (node (lf 6789122479188201341064) (lf 11879653521) (lf 1761367) (lf 1071986469257216176)) (node (lf 123708011454623) (lf 101716973658265) (lf 14967070931) (lf 9445881521099734106334))) (node (node (node (lf 11611021453) (lf 3277139) (lf 11611021453) (lf 11611021453)) (lf 100617059377319) (lf 11953868503918762827780) (lf 13060772241828668530722)) (node (node (lf 12147957909) (lf 123157382692916) (lf 12147957909) (lf 12147957909)) (lf 1062946280693907596) (lf 1712209) (lf 7181459499)) (node (lf 14832328845) (lf 12282388627) (lf 53332287348821) (lf 2023651)) (node (lf 3422871587) (lf 549473242755448858) (lf 15101305037) (lf 3260675)))) (node (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 8523341855) (lf 140202833862815)) (node (node (lf 5436088337) (lf 3244399) (lf 5436088337) (lf 5436088337)) (lf 92919941079177) (lf 15436677319) (lf 1062977070777794724)) (node (node (lf 10256777044239291965458) (lf 116561655005256) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12819226791) (lf 6107586579) (lf 1067481769849749676)) (node (lf 6375858207) (lf 34638307680295) (lf 123709622509781) (lf 7986667575))) (node (node (node (lf 13221798021) (lf 3244331) (lf 13221798021) (lf 13221798021)) (lf 125906229436579) (lf 35738356260913) (lf 3579091739248066953248)) (node (node (lf 1812127763) (lf 1245208) (lf 1812127763) (lf 1812127763)) (lf 7181017131) (lf 8560226109437932765320) (lf 7047274597)) (node (node (lf 18143619751945) (lf 139652339056726) (lf 18143619751945) (lf 18143619751945)) (lf 11879702701) (lf 414379549934518292) (lf 16040960209)) (node (lf 35736342700049) (lf 9076653869361651925142) (lf 6376104027) (lf 2089087))) (node (node (node (lf 92919001391241) (lf 3342663) (lf 92919001391241) (lf 92919001391241)) (lf 56627600613411) (lf 1153027620231119024) (lf 9445746397716005191888)) (node (node (lf 46730922074117) (lf 109962706092076) (lf 46730922074117) (lf 46730922074117)) (lf 59926672416805) (lf 7315497029) (lf 15638241481)) (node (lf 7969822190145161576584) (lf 434227) (lf 4353854988144777773078) (lf 1007735)) (node (lf 12953329809) (lf 864792845495894168) (lf 16846119067) (lf 9445881518900173848766))) (node (node (node (lf 918828891648401540) (lf 3195229) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005338427555) (lf 125907840344261) (lf 15772475619)) (node (node (lf 117110136316053) (lf 109963377180726) (lf 117110136316053) (lf 117110136316053)) (lf 3288719403) (lf 1513254010118275088) (lf 16846266603)) (node (lf 14832279693) (lf 29140480991253) (lf 53332287348809) (lf 2056403)) (node (lf 11476967587) (lf 35738221977645) (lf 53332690034775) (lf 3350935)))) (node (node (node (node (lf 2483134469) (lf 3277083) (lf 2483134469) (lf 2483134469)) (lf 29140078338053) (lf 106115691372703) (lf 140202699579551)) (node (node (lf 14026940557) (lf 3252619) (lf 14026940557) (lf 14026940557)) (lf 128104984289445) (lf 40136939708425) (lf 4353927054535982596166)) (node (node (lf 118208171548823) (lf 126457259802696) (lf 118208171548823) (lf 118208171548823)) (lf 1450033) (lf 14295916691) (lf 69826438291503)) (node (lf 14966595743) (lf 279253416822489110) (lf 123709622509721) (lf 16577781975))) (node (node (node (lf 40133852209157) (lf 3244337) (lf 40133852209157) (lf 40133852209157)) (lf 99517145063557) (lf 292768064666468384) (lf 123710025212113)) (node (node (lf 10134659219) (lf 100066832859176) (lf 10134659219) (lf 10134659219)) (lf 129204361732267) (lf 876621) (lf 7047274537)) (node (node (lf 396334361072533512) (lf 139653010145376) (lf 396334361072533512) (lf 396334361072533512)) (lf 106114751766697) (lf 121510599237829) (lf 17248936113)) (node (lf 10625612834976808763408) (lf 106115288719541) (lf 6376087635) (lf 572024230805094494))) (node (node (node (lf 756688309946753156) (lf 3260747) (lf 756688309946753156) (lf 756688309946753156)) (lf 56628540137507) (lf 1153027619828400288) (lf 9445746397715736690848)) (node (node (lf 10182981044251920580612) (lf 125355869110316) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 2213825486369090469900) (lf 14832771277) (lf 1049465172316979368)) (node (lf 10671579283) (lf 3691405347) (lf 122610110881991) (lf 1007715)) (node (lf 123705863905425) (lf 8254890027) (lf 53332555767885) (lf 141304358772929))) (node (node (node (lf 148437157003280) (lf 3244383) (lf 148437157003280) (lf 148437157003280)) (lf 1035923583082487970) (lf 125908377247941) (lf 1876069)) (node (node (lf 117110136283269) (lf 125356540198966) (lf 117110136283269) (lf 117110136283269)) (lf 3154468903) (lf 14027432081) (lf 1941613)) (node (lf 120956615032972) (lf 29140413874196) (lf 48934106505241) (lf 1728691)) (node (lf 15235080355) (lf 4362592303) (lf 53332690001951) (lf 3195149))))) (node (node (node (node (node (lf 286725) (lf 3293455) (lf 286725) (lf 286725)) (lf 29139809902627) (lf 69823350956087) (lf 12913288357932669026334)) (node (node (lf 1187857) (lf 3178861) (lf 1187857) (lf 1187857)) (lf 26940786663433) (lf 1630279) (lf 486445941139210276)) (node (node (lf 30238650343447) (lf 116561118134336) (lf 30238650343447) (lf 30238650343447)) (lf 4058562945784431853606) (lf 1008921229187940496) (lf 15906726117)) (node (lf 4228128799) (lf 101716973625493) (lf 5973385289) (lf 974935))) (node (node (node (lf 11074084997) (lf 3178789) (lf 11074084997) (lf 11074084997)) (lf 88255274378863047984037892) (lf 140200551833759) (lf 1144036915530088606)) (node (node (lf 14027071633) (lf 100065759117336) (lf 14027071633) (lf 14027071633)) (lf 8560081976655523119240) (lf 3837319128084159954952) (lf 9076870068535266394310)) (node (node (lf 819742003801809042) (lf 126458065109076) (lf 819742003801809042) (lf 819742003801809042)) (lf 26941055115281) (lf 1744981) (lf 16040943791)) (node (lf 14966579351) (lf 105015642841255) (lf 123709622395033) (lf 8523833435))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (lf 125905692565637) (lf 35738154827808) (lf 141302345474265)) (node (node (lf 14161240211) (lf 123156577386536) (lf 14161240211) (lf 14161240211)) (lf 128654538793122) (lf 1925339) (lf 7047028777)) (node (node (lf 119309428007061) (lf 2080894) (lf 119309428007061) (lf 119309428007061)) (lf 11879686289) (lf 972894631594852500) (lf 17248886993)) (node (lf 15100813471) (lf 101717107875993) (lf 14832853203) (lf 141304358887615))) (node (node (node (lf 1207006482650996740) (lf 3244369) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 96218610196643) (lf 55530236715013) (lf 6778806307)) (node (node (lf 14295408787) (lf 109963242962996) (lf 14295408787) (lf 14295408787)) (lf 792728653582860428) (lf 13758931085) (lf 7449960547)) (node (lf 10805797005) (lf 12148170915) (lf 9076798002144061472918) (lf 679987)) (node (lf 2617548835) (lf 549473243426603034) (lf 14832853205) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 4228309023) (lf 123710025195679)) (node (node (lf 3288473609) (lf 3342701) (lf 3288473609) (lf 3288473609)) (lf 468400752277372936) (lf 179227241136199) (lf 1062977070778040484)) (node (node (lf 47832447049751) (lf 126456722931776) (lf 47832447049751) (lf 47832447049751)) (lf 11745452199) (lf 5704933395) (lf 15906676909)) (node (lf 6375596059) (lf 99517749035156) (lf 53332287234073) (lf 8523800631))) (node (node (node (lf 13221601413) (lf 3326247) (lf 13221601413) (lf 13221601413)) (lf 125905424130211) (lf 1144019871287591070) (lf 53332689952801)) (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (lf 1400875) (lf 119310502109321) (lf 9076870068535266164902)) (node (node (lf 18143619768341) (lf 125358687682646) (lf 18143619768341) (lf 18143619768341)) (lf 11215908654132681342992) (lf 414379549934633028) (lf 140203773485287)) (node (lf 35736342749209) (lf 135801968320663) (lf 1008925627905540248) (lf 17114816747))) (node (node (node (lf 92919001325701) (lf 3211591) (lf 92919001325701) (lf 92919001325701)) (lf 8412526037914533249156) (lf 141300197744801) (lf 141302345441489)) (node (node (lf 46730922074131) (lf 98967589650476) (lf 46730922074131) (lf 46730922074131)) (lf 59926672416811) (lf 6241787981) (lf 15638257865)) (node (lf 7969714099905612644488) (lf 12953460881) (lf 52232641470487) (lf 1153052362329948336)) (node (lf 10805780625) (lf 106115288604825) (lf 16846151899) (lf 9445881521099734106302))) (node (node (node (lf 13758505101) (lf 3293523) (lf 13758505101) (lf 13758505101)) (lf 127005338443943) (lf 11953940561512800755716) (lf 15504023779)) (node (node (lf 14295441557) (lf 1474612) (lf 14295441557) (lf 14295441557)) (lf 1062944631225090188) (lf 53331750395977) (lf 4501501009324950700074)) (node (lf 10805747853) (lf 819754100241744018) (lf 48934106603593) (lf 2023635)) (node (lf 6644097059) (lf 4362575925) (lf 14832804045) (lf 3285391)))) (node (node (node (node (lf 1409359877) (lf 3326231) (lf 1409359877) (lf 1409359877)) (lf 29139809902597) (lf 69823216672815) (lf 140202699612375)) (node (node (lf 5436219409) (lf 3285391) (lf 5436219409) (lf 5436219409)) (lf 128104447402149) (lf 15436792007) (lf 1892455)) (node (node (lf 100615582834835) (lf 117661166649416) (lf 100615582834835) (lf 100615582834835)) (lf 16040452263) (lf 12470404365078758055954) (lf 1957999)) (node (lf 3468267126628559306774) (lf 34638307680279) (lf 119311441764553) (lf 17114783975))) (node (node (node (lf 7231862348606289805445) (lf 3309867) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413531813) (lf 35738356260897) (lf 436900847076180000)) (node (node (lf 3422740499) (lf 139648178307096) (lf 3422740499) (lf 3422740499)) (lf 7181000739) (lf 8560262138234951729288) (lf 57731273498697)) (node (node (lf 396334361072549908) (lf 125359358771296) (lf 396334361072549908) (lf 396334361072549908)) (lf 106114751783081) (lf 119311307530437) (lf 17248936169)) (node (lf 53328528744465) (lf 9076626847213796245654) (lf 6241869907) (lf 69827243663455))) (node (node (node (lf 110511187435657) (lf 3162443) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 1153027620231119008) (lf 8302034753247350751392)) (node (node (lf 46732801155093) (lf 116559775957036) (lf 46732801155093) (lf 46732801155093)) (lf 59927477755949) (lf 7315628109) (lf 15638241449)) (node (lf 7969822190145161560200) (lf 3557187619) (lf 4353827965996922093590) (lf 974947)) (node (lf 15100813457) (lf 4228358195) (lf 9224371956933029675162) (lf 9408965512754617893054))) (node (node (node (lf 253969) (lf 3244381) (lf 253969) (lf 253969)) (lf 127005875298467) (lf 125908377215173) (lf 15504007331)) (node (node (lf 12147925125) (lf 116560447045686) (lf 12147925125) (lf 12147925125)) (lf 3288719399) (lf 1513262256791060496) (lf 15906726059)) (node (lf 87971266199692) (lf 33538661720085) (lf 6510288983) (lf 2056371)) (node (lf 12013838499) (lf 1423172670715232300) (lf 69825498701915) (lf 3178761)))) (node (node (node (node (lf 2483200005) (lf 3326235) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 140200686117047) (lf 1144037465621479638)) (node (node (lf 10805715081) (lf 3187075) (lf 10805715081) (lf 10805715081)) (lf 128105521160357) (lf 44535120437257) (lf 4353927054535982596134)) (node (node (lf 118209782161559) (lf 1638472) (lf 118209782161559) (lf 118209782161559)) (lf 26941189365801) (lf 14698602707) (lf 1648378493627318318)) (node (lf 10671579287) (lf 531458844581576742) (lf 119311441666201) (lf 16577781943))) (node (node (node (lf 40134925950981) (lf 3309873) (lf 40134925950981) (lf 40134925950981)) (lf 125906229469349) (lf 35738289143856) (lf 141302345490653)) (node (node (lf 10403094675) (lf 105564391079976) (lf 10403094675) (lf 10403094675)) (lf 129204227498147) (lf 876635) (lf 57731273269289)) (node (node (lf 88520954929289) (lf 1867876) (lf 88520954929289) (lf 88520954929289)) (lf 97318390276241) (lf 121510599237781) (lf 16040730801)) (node (lf 10625756950164884619280) (lf 101717107974313) (lf 8255168603) (lf 572024230805094462))) (node (node (node (lf 900803498022609028) (lf 3293515) (lf 900803498022609028) (lf 900803498022609028)) (lf 56628540203047) (lf 1613893) (lf 9445746396616225063072)) (node (node (lf 10268876947) (lf 1409068) (lf 10268876947) (lf 10268876947)) (lf 3984766962290204688420) (lf 15906513101) (lf 1925227)) (node (lf 14698143899) (lf 3691405331) (lf 9076798002144061571270) (lf 1007699)) (node (lf 123708011454617) (lf 8254890011) (lf 1567305453124927564) (lf 17248821441))) (node (node (node (lf 1302673) (lf 3277151) (lf 1302673) (lf 1302673)) (lf 1035927981531652258) (lf 125908377182341) (lf 55531981545509)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (lf 7449468971) (lf 15101206729) (lf 59930565189677)) (node (lf 120957017686156) (lf 270245118056103956) (lf 5973401625) (lf 1126035161941164210)) (node (lf 15235113123) (lf 4362592287) (lf 69825498701855) (lf 3162383))))) (node (node (node (node (node (lf 286739) (lf 3326223) (lf 286739) (lf 286739)) (lf 55528088969251) (lf 69823350956079) (lf 12913288357382577635358)) (node (node (lf 2214731789) (lf 3195245) (lf 2214731789) (lf 2214731789)) (lf 26940786647049) (lf 56630687899719) (lf 128108474179749)) (node (node (lf 47830836387863) (lf 117660629778496) (lf 47830836387863) (lf 47830836387863)) (lf 11879702699) (lf 1728595) (lf 15906726061)) (node (lf 6375612447) (lf 101167217918116) (lf 48933972287513) (lf 974903))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (lf 88255274414894044026257412) (lf 864796144030826654) (lf 1843297)) (node (node (lf 14027202705) (lf 105563317338136) (lf 14027202705) (lf 14027202705)) (lf 8560118005452542083208) (lf 119310502125765) (lf 9076870068535266394278)) (node (node (lf 963857191877664914) (lf 1736788) (lf 963857191877664914) (lf 963857191877664914)) (lf 35737416605713) (lf 51132995624981) (lf 17114718439)) (node (lf 14966841503) (lf 100617327796375) (lf 1008925627905638600) (lf 1040507))) (node (node (node (lf 9740061028098951421956) (lf 3178821) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125906229436549) (lf 106115691389105) (lf 141302345474257)) (node (node (lf 7748434236364146507923) (lf 125355600674856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1417261) (lf 15705260236) (lf 15638257893)) (node (lf 119309428072601) (lf 106114751733905) (lf 990909030104334484) (lf 1153052362330144976)) (node (lf 106113677910169) (lf 106115288703145) (lf 16846135515) (lf 140204578824415))) (node (node (node (lf 9731940485) (lf 3342673) (lf 9731940485) (lf 9731940485)) (lf 100616656707747) (lf 55531042086981) (lf 7181492323)) (node (node (lf 117110136283283) (lf 116560312827956) (lf 117110136283283) (lf 117110136283283)) (lf 1062946280693907620) (lf 15906611405) (lf 8255299691)) (node (lf 10403094669) (lf 12148170899) (lf 9076798001593970114710) (lf 549504032302579762)) (node (lf 2885984291) (lf 549473243426537498) (lf 123709890928845) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3211543) (lf 1335443) (lf 1335443)) (lf 29140078370853) (lf 8523341879) (lf 140202833862871)) (node (node (lf 5435957257) (lf 3162479) (lf 5435957257) (lf 5435957257)) (lf 468400752277356552) (lf 127008023060679) (lf 1044961022799544484)) (node (node (lf 10256632915856673923090) (lf 1572928) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12819226795) (lf 6107619411) (lf 15906480301)) (node (lf 4228112407) (lf 101167217803412) (lf 6510288921) (lf 7986798679))) (node (node (node (lf 11074183301) (lf 3162411) (lf 11074183301) (lf 11074183301)) (lf 99517413499043) (lf 1144019320927797406) (lf 53332555735073)) (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (lf 3154485291) (lf 8560262142083443769540) (lf 9076870067985174806694)) (node (node (lf 13745439023113) (lf 126458199326806) (lf 13745439023113) (lf 13745439023113)) (lf 97318524526761) (lf 414379549934632980) (lf 140203773452463)) (node (lf 53328528793625) (lf 7010591510958326464662) (lf 1008925627771322520) (lf 17114816731))) (node (node (node (lf 110511187370117) (lf 3227975) (lf 110511187370117) (lf 110511187370117)) (lf 1368103) (lf 141300197695665) (lf 123709622460577)) (node (node (lf 46732801122323) (lf 100067101294636) (lf 46732801122323) (lf 46732801122323)) (lf 33538124898341) (lf 7315529805) (lf 15638257833)) (node (lf 7969822190145161576596) (lf 1466419) (lf 52232641372183) (lf 1153052362061512880)) (node (lf 12953329817) (lf 864792845495992488) (lf 14967070875) (lf 9445881521099733975230))) (node (node (node (lf 11610988677) (lf 3342675) (lf 11610988677) (lf 11610988677)) (lf 127005875314855) (lf 11953940565911115702276) (lf 15772459235)) (node (node (lf 99516071190661) (lf 139650057355316) (lf 99516071190661) (lf 99516071190661)) (lf 1062946280693858444) (lf 53331750395921) (lf 16040960235)) (node (lf 14832378005) (lf 1482805) (lf 5973401685) (lf 2023603)) (node (lf 3615787041520735256611) (lf 4362575917) (lf 1008927827197329612) (lf 3293443)))) (node (node (node (node (lf 2483101701) (lf 3195163) (lf 2483101701) (lf 2483101701)) (lf 55528894308389) (lf 69823216672799) (lf 122610245099679)) (node (node (lf 2951695242168969035784) (lf 3309935) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 97318121824393) (lf 1646665) (lf 61029808365607)) (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (lf 16040583343) (lf 14430150867) (lf 69826438324327)) (node (lf 10805829783) (lf 30239992635415) (lf 119311441764505) (lf 17114783959))) (node (node (node (lf 1122313) (lf 3178801) (lf 1122313) (lf 1122313)) (lf 95119098552453) (lf 35738356162593) (lf 436900846807679008)) (node (node (lf 5570224147) (lf 94569274638376) (lf 5570224147) (lf 5570224147)) (lf 10994736874783114616866) (lf 8560262142083443769480) (lf 57731273498665)) (node (node (lf 396330512580509704) (lf 126458870415456) (lf 396330512580509704) (lf 396330512580509704)) (lf 11879702697) (lf 121510330785941) (lf 16040927441)) (node (lf 53330676293657) (lf 9076653869361651826838) (lf 8255152219) (lf 69827243663423))) (node (node (node (lf 110512261177481) (lf 3195211) (lf 110512261177481) (lf 110512261177481)) (lf 56628003282983) (lf 1153027620231053472) (lf 9445746397716005191840)) (node (node (lf 46732801122309) (lf 117659287601196) (lf 46732801122309) (lf 46732801122309)) (lf 33538124849165) (lf 7315496973) (lf 128108474212521)) (node (lf 1269787) (lf 3557187603) (lf 4353854988144777674774) (lf 974931)) (node (lf 15101075617) (lf 4228358187) (lf 1810525) (lf 17249067233))) (node (node (node (lf 385041) (lf 3277149) (lf 385041) (lf 385041)) (lf 127005875364007) (lf 117111478853765) (lf 15772442787)) (node (node (lf 14295408773) (lf 117659958689846) (lf 14295408773) (lf 14295408773)) (lf 4228259887) (lf 14027432137) (lf 16040943787)) (node (lf 120957017735316) (lf 32988906012708) (lf 53332287348761) (lf 1859795)) (node (lf 11476983971) (lf 1564735) (lf 53332690034719) (lf 3227913)))) (node (node (node (node (lf 4630683653) (lf 3178785) (lf 4630683653) (lf 4630683653)) (lf 55528357404677) (lf 140200686117039) (lf 1008928926708973726)) (node (node (lf 11879456905) (lf 3219847) (lf 11879456905) (lf 11879456905)) (lf 128105521160329) (lf 3837319128084159971396) (lf 4353900032388126785574)) (node (node (lf 100615985488019) (lf 139651399532616) (lf 100615985488019) (lf 100615985488019)) (lf 35737416622125) (lf 14430134419) (lf 1648386740300103726)) (node (lf 12819095707) (lf 531458844581576726) (lf 123709622493385) (lf 16577650871))) (node (node (node (lf 22541666230281) (lf 3195197) (lf 22541666230281) (lf 22541666230281)) (lf 125905424130181) (lf 35738289143840) (lf 123710025179345)) (node (node (lf 14161191059) (lf 109962437656616) (lf 14161191059) (lf 14161191059)) (lf 95669055742114) (lf 181426532859980) (lf 7047258185)) (node (node (lf 119307817394327) (lf 139653278580836) (lf 119307817394327) (lf 119307817394327)) (lf 11879686313) (lf 119311307415701) (lf 17248919785)) (node (lf 10625756967207516225552) (lf 101717107974297) (lf 6376087579) (lf 572024230804963390))) (node (node (node (lf 900812294115631236) (lf 3342667) (lf 900812294115631236) (lf 900812294115631236)) (lf 10846928735012546469922) (lf 55530505183301) (lf 1859683)) (node (node (lf 99516071190675) (lf 139649520484396) (lf 99516071190675) (lf 99516071190675)) (lf 3984766962290204688396) (lf 14027432077) (lf 7449976939)) (node (lf 14698111123) (lf 417827) (lf 8191327264458147414166) (lf 1007667)) (node (lf 123708011454609) (lf 8254906411) (lf 1567303803656110156) (lf 141304291655872))) (node (node (node (lf 1433745) (lf 3318163) (lf 1433745) (lf 1433745)) (lf 1384489) (lf 954875284611965060) (lf 486445941139456068)) (node (node (lf 17044108140563) (lf 1490998) (lf 17044108140563) (lf 17044108140563)) (lf 4228243495) (lf 123709085524113) (lf 59930162339885)) (node (lf 1302559) (lf 32988905898004) (lf 53332287332425) (lf 2023543)) (node (lf 8338730055520019054755) (lf 8523358271) (lf 69825364451415) (lf 3211535))))) (node (node (node (node (node (lf 141839281831940) (lf 3178773) (lf 141839281831940) (lf 141839281831940)) (lf 29140078338083) (lf 69823350956063) (lf 123710025195735)) (node (node (lf 5435957261) (lf 3244397) (lf 5435957261) (lf 5435957261)) (lf 468400752277372964) (lf 179226167279687) (lf 130307497435301)) (node (node (lf 47832447000599) (lf 123158187999296) (lf 47832447000599) (lf 47832447000599)) (lf 11879702695) (lf 5839167571) (lf 130307900350637)) (node (lf 2080595991) (lf 101167217918100) (lf 5973385241) (lf 8523800679))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (lf 95119098552483) (lf 1144019871287656622) (lf 53332690051153)) (node (node (lf 7674638256168252833928) (lf 109961363914776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560118009301034123400) (lf 128107668906183) (lf 8781695141208057757862)) (node (node (lf 963870386419851410) (lf 139652204838996) (lf 963870386419851410) (lf 963870386419851410)) (lf 35737416572945) (lf 46734814781461) (lf 16040911023)) (node (lf 8191210140627843104918) (lf 105015642742935) (lf 1008925627905638552) (lf 1007723))) (node (node (node (lf 9740205143287027277828) (lf 3195205) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 6641602578041397330052) (lf 106115691389089) (lf 123709890896033)) (node (node (lf 1220629) (lf 126455112319016) (lf 1220629) (lf 1220629)) (lf 26941055131685) (lf 1679437) (lf 128108608659657)) (node (lf 119309428007049) (lf 12953460905) (lf 990910679573102740) (lf 1153052362330144944)) (node (lf 123705863954585) (lf 106115288703129) (lf 14832853147) (lf 140203773386943))) (node (node (node (lf 112709673787525) (lf 3227987) (lf 112709673787525) (lf 112709673787525)) (lf 127004935774371) (lf 55531042021381) (lf 6913024035)) (node (node (lf 10268876933) (lf 117659824472116) (lf 10268876933) (lf 10268876933)) (lf 8707655931444491223180) (lf 8707854109071898083468) (lf 7449960491)) (node (lf 14832328853) (lf 12282388643) (lf 1777753) (lf 2056439)) (node (lf 2886000675) (lf 549472143243821082) (lf 15101305045) (lf 3252619)))) (node (node (node (node (lf 10872832132) (lf 3227927) (lf 10872832132) (lf 10872832132)) (lf 24741763391493) (lf 8523341871) (lf 123710025162911)) (node (node (lf 3288604689) (lf 3211631) (lf 3288604689) (lf 3288604689)) (lf 97318121824421) (lf 14362935495) (lf 1062975421309026468)) (node (node (lf 10256777031044749778962) (lf 139650862661696) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16040452267) (lf 5839151123) (lf 130307497500845)) (node (lf 6375596055) (lf 1499191) (lf 5973286937) (lf 7986798647))) (node (node (node (lf 13221666949) (lf 3195179) (lf 13221666949) (lf 13221666949)) (lf 125905692565667) (lf 1581121) (lf 436900847076180048)) (node (node (lf 5570207763) (lf 125354526933016) (lf 5570207763) (lf 5570207763)) (lf 3020251171) (lf 7969930299079227113608) (lf 1908841)) (node (node (lf 18143619768329) (lf 1753174) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783085) (lf 396363501956268052) (lf 1144045712696983726)) (node (lf 53330676293663) (lf 9076653869361651925158) (lf 1794139) (lf 139654822969562))) (node (node (node (lf 110512261111941) (lf 3260743) (lf 110512261111941) (lf 110512261111941)) (lf 30239321546787) (lf 869299194036617376) (lf 141302345441441)) (node (node (lf 29138736029701) (lf 105564659515436) (lf 29138736029701) (lf 29138736029701)) (lf 33538393350181) (lf 6241755205) (lf 128108608430249)) (node (lf 7969822186296669536392) (lf 3691421747) (lf 4353854988144777773126) (lf 1153051262549885104)) (node (lf 15100813465) (lf 833265998702641304) (lf 14698569883) (lf 9445881521099197104318))) (node (node (node (lf 13758734477) (lf 3178845) (lf 13758734477) (lf 13758734477)) (lf 100617059360931) (lf 117111747322053) (lf 15369789603)) (node (node (lf 117108257235077) (lf 105565330604086) (lf 117108257235077) (lf 117108257235077)) (lf 1433647) (lf 53331750363153) (lf 15906726115)) (node (lf 14832377997) (lf 33538661834773) (lf 48934106603545) (lf 2056419)) (node (lf 11208532131) (lf 4094074925) (lf 1826911) (lf 3326211)))) (node (node (node (node (lf 4630585349) (lf 3244315) (lf 4630585349) (lf 4630585349)) (lf 55528088969221) (lf 106115691372719) (lf 140202699612319)) (node (node (lf 9731940489) (lf 3342703) (lf 9731940489) (lf 9731940489)) (lf 97318121808009) (lf 44535120453701) (lf 61029808136231)) (node (node (lf 100615985504407) (lf 125357748158536) (lf 100615985504407) (lf 100615985504407)) (lf 8781505959783715651750) (lf 14698586323) (lf 69826438324271)) (node (lf 12819112095) (lf 34638307581975) (lf 123709622509769) (lf 17114783927))) (node (node (node (lf 22541666164741) (lf 3211569) (lf 22541666164741) (lf 22541666164741)) (lf 125905692598437) (lf 35738221944865) (lf 436899747296051232)) (node (node (lf 3025491222364862709779) (lf 98967321215016) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 96218878664867) (lf 8560262142083443753096) (lf 7047274569)) (node (node (lf 396334361072549896) (lf 1835104) (lf 396334361072549896) (lf 396334361072549896)) (lf 12953460911) (lf 117112149942421) (lf 17248936145)) (node (lf 53330676293649) (lf 9076653868811560468630) (lf 6241869851) (lf 69826438225983))) (node (node (node (lf 110512261243017) (lf 3244363) (lf 110512261243017) (lf 110512261243017)) (lf 56628540153895) (lf 9445602264933327044768) (lf 9445746397716005126304)) (node (node (lf 10182836929063844724740) (lf 123156845821996) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 59927477723173) (lf 14027432133) (lf 15638012073)) (node (lf 1270064574955216914) (lf 450611) (lf 119311441748167) (lf 974899)) (node (lf 106113677861009) (lf 8254906429) (lf 53332555817045) (lf 17249067201))) (node (node (node (lf 385055) (lf 3211615) (lf 385055) (lf 385055)) (lf 819750800968704162) (lf 125907571875973) (lf 1053968771944571042)) (node (node (lf 14295670933) (lf 123157516910646) (lf 14295670933) (lf 14295670933)) (lf 7449485359) (lf 15101206733) (lf 9224444023324234498218)) (node (lf 120957017735308) (lf 32988906012692) (lf 5973401673) (lf 1859763)) (node (lf 12013854883) (lf 4362592311) (lf 69825498701911) (lf 3178765)))) (node (node (node (node (lf 4630814725) (lf 3244321) (lf 4630814725) (lf 4630814725)) (lf 55528894275589) (lf 140200686117023) (lf 1144037465621479582)) (node (node (lf 14026940553) (lf 92369177608216) (lf 14026940553) (lf 14026940553)) (lf 6789194545579406164104) (lf 3837319124235667931144) (lf 4353927054535982366758)) (node (node (lf 118209782145171) (lf 117661971955796) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622121) (lf 14698569875) (lf 16040943847)) (node (lf 14966579355) (lf 531454995955236886) (lf 123709622493337) (lf 2056315))) (node (node (node (lf 40133852274697) (lf 3244349) (lf 40133852274697) (lf 40133852274697)) (lf 99517413499013) (lf 292768064666468384) (lf 123710025179297)) (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (lf 1053937981860438178) (lf 1794253) (lf 7047258153)) (node (node (lf 119307280507017) (lf 1884262) (lf 119307280507017) (lf 119307280507017)) (lf 106114751766673) (lf 990910679573217476) (lf 17248919729)) (node (lf 10805829785) (lf 106115288719529) (lf 4501428942933745877018) (lf 572024230268092478))) (node (node (node (lf 900812294652502148) (lf 3178833) (lf 900812294652502148) (lf 900812294652502148)) (lf 10847144907794660253730) (lf 55531042054213) (lf 6913040483)) (node (node (lf 117108257235091) (lf 100067638165556) (lf 117108257235091) (lf 117108257235091)) (lf 95119232770189) (lf 14832738501) (lf 7315742819)) (node (lf 119857371898002) (lf 417811) (lf 9076798002144061571222) (lf 811091)) (node (lf 8265006124671624741008) (lf 279256165601591322) (lf 123709890978005) (lf 3162371))) (node (node (node (lf 1433759) (lf 3342687) (lf 1433759) (lf 1433759)) (lf 26940786663461) (lf 1026932878649892996) (lf 486445941139456036)) (node (node (lf 30238247673875) (lf 139650191573046) (lf 30238247673875) (lf 30238247673875)) (lf 7449468967) (lf 14027399313) (lf 13429720636300764741676)) (node (lf 2214846491) (lf 101716973740197) (lf 6510288981) (lf 1040503)) (node (lf 1351717) (lf 35738356211759) (lf 69825364418591) (lf 3244303))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24824a2c4730a7d 0x22aa4a3c91f0ae6 0x24524a4c5730b1a 0x244a4a5c9290aee) (w 0x252e4a585730b12 0x25362a887630739 0x253e08585f90802 0x95c34d87610735)) (q (w 0x1b3413682a692a3 0x255611c800e92a7 0x70c04049578452 0x8cc1c2495983a6) (w 0x1fec44d883492b7 0x11624aec0790652 0x1fc43f7495f8796 0xd243a64961800e))) (q (q (w 0x226442b49638a02 0x259600384bd0fca 0xdda4b3c0fb0739 0xd441ba4969869e) (w 0x1f963f387e492d7 0x22743fe47e7800e 0x25b600380790fc6 0x25be004800d0491)) (q (w 0x197c4b8c2110cfd 0x25d603482ec92e7 0xe1a4bbc5010cad 0x6d421e497981d2) (w 0xba40f882c292f7 0xd441bb497d85da 0x260610a837492ff 0x260e1a48051054d)))) (q (q (q (w 0x1a2a4a8c78f12a1 0xe6a4c2c70b0482 0x774040498784ae 0xd0422a49898392) (w 0x26360fa827a9317 0xdd24c7c21b06e9 0x1fc44024991841a 0x201642887f180f2)) (q (w 0xe7a4c9c6d3122d 0x26563c7869b0ec2 0x24624cbc0f70715 0x14642a049198d72) (w 0x14542ad499981be 0x26762bd89129337 0xd0c17680990e9d 0x95c34d499f8e16))) (q (q (w 0x268e0ce85d29343 0x1a924d2c5150abd 0x17dc31949a78cd6 0x19ac36486a49353) (w 0xd9407283869357 0x26be28a8560935b 0x14ce3ba85330d19 0xebc1d981a10249)) (q (w 0x1ff444e88549363 0x1ef24d9c079097a 0xd1c3a649b5881a 0xf1c1e488ba936f) (w 0x264e4c988bc9373 0x3124ddc3470e8d 0x37c00749bd8a32 0xf241e588e0937f))))) (q (q (q (q (w 0x20be44e882e9383 0x1b5415149c3901a 0xd1c46749c5846e 0xf1414f49c7867a) (w 0xe1a4e4c3390466 0x27361b289cb81ba 0x20524e7c0e51379 0x27464068815913a)) (q (w 0x14ba4e9c7950abd 0x275e2b689d58a0e 0x1dd433789bf0a85 0x12cc26b848093b3) (w 0x145c2a049db896a 0x277e1b1838493bb 0x2024f0c2290709 0x9a415349e38666))) (q (q (w 0x105c1d649e58666 0x27a60cb808093cf 0xd9c1d649eb8612 0x1db41da49ed84ca) (w 0x279e4f3841713df 0xd3c1bc49f184d2 0x106c3cb87ca93e7 0x197c358868093eb)) (q (w 0x9941b383b293ef 0x27ee13182a293f3 0xaa24fec4730d19 0x15824ffc3390466) (w 0x213a500c48d0f32 0x9b4152484f9126 0x8cc19e82a89407 0x281e1168384940b)))) (q (q (q (w 0x1a22504c22d0715 0x8ac1524a0b8cd6 0xcf411b82a8941b 0x28461f888da941f) (w 0xeca509c2690101 0x7bc1544a1584ca 0x107c0404a17854e 0x1b5c50b4a19883a)) (q (w 0x287607083869437 0x1a0250fc7750a81 0x17dc3de4a218cba 0x18343ca87cc9447) (w 0x289e009837c944b 0x113a514c4fb0ca5 0x1ba41f44a2b868e 0x28b63cb83b08dd3))) (q (q (w 0x12f2517c23b0711 0x19bc3454a3190aa 0x28d624685649467 0xde251bc79d0761) (w 0x1c2c3484a3986a2 0x11cc51ec2371477 0x29062398688947f 0xa9a4ffc3c513fd)) (q (w 0x10341ce4a438622 0xcd43a64a458f16 0x1d743de4a478e52 0x1e941f04a498eae) (w 0x1f043a887be9497 0xddc3b1852e8f7f 0x293606985850f83 0x293e24f808d0939)))))) (q (q (q (q (q (w 0x187a528c5070aa1 0x19f2529c19f0b9a 0x110252ac6dd0dc6 0x123a52bc08b0112) (w 0x1f8a52cc4930d9e 0x197c33f4a5b913a 0xd441f5837494bb 0x1f8442984bc94bf)) (q (w 0xd2c19b80808fc3 0x1a8c3b787ca94c3 0x2996077854294c7 0x1c0c533c66d0d11) (w 0x29ae19a808094d3 0x156a536c1170101 0x1a8a537c6070a36 0x1a32538c71f0ce2))) (q (q (w 0x1a32539c23d08f6 0x29d633584730d8e 0x201a53bc4790a7d 0x1c06c87df1136) (w 0x29e611e82a4900f 0x75c1a283cb08ad 0x29f6069837c94f7 0x29fe12b86bb0511)) (q (w 0x1ad4540c257050d 0x14de29b847c9507 0x261a542c6c90541 0x1b1c35449878f1e) (w 0x2a1e3358799091a 0x11f2544c11b0765 0x1a2c34684e1004a 0x2a2e539823d054a)))) (q (q (q (w 0xfbc546c3511321 0x2a4607d8132951f 0x4d2549c4770d19 0x57a54ac0430b1e) (w 0x7d41614a978336 0x164c29f4a998616 0xe6a54dc77108de 0xbb254ec2530812)) (q (w 0x93434e4a9f80de 0x12f43f588589543 0x21661f6843a8fd7 0x1a3a551c20f0519) (w 0x9941d74aa588f2 0x2aa609d829e954f 0xde2555c5ef0cad 0x7fc52f4aad81a6))) (q (q (w 0x2ac6069852e955f 0x2ace3b786d50d15 0x4e255ac7811281 0x2ae62c28ab78086) (w 0xec255dc3f5075d 0x117c2984abd8236 0x18c62f78630957f 0x14ba560c57d157d)) (q (w 0x2a5a561c6810ebe 0x6d40994a97817e 0x9341434ac58b02 0x2b2608d8560958f) (w 0x14aa565c65f0cf9 0x215c25e4acd8a0e 0x2b3e3c288fe90af 0x25ea568c11f0765))))) (q (q (q (q (w 0xa32569c3ed07ee 0xfdc4c34ad58086 0xfd41d84ad786ae 0x1b143454ad981f6) (w 0x2b76120838a95b7 0x2b7e11d83c50709 0x2b8623886d10d11 0xeba571c5070a59)) (q (w 0xfdc1cd4ae584da 0xa1a574c35715cf 0x67c0af4aeb8d5e 0x2bbe10a8a5e95db) (w 0xe1a578c45b093d 0xc842214af381e2 0x1514063837695eb 0x2be632f869895ef))) (q (q (w 0x2023fec7fd00f1 0x1a7257dc33f065e 0x1e441ce4afd890a 0x9944d84aff820e) (w 0x2c0e128869c9603 0x2b2a582c7630a59 0x8544f94b0788be 0x40c07f896c9613)) (q (w 0x2c363ad852c9617 0x2c3e332866712c9 0x4e2588c767075d 0xc2c1db4b1381a6) (w 0xec418889e8962b 0x13bc25049e98766 0x14542c98540962f 0x2c6e1a7839e9633)))) (q (q (q (w 0x2c761a883eb06ed 0x12f258fc24d076d 0xf141c6485d90ba 0x158c28d861e9643) (w 0xefc4f84b238ac2 0x1e4c39286a293e3 0x1fd644c87f4964b 0xa9a593c0ff0269)) (q (w 0x22644244b2980ae 0x226c3ef80069093 0x14342f8854e9657 0x2cbe02a82a6965b) (w 0x1bd415f4b318692 0x2cce3ce877a857f 0x2cd607d85ef0abd 0x115a582cb0506ed))) (q (q (w 0x2ce61df8b37868e 0x157a59dc66b1649 0x1d5c1bb4b3d81f6 0x29e60278a78967f) (w 0x269a5a0c34508b1 0xd414449a78d8a 0x2d1628385529687 0x2d1e381866d0d15)) (q (w 0x1d9c3e74b498da6 0x14405347cf8fa2 0x2d2e08d81508fa3 0x2d3621084230101) (w 0xdd24f1c34513c5 0x2d461068b4f869e 0x231a48cc9191179 0x246648c86c30d6e))))))) (q (q (q (q (q (q (w 0x2d4e20c84170101 0x2d5626f84d90959 0x156a55ac77f1569 0x2025abc5c30b82) (w 0x1c4c3dd4b598342 0x13125aec3f516b7 0x1d3c5afc4e50dda 0x44c0a44b618e9a)) (q (w 0x259e4b3814c96c7 0xec41d781171425 0x2d9e08a855e96cb 0x2da63af85270d01) (w 0x2dae283856d0a55 0x26025b6c0350969 0x1c143a54b6f869e 0x6a422a4b718e42))) (q (q (w 0x1b2c392874c96e7 0x2dde1a7839a96eb 0x2de63c1878511e9 0x2dee2bf856d1251) (w 0x2b3a5bec34f130d 0x1c945314acf8efe 0x2dfe2a6869c94c7 0x52a400c8931001)) (q (w 0x5325c0c0fb006a 0x12342b14b8381f6 0x1dac2b14b858f32 0x226c40e455d8aba) (w 0x1e40dc85638ff6 0x158e2b180788373 0x1a2240ec799134d 0x14aa4d3c66b0d8a)))) (q (q (q (w 0xf3c22c4b8796d2 0x2e2e06989689713 0x1d2a0fbc1f70ef5 0x1bda26cc4d909ca) (w 0x54a5c6c7750ee2 0x46c2ae4b8f80ae 0x2e4e3b983ae9723 0x2e563ce81210761)) (q (w 0x223a5cbc5a31451 0x12f438d8855113a 0x10a403f842690ab 0x10a62f787bc884f) (w 0x55c00387e5102d 0x2e66066896c8fcb 0x19a43f788431101 0xcc40404669800e))) (q (q (w 0x1cec3e743318686 0xde23f7c6110cae 0x220c37f48818ec2 0x1bfe25e88531136) (w 0x88c3ef889b1045 0x47c1d84223800e 0x214e3b0867e8fbf 0x1a925cdc70d05d1)) (q (w 0x19bc0fe4b9d8ede 0x2e7e069837683fb 0x1a0a4f5c0a113d5 0xaec1724ba188be) (w 0x2e9612b82889747 0x1a5d3c45f093d 0x41c1cf47e38fc6 0xd4c10987e69753))))) (q (q (q (q (w 0x296c4064bab86aa 0x2eb60878a5b800e 0x1542400c80100f1 0x1a8a5d7c507020e) (w 0x1a6a5d8c799091a 0x1f5c22b4bb38cbe 0xc3c15f4bb58836 0x251e5bd8946857f)) (q (w 0x281a4c6c30b1319 0xefc4f24a0786c6 0x283e3698a0e93cb 0x2822522c3571489) (w 0x1ac452e4a0986c6 0x2cc636b8b3094bb 0x2eba589c5871625 0x1ad44b94b7b8ade))) (q (q (w 0x2ebe2b68ae292e7 0x2d924a7c791129d 0x1fa40034b658786 0x1e3f680068fd3) (w 0x1e23f6c7ff00f1 0x200c03c47fb8ff6 0x12f642d84bc80f3 0x144a3ffc8690a25)) (q (w 0x219c289480390da 0x144e435851290b7 0x2232416c89b1059 0x226c3fd48679136) (w 0x1fe644e87f88ff7 0x20f2404c89d1011 0x2274423483d913a 0x21a644e8870908f)))) (q (q (q (w 0x1f8a435c89d1109 0x227451847e3913a 0x213644c884c90db 0x203a405c8991015) (w 0x2264413480f9132 0x216e44c885a904f 0x1a3f4c8930fd1 0x21f403c400790fa)) (q (w 0x12f643e84bc80f3 0x204a289c87d0a25 0x210c40d48139086 0x20ae421882a9037) (w 0x14da420c8431081 0x1e445bd4537805e 0x1a9c3b486aa9087 0x1aae1a7839c8d4f))) (q (q (w 0x1d92438c7790a89 0x1ffc4b0887d8cc6 0x17cc2fb885d0fd6 0x22363308764910b) (w 0x1512449c049014d 0x1f9a44cc4e509c2 0x29a44dc35306aa 0x124244ec05309fe)) (q (w 0x28c62ae855f0f32 0x2dee2c68589114d 0x2ede2bb858f1155 0x26765db899d114d) (w 0x2ede19c83cb089d 0x2ee639586710ded 0x2eee28087d50cb5 0x49a5dec7710a81)))))) (q (q (q (q (q (w 0xe6a5dfc19b017e 0x8441464bc18f16 0x1a2c270847c9787 0x201424544e18d1a) (w 0x93c1008288978b 0x2f262308530978f 0x18125e5c24f1615 0x2f3631b86350bae)) (q (w 0xe6c5e5c2531795 0x1e2c1ab8a45179f 0xc8442c4bd1881a 0x2f4e3ba855a90b3) (w 0x2c40ab89d1021d 0x5dc070815e93a3 0x20cc15a4bd582f6 0x2f663738bd7800e))) (q (q (w 0x28725d3c6c1174d 0xd8c0074a1d86ca 0x5d41c380c117b7 0x1e444a871a8183) (w 0xfa417d86e717bb 0x21fa5efc7a50f76 0x16f40ab86011036 0xfcc41e87fc9037)) (q (w 0x55a41ec1ad0366 0x142c2964be18b7a 0x142c07f80b697c7 0x2f9601b8288816f) (w 0x2f9e157866703d9 0xf45f4c1b30271 0x17cc2fd89b297d7 0xad40ab83e897db)))) (q (q (q (w 0x1e440088331032 0x5ec014838c9067 0x2f42060c0c70182 0xd5c5f583790426) (w 0x2fc622f8ac297df 0x197c34e4bf38d82 0x1e3c12b86b517eb 0x1fb4426848897ef)) (q (w 0x288e3c48a2297f3 0x2fee27784eb17d9 0x6dc10182131731 0x175c2ec885c9733) (w 0x2ffe22f868097fb 0x300606680d512c9 0x2a4a601c45b0d01 0x1e945114c05848a))) (q (q (w 0x302622f84a2980f 0x31c605c0fb0269 0x7fc12683890766 0x30361b0828d0516) (w 0x303e3d283fd1445 0x13c4608c7e110bd 0x197c35a867e9827 0x101420387ec982b)) (q (w 0x120c38986a2982f 0x306e2c28bf29833 0x307612680fb076d 0x1164229841915f5) (w 0x197412686a4983f 0x1ef2610c67f050e 0x175c2964c238822 0x3840074c258a12))))) (q (q (q (q (w 0x18d2614c231184f 0x10645304c2b89e2 0x30be1fe87bc985b 0xe32618c0d31639) (w 0x1c4c3524c33847e 0x14bc2ec846a986b 0x211c3f1850b0a5a 0x19ec29748478ffa)) (q (w 0x85c3f1850b0eca 0x119c3f1467b840a 0x2da43b24c378a5e 0x308a61cc2050cc6) (w 0x30e261dc7a50bf6 0x19944364c3986ba 0x1d9429682610bb2 0x10c195850b0516))) (q (q (w 0x20d441487e30d86 0x1fec03c87fd108e 0x1f92423c587184a 0x158c0de4c3d8162) (w 0x60c0c287bc837b 0x14bc267846a987f 0x21143f1850b0a5a 0x308a620c7fb0ffa)) (q (w 0x30f2611c7a5031e 0x296c0884c3d8b7a 0x3116283850b1887 0x14242eb85f30b7d) (w 0x1d9432f8bde8b7f 0xd7c28580b11882 0x20044088111000a 0x4e42208037063e)))) (q (q (q (w 0x6d46078ac51572 0x14b2623c3fd0f4a 0x4ca624c5090b62 0x1102625c1ab031e) (w 0x4ca626c3270362 0x313e3d28c3f1846 0x314618f83f90875 0x6ac629c3fb0879)) (q (w 0x315e18c828698ab 0x2bfc3de8c490c01 0x2f7a62cc7a5081a 0x21b262dc40d130e) (w 0x14bc3b284650cc2 0x1ff4002850b1882 0x317e40a815698bb 0x209443b8c5904c1))) (q (q (w 0x31863f1882498b3 0x4e4631c03717a1 0x313462781b5188e 0x133c2ed4c4787fa) (w 0x180428389d70a5a 0x1fec400886f10f6 0x21d42ed4c659892 0x14b42678c678fd6)) (q (w 0x14ba634c50713ae 0xa32635c52d099e 0x1f9a636c037003e 0x18143b2810106ba) (w 0x13c423586350cc2 0x30942978c6b10da 0x4441fb8bce98df 0x2f3e3b185070a16)))))))) (q (q (q (q (q (q (q (w 0x31ac63787a710d9 0x217c43d8811179e 0x1ff440087ed108a 0x2f3e0da8c250ff6) (w 0xc7c637c3f90881 0xd7443e846a98e3 0x1f844b0884508d7 0x1ba43b24c7390ba)) (q (w 0x258415783f28dd3 0xacc1f448419082 0x21b463ac35d0f4e 0x13c443188610fce) (w 0x13c4302863498ef 0x1fec400885f10f6 0x161c55c8c7198e2 0xdc09c4c79836a))) (q (q (w 0x7940f3828698f7 0xf9c09a80370fc6 0x205440881570222 0xfe421987fd1002) (w 0xd841e84c7d87ee 0x18da63fc38b071a 0x7fc63f4c8189e2 0x18ca642c28d1907)) (q (w 0xee41c34c878bea 0x199c34e4c8986c2 0x32362eb86329917 0x1eea647c0430511) (w 0xff442c4c9185ee 0xa3409884409927 0xa1c00a828a992b 0x32666358c66992f)))) (q (q (q (w 0x1ff264dcc490a5a 0x21b42208327063e 0x14b463586e30c52 0x32761af850b0eca) (w 0x327e1168a9f0989 0x934650c1ff050d 0x32960d881389947 0xfd458f4ca7807a)) (q (w 0x6b40c68132963f 0xd841dc83849953 0x32b6102867e9957 0xd641cf812d0515) (w 0x104c3fe4caf849e 0x1e1446f4cb1882a 0x115420d83ce9967 0x6d42214cb588b2))) (q (q (w 0x32e61a88b9e996f 0x195a65dc78314a1 0xc8c1464cbd89ee 0x330622d868e997f) (w 0xec2661c35f0fcd 0x33161b083b90836 0x161c06580fd0265 0x23f43ca8cc481fb)) (q (w 0x3ec0828103125e 0x331e205839c998b 0x103422783b911f9 0x1b40074cc987ea) (w 0xe2c1b2836302f6 0x30741454ccb818e 0x333e0218a95199b 0x31e4668c7d71219))))) (q (q (q (q (w 0x1dfc3c18c6b1286 0x161c63ccc250eaa 0x335601b8bce99a7 0x110455c813907f2) (w 0x2fac0da8c47158a 0x814661867a99af 0x33661a08cc89987 0x1bec36e88db0f76)) (q (w 0x119442e86610cfe 0x330a66dc7a51586 0x1fb43fe8cdb042e 0x23f266dc7a50fe2) (w 0x325c0ff8bd11956 0x103c3dd82ff050e 0x1f5c4a187a519b6 0x2fac6698cd7121a))) (q (q (w 0x21da655c587184a 0x326c30087630cf6 0xbfc38b8c69050e 0x1ef43dd8c4918ca) (w 0x329c3bf87a507fa 0x1f6c3ea890d1286 0x32ae2c38cab126e 0x3c12680bf076d)) (q (w 0x33760f0820503da 0x209401e82610515 0x33743f387e30fda 0xfe41ea88db00da) (w 0x110c22083ed07ea 0x1f5c1b0890d036a 0x1e143c0894311fa 0x1df43ab87530efe)))) (q (q (q (w 0x1ea4232885c84c3 0x81461c86810f4e 0x1fc43f687e70cc6 0x31be0da8c6e99bf) (w 0xee417f8ca10719 0x2f4420788fd0f76 0x24343eb89430f4a 0x32c0638cdf18de)) (q (w 0x332c46d4ca181a2 0xf414681ff0422 0x34406582611942 0x31c458817502f6) (w 0x4c417f828a84c3 0x313422087bb19be 0x250c3bf87a507fa 0x24dc3ed87d5121a))) (q (q (w 0x32ac06580d104c2 0x2fac63c41319162 0xb461442618b0e 0xd841dc8c89070a) (w 0x2fac5e88c7991fa 0x33643de4ca18b0e 0x14c4107862911b6 0xdc636828d0272)) (q (w 0x1f5c4a187a51942 0x161c1308cd7121a 0x21e40f087e684c3 0x180464b850b001e) (w 0xbfc64d80f301c2 0x319438b8c7f18d2 0x1ef43dd82411892 0x1e9464983fd11b6)))))) (q (q (q (q (q (w 0x24344a18ca70efe 0x98449b87db0faa 0x1a92130c8b10b0e 0x19ac3928c7f1946) (w 0x250c49f87d70d8a 0x18063be877f0f02 0x904634c3ed11b5 0x10bc0da8c7f0886)) (q (w 0x13b442b4c9b9162 0xf40d980950dce 0x2f443dd83e90fce 0x16fc6648357195e) (w 0x250c22688fd0f4a 0x24343eb80c11912 0x55406880cb1936 0x22c40bd806102ea))) (q (q (w 0xff464a4061818e 0x243463f894303fe 0x18449b87db0faa 0x24ec13080c70c02) (w 0x4e2030c8b10262 0xc7c6238ab919aa 0x3065f581b5158a 0x1e9466d8cc91921)) (q (w 0x30448687d71286 0x161c6128beb19a6 0x31943de41318632 0x1dfc3d283fd04c3) (w 0x24344a18ca7063e 0x161c49b87db0faa 0x16fe19088da889b 0x1b14335890d130a)))) (q (q (q (w 0x1e044a1893f0fae 0x40ab46018efe 0x31e41ab8bd118b6 0x1eec17b88011032) (w 0x1f5c4a187a51992 0x24ec30080c1121a 0x11346128beb0262 0x1c02060c3190b0e)) (q (w 0x1a04159813188ca 0x2d341028cdd0cfe 0x1a403688830fce 0xc7c46d87fb0fda) (w 0xd844868321064e 0x1e144a188fd0fae 0x1df43ab87530efe 0xc9c18f8cde889b))) (q (q (w 0xf9437382b4988f 0x20fc3f6832307e6 0x1eec3f382f71062 0x250c3d28cc91872) (w 0x1134623890d0fae 0xfce0aa831906da 0x31fc226c24111b5 0x207241fc42f0642)) (q (w 0x24bc49f8713049a 0x2bfc4c387bb0736 0x23f43d28cc906ae 0x24343eb8c891286) (w 0xfcc49d8601107e 0x32c068817502f6 0x18418c80c1018e 0x4840d340619162))))) (q (q (q (q (w 0xfa42f7892f02aa 0x2d4c04087bd180e 0xaac03482ef081e 0xb94176884711fa) (w 0x2fac3bf87a517de 0x24ec49b89430e16 0x8541a087db0fae 0x24340ff82130406)) (q (w 0x2a3c618837911b6 0x18447580d306a2 0x1102030c8b10b0e 0x313a060c3fb0356) (w 0x132c63b43f38efe 0x61c3198635006e 0x312c07e8ab90272 0x6b46128ca9158a))) (q (q (w 0x1f543eb8937121a 0x1cc2c383f31286 0x1ca413a83168c03 0x23f449f82ab169a) (w 0x1e143c083e91286 0x20763ab87510efe 0x198437485270cf9 0x149e1f482b50dc2)) (q (w 0x119422f85291901 0xb9407d8b148dd3 0x7fc14286f9026e 0x108437486810cfa) (w 0x1d841ab88fd0f2e 0x20c44318527069a 0x3440658c390fce 0x14aa293c8db0632)))) (q (q (q (w 0x218c42b86e90bb2 0x24fc15c8bb8908f 0x9440ae84c50df2 0x8140f6800f0cfe) (w 0xf6442387e703c2 0x1d643ad87a70f52 0x24dc293875d0f3e 0x55406880cb0faa)) (q (w 0x165c5144b1591b6 0x17fc021892f1236 0x308c3de81370bde 0x2c544a187dd0f4a) (w 0x1a40368081103a 0xc6449d88db00de 0x30441f8859087a 0x161c21783fb0356))) (q (q (w 0x23ac0be807300ee 0x5d40aa817b01a6 0x22c40308601018e 0x250c3bf8c3a8c03) (w 0x24343ed87d7126e 0x18649280610c02 0x180614681e30515 0x28a63ea8cb7126d)) (q (w 0xc845148c931285 0x2c744754a2987da 0x1abc51488db130a 0x24ec35c893f0cd6) (w 0x261447580d30d7e 0x19ac3578a2911b6 0x1afc49d86b9127e 0x32240188c289453))))))) (q (q (q (q (q (q (w 0x1cfc47e86890d16 0x1f5c4a18cc9081a 0x1c4c5d8892e8e7f 0x2c563d287bb180e) (w 0x19ac3ed89370e7e 0x1cfe3eb89431236 0x84c5dcc2031881 0x34c1a88beb06f2)) (q (w 0x2fbc39f88ea97df 0x1f6c49b8b15081e 0x250c48d893b0cd6 0x1dfc58a84110fae) (w 0x1f6c3eb89371286 0x24fc3358a29121a 0x1b0c35c893b1236 0x161c03086af0d7e))) (q (q (w 0x2172030c8b1124a 0x1d6c3d387a918d6 0xdc10b828c8e7f 0x6d46128c709453) (w 0x1dbc3e4860d126e 0x246c365848d0d46 0x250c392892f194e 0x25dc5a687ce962b)) (q (w 0x6d449b8bef8c1a 0x24fc3928b151572 0x31ac4a1892f11fa 0x1dfc3c187850f02) (w 0x2c562c3877d0eaa 0xdc5e7831f18dd 0x6d45628ab90272 0xd743b24bcf994e)))) (q (q (q (w 0x40424487e70cbe 0x24bc283854f14a2 0x13ec32b85ef0c1a 0x1cfc6618c1b1236) (w 0x1fc43f687fd10a2 0x2040348bd49853 0x3022627c6110c12 0x13a427d891b0086)) (q (w 0x216462788da9813 0x119c61482ef07f2 0x195c306892f13ae 0x329c61888eb1812) (w 0x2c545e789371286 0x89456a4c298b0e 0x38400781e11882 0xb141208c7f01e6))) (q (q (w 0x208c475893b1162 0x135403142258ff6 0x80415782db05b2 0xb646678c4085b3) (w 0xfdc47e879706c2 0x236c1f6885907ea 0x30c4475842f044a 0x161c65387fb0fee)) (q (w 0x125423e42259162 0x7843378c410d1e 0x24940708a9f001e 0x24ec12082ed004e) (w 0xc8441f88db0e16 0x30c447582250632 0x22c42c38ca71276 0x12e44194225924a))))) (q (q (q (q (w 0x1d8c28485db18fa 0x14bc4eb8531041e 0x1fec4378c6d051a 0xc65387f10e7e) (w 0x161c01b81390002 0x1a3c368847c8007 0x3c54f866f130a 0x236c070870b0482)) (q (w 0xc18c8321107e 0x23ac49d82250022 0xe49288b11862 0x11f4112c66f0d1d) (w 0x3cc27d84f7001e 0x313c63f865701c2 0x216446d870b0482 0x24ec00182ef07f2))) (q (q (w 0x250c5e789371852 0x2c5461888eb085e 0x249445880610b0e 0x4e463181108007) (w 0x6d45628c0f193a 0x329c4008c651022 0xff43de8c490f76 0x246a16cc5870f4a)) (q (w 0x24dc021865709f6 0xc7c17f8c6f0516 0x1ef43dd85ef05b2 0x2c5400187a507fa) (w 0xe49280611162 0x2dd427f881d0101 0x1a7216cc781127e 0x213432f82ef890e)))) (q (q (q (w 0x13c45ba8863127e 0x195a26ac91b09d2 0x18d449b8c090c1a 0x2ae4561846509aa) (w 0x3a26ac92f0b0e 0x38407988338cde 0x24ec41f86d1130a 0xa1414182d909aa)) (q (w 0x236c48d8105030e 0x4cc09c83191286 0x3041f988591572 0x5f462583fb0356) (w 0x30c44758ca70006 0x249403088b10b0e 0x1eac03784c48007 0x1f2c0bd88db0c26))) (q (q (w 0x110c1fa83ed0f9e 0x1ba434042d98882 0x1f9c41f893b040a 0xc7c3fd87ed10be) (w 0x24dc0da82d9064e 0x23f449f872517de 0x1e0c3c28781125e 0x30c4475877d0ea6)) (q (w 0x34406580c70b0e 0x333409b42d99162 0x24ec66f803d09ab 0x23f464d879706c2) (w 0x31bc22083f507ee 0x34406580c7036a 0xd8458f4ac59162 0x23f414584410f2e)))))) (q (q (q (q (q (w 0x210c07d812d0256 0x17bc306892f14a2 0x2c560d887ec95ab 0x13ec48d80431909) (w 0x2b1449b8ad50cae 0x2b1645880c7085e 0x2b56623883f1275 0x30c447582d9158a)) (q (w 0x34406580c70b0e 0x320c64a42d99162 0x2b54063842f1162 0xb644a1877f07fa) (w 0x32c0638c3111d6 0x1ba216cc8b101a2 0x81434084651822 0x1e9c3d488470fce))) (q (q (w 0x32c29387590eb6 0x1824262452781a2 0x24dc604865716e2 0x5d40aa83190a4e) (w 0x236c063817b00de 0x17bc60486568a4f 0x1e9461d87bd126e 0x20440e85271286)) (q (w 0x20fc0aa80691276 0xc6446d817502f6 0xfec0d580c110b2 0xb6403b807302fa) (w 0x30c44758003018e 0x22c4492858700c2 0x1e4c1dc8c0c8007 0x954129893f11fa)))) (q (q (q (w 0xee422940c18516 0xd5c1ce42d98836 0xb6409988fd0306 0x2e545304527998a) (w 0x106c1dc836108aa 0x1e0c3c2892f11fa 0xe6c5e5839c8dd3 0x93c62e87e6903b)) (q (w 0x1cfc33d82871836 0x10243f687fd0fe2 0x19ee1ab8a29103a 0x20fe100824f050d) (w 0x211e5858a951881 0x11541a088db107e 0xd5c40e83f50812 0x161c6128beb0cf6))) (q (q (w 0x20540ab83e28cf7 0x83c3fe875b107a 0xa34060852f072e 0x31b464b8139026a) (w 0x2fac33d8001006e 0x161c374836d184a 0x243416c88fd06ae 0x11543f78a608183)) (q (w 0x25dc306892e8cf7 0x19ec1fa8a1915fe 0xf8c16483e88cf7 0x20d439f832b02ae) (w 0x1ff43fd87f1102a 0xe6c1ce82f301fe 0x30418c845507ea 0x19ec49b8c2517d6))))) (q (q (q (q (w 0x1ba416c88fd06ae 0x2a8a060c587121a 0x20fc3f382c9806e 0x30606089428fdf) (w 0x1fb418c8caf0fcd 0x20741fa840908aa 0x1c9449f483586ae 0x186412b87cf107b)) (q (w 0xc64530892f0516 0x286409b8455020e 0x20d4041803d0366 0x23f41ab867b126e) (w 0x30406580d105b2 0x250c48685870dd2 0x236c1a08cb48183 0x207233dc8eb151e))) (q (q (w 0x34447e83f506ae 0x298429382d908aa 0x1ba4060807302fa 0x22c42c389430cf6) (w 0x30b42294073921a 0xb661dc80c188b2 0x3fc62d8c5f0ff9 0x1e943de8c49148a)) (q (w 0xd5c206839b04a6 0x13ec251891a8a4f 0x24432b87e318da 0x4e449b8c59011e) (w 0x94c293803d17d6 0xe6c07f85ef049e 0x103452289870f7a 0x23f2293c7a506ae)))) (q (q (q (w 0x1dfc2c3852705b2 0x1b9c44b871a8cf7 0x1eec1f180751082 0x10345e883e9130e) (w 0xb640aa88fd06ae 0x31c06580d102ea 0x1ba61b687a5121a 0x161c37483f30cf5)) (q (w 0x2d4a33dc77f121a 0x24ec22a870b12ea 0x7fc10a88fd0682 0xde41f9852711b6) (w 0x23ac0698351151e 0x2434039877f0cf6 0x22c449285870006 0x2aac2a7400380c2))) (q (q (w 0x1e0c5e7893709f6 0x120c246892f0a0e 0x1ce2c38943164a 0x1e0c221812b0aa5) (w 0x120c246892f0a0e 0x324c4a18073164a 0x1ce2c383ed0642 0x236c4c28c3111d5)) (q (w 0x4ca039c66b00e6 0xfcc4a14527820a 0x149c497848d164a 0xfb457a43f38356) (w 0x23ac4c288db0a4f 0x1cc0d583f301a6 0x23f2039c66b0b0e 0x17bc08387cf0836))))))))) (q (q (q (q (q (q (q (q (w 0x141c3c1854f0aa6 0x2c94241848d125e 0x24ba1f9c5870e4a 0xe6c57f824d150e) (w 0x115233dc357081a 0x7fc1a0899f16a6 0xd44547837911b6 0x19ec47e82d911d6)) (q (w 0x19ac1f989430efe 0x34c37488ea8cf7 0xfcc4a1877f0cf6 0x24fc3358073121a) (w 0x1b0c35c893b1236 0x18400186af0d7e 0x3292001c9251162 0x1e6451a406194ae))) (q (q (w 0xfce1f78cb880e7 0x232233dc51b0ef5 0x198c65646e98006 0x6340c383e8906b) (w 0xe2c12088cc907f 0x267e1b2800e9083 0x128251ac12d0511 0x106c5164aa38086)) (q (w 0x2aae2c78910945b 0x2b1619381b10885 0xcaa38bc7170f75 0x10341f44ad59076) (w 0x2c9620687ba963f 0x1f8a5e7c111026d 0x2c7a5f7c7fd0406 0x85c5614b1f86ae)))) (q (q (q (w 0x9cc3524c0988ce 0x1b2c606c79b0ce6 0xc7c202843a9823 0x30a61cb828a9837) (w 0x1f9a616c35d07cd 0x1f22620c8570cc6 0x1a72623c7210f56 0x60455c4c498ebe)) (q (w 0x40c6634c4f952a 0xd5c54e4c5986ae 0x316e330867c953b 0xf8a62ec2f710a9) (w 0xbdc143417f82fe 0x142c3b24c5f85fe 0x21f21afc35f18c7 0x223c38d487d86ba))) (q (q (w 0x5fc21e4c6d905e 0x63c319417f87f6 0x19844b84c6f8302 0x31de285852e98e3) (w 0x275a63cc66b1309 0xd943bd4c7d818e 0x10243f6451f8a3e 0x10346034c818816)) (q (w 0x321637187649907 0xe2a571c56f15c5 0x15bc4ea4c9581c2 0x326e079800e93ab) (w 0x2612613c0f3184d 0x1d7c2954c9d8cde 0xc4c13b4ca18cfa 0x328e1a084588627))))) (q (q (q (q (w 0x1e242a78c190f71 0x1e242fb87b89833 0x100c3c587bc994b 0x32ae3ba85429953) (w 0x1a32656c60d1335 0xe82657c4731956 0xd6c3f14cb5820e 0x4044b64cc386b2)) (q (w 0xda40074101820a 0x1d22663c367198b 0x46c4d74cc989d2 0x143c4b24ccb8f3a) (w 0xef41d94ccd8a1a 0x1bec6384ccf86c2 0xec413a8a6c98e3 0x334e1e08b53075e))) (q (q (w 0x11fa66ac75d0f75 0x14fc66bc541005e 0x2016402848699b3 0x2cd60998b350c65) (w 0x1a6c34c82551009 0x336e10a8680900b 0x2aea66ec84d10ad 0x220466d4cdf849a)) (q (w 0x84c5f74881842a 0x336e22d84ae97df 0x33861a784030739 0xde2535c34914d5) (w 0x212c2434ce3843e 0x142c34e8ce58fc6 0x10f2673c7550a0e 0x33ae2008ce9835e)))) (q (q (q (w 0x2c82676c5a10a85 0x1de42a04cef8476 0x3ec2f78a3099e3 0x33d633586a899e7) (w 0x33de1178243001d 0x2c061b183bb1601 0x220267cc7b70c69 0x7445a0488181a6)) (q (w 0x33f60da844099f7 0x1a6267fc5f70c5d 0xc423e4d01890a 0x175c2ec8c009a07) (w 0x341614281389803 0x299260ac2151829 0x1e8c3dc4d0788ea 0x150c012814e9a13))) (q (q (w 0x1d7c34c4d0b81de 0xd418c829e9a1b 0x1a0401a8cda9a1f 0x34463d189b299b7) (w 0x1754689c5150a7d 0x345e059810c9a2b 0x3466145803502a1 0x153a68dca490735)) (q (w 0x1e846884d1d8a0e 0x1fec3fb80629a23 0x340e68186888fef 0x2c8c3bc81a51729) (w 0x18d2591c55d0ac2 0x2e40914d1f8bde 0x48e2b0855b0346 0xeda690c1ff0715)))))) (q (q (q (q (q (w 0x348e1b3879b04e6 0x432692c01d100d 0x93434f4d278156 0x1f0c18a842a9a53) (w 0xb8c37982c28f87 0x8d403686f385da 0x8401682a49a57 0xdf45d583769a5b)) (q (w 0x34be22d85449757 0x34c620284071365 0xdd2440c45f1101 0x3241bb4d3390a6) (w 0x1ff43f687e31136 0x17e42f889b29a6b 0x34e60d481489a6f 0xc9c69dc1b70885))) (q (q (w 0xffc0db89b29a7b 0x34fe21d844319d6 0x35061fa81a9089d 0x350e1cd827f06e9) (w 0x3516335866f04f5 0x350e1a78d430875 0x351e201878b16ed 0x4da6a4ccc3073d)) (q (w 0x3443f14c299852 0x353609a8d4b8196 0x2d126a7c0c70271 0x1d8c2a94d51890a) (w 0x355666187fc9aa7 0x12142a98763073d 0x355e3c781070af2 0x25b26acc1ff0d19)))) (q (q (q (w 0x15526adc253049e 0x6b409b4d5d890a 0x35860f183749abf 0x29326b1c33d0e8d) (w 0x12142a74a4d88be 0x359e12682889acb 0x153a6b4c15b0ba5 0x22431a4d6b9892)) (q (w 0x6943e5408d811a 0x35b639287930f92 0x35be30687d50f91 0x2cea665c48d1995) (w 0x8dc3454b3b8d8a 0x2ec26b8c66b0e16 0x35ce3358a870626 0x2a7a6bac1c10101))) (q (q (w 0x120c68e4d77867a 0x1c7c33886a49af3 0xd1c1e282a09af7 0x1c7c3388bb09afb) (w 0x36060e88d749aff 0xca263cc6c518f1 0x82c3f343298436 0xca610a83289b07)) (q (w 0x36161ba87610d01 0x1a6a6c3c7611301 0x1fb26c4c2f705e6 0x18dc31980930322) (w 0x6540a74d8b85ea 0x45c0a84d8d82a6 0x9341514d8f8786 0x12346564d918dae))))) (q (q (q (q (w 0x280e1e18a02995b 0x364e595884508d1 0x365622f85831585 0x26ba669c79b19a5) (w 0x26be08d879d0b2a 0x2d4c04081170769 0xed61e583450666 0x1d92620c6611881)) (q (w 0x1d7c33e4d978f42 0x3241bc4d998a5e 0x2e8a6cdc21506aa 0xf1c4e54d9d8e0a) (w 0x8c44ef49cb86ca 0x1eb43ca867a93bf 0x10c2c581388cf7 0x1a643ac87b89b3f))) (q (q (w 0x368624287890bee 0x3a1d6c9ef0759 0x368e11e89ef8456 0xa92568c36915a1) (w 0x92a6d2c2a1013a 0x10f26d3c009001a 0x1b044404da987d6 0x36ae1b3800e9103)) (q (w 0x5426d6c0250901 0xeca6d7c14d0042 0x1ab26d8c36704e6 0x1f326d9c6710e3e) (w 0x1ab26dac6090f5a 0x367a253c6a5094e 0xbc44b64db7836a 0x6dc21a83e103ca)))) (q (q (q (w 0x36ee02a82a89b73 0x1f2a6dec0570551 0x3a6dfc41d0e52 0x370e2a08dc181ca) (w 0x27826e2c7130d4d 0x8f415449e186c6 0x1eea027c04f1b8f 0x37263c384050e32)) (q (w 0xebc1d981a10f85 0x1f9a3e1c26d0d4a 0xfbc46d4dcb840e 0x31242a94dcd91d6) (w 0x2a9e1b38aa69893 0xa9a6e7c2350551 0xeba6e8c2a10046 0xe226e9c2690842))) (q (q (w 0x11fa6eac36501c2 0x375e2a1854109be 0x37662f585e30989 0x4926edc5e10ba5) (w 0x14843bd4ddd86d2 0x377e012829e8a43 0xeba6f0ca530ac9 0x153a6f1c3b30342)) (q (w 0x37962fb8a230eb6 0x379e22e846312c9 0x2bf26f4c4ef0945 0x18da57ec6b30cbe) (w 0x15926f5c4ef036e 0x11fa6f6c51d023e 0x1acc5fa4def8982 0x19cc13386a497eb))))))) (q (q (q (q (q (q (w 0xc1c335827a9be3 0x34b401782a90d1a 0x36026f9c00b0042 0x37d622884530666) (w 0x150401780b9001d 0x16c1524df78a7e 0x2e540404da59b4a 0x16c4f24b9596a6)) (q (w 0x8c1504df980fa 0x279413483331bf2 0x33d63648cf49bf3 0x33ee6fa8cfb16a5) (w 0x3d46fdc0e3001d 0x11cc36a8a669bfb 0x29e636a8a7894cf 0x36ea6ffc45f0a5d))) (q (q (w 0x1e6c67a4e01868a 0x1da43454e0384da 0x343668685529c0b 0x381e32f86b30cfd) (w 0x3826231821f0d01 0x382e2ef85e50989 0x2472706c2571aad 0x11cc2a14e0f890a)) (q (w 0x384e04d805c9c23 0xe2270acd8d024d 0x2ffa70bc0ed0472 0x23725ffc65f0d66) (w 0x17043114e1987e2 0xf401b8d549c37 0x38760fa82789aab 0xfe470fc1b70fd9)))) (q (q (q (w 0xba2710c43b0886 0x5540b483e90556 0x2e8e1178ba282d3 0x37b26bfc6cb1afd) (w 0x1e745684ded8f3a 0x32ee2b68cba95a3 0x3252570c70915c1 0x19ac56d4c9586ca)) (q (w 0x2b263ce8ac895b7 0x374a6b7c7951add 0x1f5c6df4dd38f2e 0x13e36a804e9b7f) (w 0x2e8a359c6b3160d 0xd6c05b4b078e0e 0x2e8e1ae8be6816f 0x298a5f3c6c71ae5))) (q (q (w 0x1c346bb4a638f26 0x35de1df8df89ae7 0xa53cca791515 0x34580400384fa) (w 0x2c060058d2a9517 0x33ea695c6c51ae1 0x1dd46fb4cfb877e 0x34363c68d0c9ae3)) (q (w 0x253265ac7911969 0x1e246f2494d8f22 0x339e3af8ce69bcb 0x32aa05bc0cb016d) (w 0x37de52084730b42 0x13126fcccab0d11 0x30d2711c70d0e0a 0x1e2c6704c35849a))))) (q (q (q (q (w 0x1e3c12b839e99c3 0x1b045e14e25869e 0x389e52489869787 0x38a6116823f001d) (w 0xec22b1c5630375 0x1c0c2624e2b8782 0x23e2717c7091c5b 0x44249ec93d0806)) (q (w 0x2d9a718c8011022 0x2745ac4b678a3a 0x2d6622c84530612 0x286214dc29b0e8d) (w 0x38ce22c84530696 0x4da71ac0791129 0x1ee271bc1b3007a 0x267a71cc7bd0602))) (q (q (w 0x8c41c5499f86c6 0x38f610d837c9c77 0x1af422f85831b31 0x1d3426d87469b33) (w 0x390623d88709c7f 0xba26dfc7731b7d 0xd8c64d4e4380de 0x3022722c38d070a)) (q (w 0x34c2964e4781a2 0x1a2c36a847c9c93 0x392e3ba85170d1e 0x153a5e0c40d1781) (w 0x1a7434f875f0f6e 0x12143c88577130e 0x2c5a726c6bb04ae 0x1c3c2624e4f8082)))) (q (q (q (w 0x1c3c5524e518e0e 0x7fc33f470f845e 0x2a9617482e30df2 0x3540668a5b1a4d) (w 0x394e06687e294b7 0x1d4e3b087530735 0x246a72ac09d00b1 0x207c0dd4e5788be)) (q (w 0xe843ab8398903f 0xe86074838c8733 0x2f025cdc3311735 0x3fc1cf4bc186ae) (w 0xc943fe4e5986b6 0x3976436831d1cb7 0x397e369823b1af9 0x86c1a883ef06e9))) (q (q (w 0x398e1ab839a9cc3 0xa22732c0ab073d 0x95c5e04e67842a 0x39ae0218bc29cd3) (w 0x17dc5118d410c65 0x39b607b8c889a83 0xe6206cc80901b1 0x6dc3f8480984ae)) (q (w 0x39c61de83869cdf 0x1ab2739c3190881 0x226c1ba4bd397a6 0x34ee1928d3a9ceb) (w 0x1fb273bc21b14bd 0x2af273cc0470fea 0x9541454abd8f3a 0x39c61b08e709cf7)))))) (q (q (q (q (q (w 0xeca73ec20d06f9 0x3ec2aa4e7f8226 0x3a0e0fa82769d03 0xe32742c66303d9) (w 0x14640074e8781da 0x3a2e11882451d13 0x39c2746c0e91ce1 0x7342274e8f81e2)) (q (w 0x3a4e6ad839e9d23 0x258274ac1e312d9 0x4d274bc0c9019e 0x25844284e998932) (w 0x3a761fb843a9d37 0x356274fc45f1561 0x34c558837908b6 0x36a23aac7550eae))) (q (q (w 0x37644924d5987fa 0x18cc26586349d43 0x3a9623985469d47 0x3a82753c70b11b5) (w 0x26c02c4ea98986 0x247c440892a9d57 0x1d5c5564ead9226 0x3ac649d8eaf842a)) (q (w 0xde2759c5931289 0x1d5c2a08eb5818e 0x172e2e5877a9d6f 0x3ae604f80a5054d) (w 0x19ac6d18a791b49 0x14fc01785409b4b 0x36963648da48a7f 0x2432542cda31509)))) (q (q (q (w 0x1c2c5204a119422 0x14547594da38cd6 0x181275dc5e71d67 0x181275ec6370b62) (w 0x6d409b4ebf90fe 0x3a7e2c28e9e9d83 0xeb2761c1ef04ed 0x34d2762c24d07ea)) (q (w 0xfd421e4ec785ea 0x25d637c89749d93 0x2cfa765c18d026d 0x22044924ecd81a6) (w 0x2206464891b1276 0x250a767c7290101 0x11bc2624ed18efe 0x3b561d386a69da7))) (q (q (w 0x3a9a76bc48f1675 0x29041f584430642 0x1e0449f86c70cd6 0x90c753868e9db3) (w 0x2bd400788db08f6 0x3b6e47e836706d2 0x3c23d80f50a89 0x3b76478836706d2)) (q (w 0x116c0c68bc5093d 0x31c2a2843d026e 0x110c1bb8327063e 0x1e043ab86c30086) (w 0x11e42624edf8f06 0x2cfc06385451dc3 0x3b743bd867b0f56 0x16343c2877d1dbe))))) (q (q (q (q (w 0x3a8276ec515036a 0x3b7476d877b0f56 0x19ac76b851507d6 0x3b643c285230efa) (w 0x24343c0893f036a 0x24ea76bc9371da2 0xfac4c0c7571302 0x3b5e464890d1dae)) (q (w 0x3b6648f848d1675 0xc643858cc90941 0x10c57a844311a6 0x3b6424189110d86) (w 0x248c59d87250d8a 0x3b443ab83eb173e 0x16343c187811dae 0x3abc4924911836a))) (q (q (w 0x244676b89111276 0x3b5c4888c31117d 0xfac5cf4911921a 0x244448389210eae) (w 0x9cc4d849119dae 0x120c27484a09363 0x1c943628b3b0e8a 0x2dd40118e549993)) (q (w 0x3aec2494b7594ea 0x1b4425b84ad16ea 0x16745bac47309f6 0x3b644914e55923e) (w 0x1f5472a859716ea 0x123c59d892c96eb 0x1f3c1d386a49677 0x19ac362872513a6)))) (q (q (q (w 0x23f449f85150b22 0x2dd459d860d124a 0x16746564b758faa 0x1df4492893f125e) (w 0x3ada656c7830f02 0x8546b787ab1d42 0x24ec28a85910e4a 0x2dd4492893f125e)) (q (w 0x244476881290efa 0x2dd63c287830f02 0x298a72ac783125d 0x12345c287251daa) (w 0x165c47e893f0d96 0x1e143c08e550c1a 0x3abe76889110faa 0x332259dcb3b1d59))) (q (q (w 0x10c6b787ad1c5e 0x24fc48d87250d86 0x1e0c2918b3b0faa 0x3b4475788810f02) (w 0x22064888b750a46 0x163c48d85871959 0x232444089111da2 0xd2c27f8b609103)) (q (w 0x2cee337877a9223 0x27d63eb872513e9 0x1e0444088fd127e 0x2de25baced10f0a) (w 0x2a3c46d4cad93ea 0x3d4071800f0e1e 0x3b842628ea10a8a 0x1eac3d687710ede)))))))) (q (q (q (q (q (q (q (w 0x1ab2387ced116ea 0x10c3e785591ace 0x246c75b87d70e4a 0x106c54d82150d7e) (w 0x24bc2628ea11276 0x1e0c440877d11fa 0x1eac3b8876f0f0a 0x1c3c7688b750f5a)) (q (w 0x1b0c35f89168e1f 0x1e04387893e9103 0x1e0449f470f924a 0x161c36287549537) (w 0x2dd43b78781127e 0x23243878eb10e1e 0x1d56770868c8e1f 0x15041fa85590fa5))) (q (q (w 0x2cfc0638dd9087a 0x1a9c3b78937036a 0x1df41368d7b0d4a 0x1454366872507d6) (w 0x23f43878ed11caa 0x24343c0893f0f0a 0x150425285448ab3 0xebc3b98cac894b)) (q (w 0x9b46e88cc6967f 0x27d63b989f496eb 0x9b420d83bf075e 0x23f4387877d195b) (w 0x33263c285591da2 0x24b63c087831259 0x106c1df87d71be9 0x33243c0878511f6)))) (q (q (q (w 0x1566768870f0ab2 0x2492664c3eb1219 0x156666485591d9a 0x3b442ac8cad11f9) (w 0x24fc3c2877d0e1e 0x291c04045598f02 0x258e27d8d6d12c6 0x258a5cecb9d1add)) (q (w 0x1df4352876f0faa 0x1a9a4b1c7250d9e 0x32b624786cd0e4a 0x382c6b8496392c6) (w 0x16443528c0d0ce2 0x1c3c136877d0d9a 0x14544e987250ab2 0x15644b1860d0b22))) (q (q (w 0x258e768870f04da 0x274e3568a590d49 0x1e0c3ab8b9f123d 0x2e763668b9c94b3) (w 0x2962555c5871555 0x1df43878559173a 0x258c387826d0e4a 0x23f24b1ccc91da2)) (q (w 0x258e4b18a598f0a 0x2d825cecb9f1245 0x13ec53586510bbe 0x124409087d50dae) (w 0x164428a899b0abe 0x24b4306870f0efa 0x1e1447d8559156a 0x1e045ce89630f02))))) (q (q (q (q (w 0x258e3ab8cc912c6 0x106c1df8b930f99 0x18446ee4ab584da 0xefc55a83ad075e) (w 0x2ed25c9c26d0836 0x374c5ca8989068a 0x15643ed8cfa868b 0x26263878963159e)) (q (w 0x1f643be8b9316f1 0x183455a88fc9727 0x4a43be8b930fb2 0x15644c487850e1e) (w 0x1dcc1a24ab592c6 0x183420d83bf0f9a 0x1f6455a892d11f6 0x258c3c087851312))) (q (q (w 0xd163be870f0ab2 0x53c4f5802d053d 0x29e22acc04b1b5e 0x27ac0a4470f8d92) (w 0xeb41d98b751a5a 0x24b602583c304da 0x36e24b1c0530101 0x17bc3e74989835e)) (q (w 0x28361328a0c94f3 0x1aa255acb4d16c9 0x2943a34b9384e6 0x2e7639689d2972b) (w 0x131267dca6b12a5 0x2b44034d2d8bc2 0x35b602880809acf 0x35c60a681530232)))) (q (q (q (w 0x375a6b1c6cd1ac5 0x128a012c543004a 0x7140404db989d2 0x90c3474dd183ae) (w 0x137c2f64ddd88f6 0x1eb430987d289bf 0x382e1a5874e9beb 0x1282756c26d0769)) (q (w 0x11ec5324eaf978a 0xf0c13683ac94cb 0x2b446d583b29d63 0x3aee1f889909d6f) (w 0x3ade366892d1d6d 0x279a766c05116a5 0x279e1e08dd104ea 0x2b6a76ac3451161))) (q (q (w 0x26440ff8ed79d4e 0x1d2276cc75706ea 0x332476c4edb813e 0x3b6466489809db3) (w 0xbe017868c9303 0x395408d89f51c55 0x2604768877d0836 0x26224c0ca591daa)) (q (w 0x2abc50149f5815a 0x331a52cc0570d9e 0x1c3e3bb826d0e1e 0x46c2ca8d0b001d) (w 0x395610d88d69a17 0xd9c007804b19f5 0x241452c8cac9db3 0x9b41a288ab1da2)))))) (q (q (q (q (q (w 0x29663c189811182 0x9b452c841b167d 0x1df445588c10786 0x26047688783068a) (w 0x127c5278044868b 0x26064c088c8808b 0x2b441d984231db1 0x3b5408d83c31d62)) (q (w 0x9b41a28ed10efa 0x2a6c3c288fd1302 0x260650a800e868b 0x12c24d8c00d1361) (w 0x2e4a50ac0230062 0x8e46eb4a598ce6 0x294c6f64a9b8712 0x2cfe28e811f018a))) (q (q (w 0x3a5c9c1cb13d1 0x3b4606d8cad81ce 0x26225c9c13d1725 0x33ea4c4c0cd01aa) (w 0x1ddc1d98de3027e 0x9b43cd86cd0d52 0x8c02e4de38786 0x1ec0cb81491dab)) (q (w 0x3b7666488ea9db3 0x14aa76fc1af0c65 0x2e1c5604ee388c2 0x198c6004ac188be) (w 0x1a045608bf30cc2 0x232a600c21508be 0x1eea465c3eb07da 0x2b0449d4ee58f4a)))) (q (q (q (w 0x297c5cc8b1c9dcf 0x232460d8c3b1ab2 0x36c25cccedd11d6 0x187c2b24db18f36) (w 0x2e665cc89429dd3 0xf8c21d821313e9 0xff46ac8a5f163a 0x239a775c3510f4a)) (q (w 0x23942ca8eed981e 0x3bae77588be9ddf 0x1654778cc0f125d 0x23b2775c9431dd6) (w 0x2e6476e8eeb1dde 0x305c18f84409733 0x132466e4eeb8fda 0x18bc3d087a30912))) (q (q (w 0x17dc5118de516d6 0x3bbe2fb8d1c99bb 0x349c08680b306ed 0x33a62038ce89de7) (w 0x1b8c2038d170ec9 0x345e3d08ca51446 0x18cc75185d710d9 0x3bde1f588e89deb)) (q (w 0x3be621d808f0ac5 0x1e941fe8d5902fe 0x230c60d812906a2 0x3bee47483eb1272) (w 0x2dd25ccc90d1732 0xfd421d83190d9a 0x1e6c08d8eb10766 0x2aea77ec3c304da))))) (q (q (q (q (w 0xc641ba843b069a 0x1b3c50182a703fe 0xf0c136879b00ae 0x2aee00d8d669407) (w 0x1c4c1d7877713a5 0x1e6c51187b907ea 0x378a6b3c5f704da 0x280e5018efd091e)) (q (w 0x3ada6f1cb9907d6 0xf0c136879b0236 0x378c4768eed1d6f 0x3bdc5014de39732) (w 0x280e6f188e91732 0x3adc48287a51acd 0x241c4878b990786 0x17dc4974a039406))) (q (q (w 0x3a345014b998f7e 0x232464988da9407 0x3bb61b089789bc7 0x32ea77bc23f11a9) (w 0x3b40074efd8bee 0x9140074eff81ba 0xc544e94f018462 0xfc4190843a93a7)) (q (w 0x3c1619882ec9e07 0x304a783c7a50f79 0x11047518635064e 0x3c2e19284429e13) (w 0x200463588111a4d 0x3c360d781b71a22 0x3c2418f848510a9 0x3c34784c4411d46)))) (q (q (q (w 0x1efc3d087a30e32 0x3c3628385f71446 0x158c1fe808f0875 0xfac6ac8c5102fe) (w 0x158a0bfc7a506a2 0x4a40bf4f0f8112 0x6fc0b94f119186 0x3c56408810c9e27)) (q (w 0x356452f89890875 0xff41a88989963a 0x24944a18edd0f4a 0x3bc44a14f178b2a) (w 0x10cc3194f179e2e 0x3c5e78b88ea9e33 0x10ec21e83270ac5 0x243478b8efa9e37))) (q (q (w 0x3c5e07d8a509df7 0x3c1270ec30b1c39 0x3a3477d4f058e16 0x3c76025800e9df7) (w 0x2cfc1328f1f8292 0x1e741e183b31726 0x1e946174b938236 0x1de42b285ef1e43)) (q (w 0x1e742488b931e47 0x3c9629185a50236 0x39c6d5879d1301 0xf0c792898181b6) (w 0x36ae29185a50236 0x3c963ac87b30d35 0x1eec6e4871517d9 0xff469c843c9e4f))))))) (q (q (q (q (q (q (w 0x3bea69cc3eb0096 0xeb26d5ca031b56 0xfac4c44a139426 0x239c3d283fd06a2) (w 0x36ac2cd8f210bee 0x2cfe1b48b3e9313 0x5226d5c0e71725 0x35620e5c0510396)) (q (w 0x3cae0a48f298352 0x27e43bc8ed11725 0x3cb61e1879d0aca 0xf8c6ac89f50875) (w 0xfac1a883fd0f4a 0xfac1bb83750036 0x3cbe47389f586a2 0x280c2488efb1e5a))) (q (q (w 0x3cb679085f70bde 0x166c2d08c0f123d 0x3cba4c4c9891e5a 0x46c796cf210bee) (w 0x6fc04049899312 0x39c798c1cb0292 0x3cd60078f338096 0xeb41d8826906d2)) (q (w 0x1e744fc8f0707ea 0x3cc279bcefb0786 0x9a4799800f01b6 0x301c1fa89ed075a) (w 0x3cdc48285a500ae 0x262477d83c30a46 0xeb41268d6a93db 0x1adc2428c0707ea)))) (q (q (q (w 0x16542d089051202 0xf0c2b389ed1206 0x2624501890b1df6 0x1ef4762869c93db) (w 0x3b162a7875b0ebe 0x2402798ccbb1209 0x3cc448185a11aba 0x27b407d811b120a)) (q (w 0x2624501890b0ace 0x1de46d5800e93db 0x27e424885651bda 0x24143ce811b0b36) (w 0x26244f685ef0bee 0x262677d83c31406 0x27b61b080e91725 0x3bec5c9c3c31dd9))) (q (q (w 0x255c1c649899312 0x2cfc69c800e9b57 0x34e61e1879d13f2 0x2c72776c0db001d) (w 0x124469c8f31818e 0x79455d4d398b36 0x297c1f18b1d07c2 0x1e941fe835107d6)) (q (w 0x97255dc5230252 0xeb279bc7e3104a 0x34a61fa87b71a52 0x3caa79ccabb0b49) (w 0x3cc41e18f3900ae 0x2abc14f4d399a72 0x1d7c34e824d14d6 0x245435b84850aa6))))) (q (q (q (q (w 0x24a448388e90ace 0x13e535804e955f 0x10ec047831d0ac5 0x29ac14f4f2b887a) (w 0x35646e48ef89e73 0x4a43d283fd07d6 0x248465d85ff120e 0x4fc4948aaf0b42)) (q (w 0x34e407d811b022e 0x24d477d83c311d2 0x2e4c4c489071406 0x9a414f49899df6) (w 0x12c799832d046a 0xf0c00788cb155f 0x6a47648a129a73 0x12c799814900fe))) (q (q (w 0x2cfc0e5800f1a72 0xf0c3ce811b13f2 0x27b408d83c31302 0x36a24c0c59b0922) (w 0x6fc4f6ca1307ea 0xf0c0e581490352 0x285427f8b64837f 0xa9c15483a7074a)) (q (w 0x45c02b83c314d6 0xcb421543a58dae 0x9941e18227053e 0x10ec18c8a1a8857) (w 0xfd421588dd07e2 0xf0c1d2800f154e 0x15c0df81170226 0x29ac15343a5921e)))) (q (q (q (w 0xcec040442b8dae 0x89e113829f065a 0xcb636b8a6b142d 0x45c1d283ab0855) (w 0x15c48783c3037e 0x124c29185a51e62 0x243c5018efb1302 0x78c34e433b9312)) (q (w 0x154a1d2cb0f100e 0xe941d5c50f0156 0x297c58e84c9003e 0x6fc01a849f0942) (w 0x2cb435b84850252 0x38641ba41bf890a 0x237211ac1ff046a 0xdd400783f1044e))) (q (q (w 0x93479c81ff046a 0x154c3b1875f0d3a 0x3ec0898117027e 0x247424286b70786) (w 0x159c4a089270b42 0x4fc07581be827f 0xcec49385a1123a 0x260449889410ace)) (q (w 0x243c49c8a031df6 0x2e4c476413f9312 0x4fe77d8989027e 0x297c46482151275) (w 0x8d62f98c8c837f 0xcee3f088830e01 0x3cc447543a588ca 0x237604986348857)))))) (q (q (q (q (q (w 0x37da487c4d11b25 0x26c4f4491d8da2 0x1e7408d814f029a 0x24e60268cc68137) (w 0x12424a0c3f11cf9 0x2c8c04d814f1272 0x1a0249cc79d0236 0x27d447549819b0e)) (q (w 0x280e68b8ef49313 0x26264868e8d1311 0x26244748f11120d 0x1e9421449899d1a) (w 0x2856282854e8853 0x11f250dce811d89 0x283c6b98a3b0096 0x286a591c2370da6))) (q (q (w 0x53a50dc6b7090a 0x13a59fc11301b6 0x283400780e71b1a 0xf0c02b8b3f0daa) (w 0x24e44fc8cac809f 0x24e406d83c30236 0x19cc4e949398786 0x15443ad8d6693a7)) (q (w 0x45c67d4a0d8bee 0x2d96077800e967f 0x4fc49cc79d1271 0x331c4f44c8d9312) (w 0x53c0a681cb0096 0x3cb268bc0eb0786 0x15646624c8d991a 0xf0c7588db10766)))) (q (q (q (w 0x283269cc26d0f36 0x251c4978d3901f6 0x28347974d398786 0x35667948152941b) (w 0x252c4738d6780ae 0x345c07d8a0d0ae6 0x34e43cd83c301d6 0x262409f8c8d1d6e)) (q (w 0x3cc40a74a0d921a 0x245407d8057191b 0x345e1e18a1b14a2 0x235a646c3c31919) (w 0x23a448383f11646 0x244407881e9647 0x24cc591843d1de6 0xd424f84a108be))) (q (q (w 0x154c07d8d29191a 0x4a448a86b7090a 0x17fc28383c3071e 0x241c47489211a2e) (w 0x207e09f8989141a 0x241c02b83c31ab1 0x9941138e54922b 0x24540638ed106fa)) (q (w 0x15c64681170786 0x13c4994227920e 0x241c40f83eb044e 0x2834494893511d2) (w 0x2aec09f89891272 0x13e50688e9120e 0x251c4a580eb1acd 0xf0c09f8939009e))))) (q (q (q (q (w 0x283447489071312 0x36c466283b2809f 0x274c55342278f36 0x44c08b800f0102) (w 0xf0c0258051044e 0x3232113c26d0f36 0x89c48383c3167e 0x2834474804f1d6e)) (q (w 0x53a027c989027e 0x3a09fc0dd0226 0x3c41c48e170452 0x26245c9804e844f) (w 0x8ec7448dd6809f 0x12c07883890452 0x4fc113481f80ae 0x89e1b083c3103e))) (q (q (w 0x250a40fc1af18a5 0x31445f7404f809e 0xd4c1aa8d24922b 0x201a494c37506fa) (w 0x201a499c35306aa 0x150a49ac01b03c6 0x159249ccdd70062 0x2104214c7790852)) (q (w 0x2b741f688b4928f 0x14746f080c49297 0x9141188989801e 0x274e1fe84290716) (w 0x23e422f8d2113ed 0xc9c64b4a0d91e6 0x20446618abb9002 0x1c642fd810f101a)))) (q (q (q (w 0x20244a8835b1492 0x2834591c257130e 0x13c0948b3f8d76 0x28362018a0c9727) (w 0x10a25c9c04f1726 0x294c0ba85d51e32 0x2e4c3bc85650bde 0x274c46484950922)) (q (w 0x2332214c4950922 0x1aec59189d387da 0x252e1fe8add1296 0x2c8c4798bff11f1) (w 0x2ffc4794b938d76 0x231249ec403127a 0x24f45c988bf17fe 0x1db41c581ff1296))) (q (q (w 0x10a602781290852 0x22ea462cf010715 0x10a44a5c8ef1cd2 0xc844a34429809e) (w 0x1aec1fe843b1646 0x10ec1908840928f 0x1db41fe8b231083 0x4a446486bb128e)) (q (w 0x2cfa4a3c04f079a 0x2e4a506cf23141a 0x1db41c581ff127a 0x4a44a388c9141a) (w 0x10a44a5804f079a 0x159c24a85a50922 0xf340a081450286 0x24645914429809e)))))))))) (w 0x24f647888bd0806 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,990908476992716841),(3,222653386473476),(18,68916741670855888258367625),(23,8560320698771720806533),(34,5354813653491273922465216791248900),(39,9371954901326381654134),(48,3246919725035198513169),(57,8523395679382683590806),(60,222654191878160),(70,436900846807162889),(77,65289927187904619238072468),(91,382836206641291283),(96,1153027619828457632),(108,14499519157499955658756),(126,382823562593116179),(128,26295833830209098598187012),(145,609131789255712101706524459157),(152,110016271452576415123808300),(159,65288783485267348429103240),(180,584374498188266319915925356594),(191,4685905376024138686488),(220,2361390425161636970512),(222,3542063117819367899152),(223,125355600388149),(229,6789163011584847675537),(251,9224480046622017118371),(254,8449410519962276364451),(273,30224768984008544149979140),(274,1062975419295498403),(275,7969952807180618244249),(282,4685909893919766388768),(304,172883715516334503724400243934403955425296),(333,77380034168466581625315493),(351,131403183644834),(356,3837138964855463813125),(364,1153027619761332384),(375,807172572763133262769930436646),(393,1076460377775333538),(404,91882088771732427979923472),(406,7416419872882348507272),(408,11879686302),(413,490950639540076588),(418,974901),(431,549504032302604307),(460,34088551759894),(464,101167217803417),(466,32947139749155317528174636),(469,4353827965996116385811),(470,855785096552431766),(474,74356059173768196061970585),(505,46732801318937),(531,139650863194294),(532,1557187596415998009297762046489484856254457663030567813193),(533,12080816193),(550,125906229436460),(565,6571802804619064137118792552833028),(594,8117526774615044055188),(595,74357719596934553291792550),(606,222658218901580),(618,334869421927225035357501515223408325107720),(620,1153052361323290800),(623,1008927827197329605),(624,70126147164364328548991108),(649,14942268070955837972498),(655,9224480046622621212819),(656,619044376919506660841263349906),(659,35737148137504),(665,8560320693827207323812),(667,950371684984594581),(671,990910679573217413),(684,534847829968333896031388483717),(686,999917878962077846),(689,3541982045879048273936),(735,94562362466345),(741,9076816020391130185906),(768,468400752277348360),(792,8227684756621756071968),(820,32040297805993100722716676),(829,1148542164492017842),(851,1071984270166769830),(853,531458844581601302),(857,486445391383535689),(884,990908477529653400),(889,6494037635399687618700),(895,4021867644610805334060),(903,8523427187535832834217),(907,4686022498755132506159),(927,1837536273838546964),(937,54429986775078),(938,70730720768154582065520804),(991,69826371108926),(992,3247009800328629886996),(993,42706439411826922761251398835879952553),(999,1153061708313116862),(1000,62870636635070971071570060),(1007,74356870862036485904154771),(1008,213862125879372),(1009,216056316706820),(1010,3320567072149536391172),(1011,218255339962372),(1012,220454363217924),(1013,220459195646028),(1014,217706389553168),(1015,982955825293259964260374749202),(1016,224853215133712),(1018,3252489),(1019,2804112281280459153412),(1020,3219725),(1021,213858098855952),(1022,215507366297616),(1023,14757800630218742456338),(1024,220455168622608),(1025,15052948535398095282194),(1026,19608344260406572436241149817239355408),(1027,3099206139966084235268),(1028,463904850170945558),(1029,3252501),(1031,3252503),(1033,3350807),(1034,3219739),(1037,3542202751397847588882),(1038,292172589650920822259486687236),(1039,53330676514847),(1043,3252519),(1045,3350823),(1046,3186987),(1047,3219755),(1049,125909316288644),(1050,486445941138989091),(1054,17114718310),(1055,549466645148721175),(1056,38052843226079178346698159894710108201),(1057,423386199433338905),(1059,1115157053443850429061733371390255158077292548),(1060,3252549),(1062,3252551),(1063,3285319),(1065,486445941139071012),(1066,4095654622005155168302),(1067,217710416576588),(1068,35738289020969),(1069,14647120165776485146642),(1070,224307486343244),(1075,3187055),(1076,3219805),(1077,3219821),(1078,216061149134924),(1080,990909029164671124),(1086,549504032503906339),(1088,125357748199465),(1090,1416263397510015110796392331549878651709440004),(1094,4501537037571811065906),(1097,62870636635070970534658181),(1100,1067470223769706644),(1101,218256615301124),(1102,7416383839136856023180),(1122,1031423832416747666),(1125,98967589756989),(1134,3579091737046426058769),(1159,32946327961800136819097604),(1160,77379812740001846319915153),(1162,160950340949933194915419930640),(1164,126457260343401),(1166,8707894644217054699668),(1172,3099363785746399133720),(1174,609136625549164757447125155973),(1177,3099291723202612600836),(1178,3099228665111248019474),(1180,68916741670855888258506900),(1182,313093011958972543388126377884607754805272),(1184,292763115857453076),(1186,8449599696438547857609),(1188,117657945514073),(1189,7084369471804149653568),(1190,3468384250457521315862),(1191,3579064714899979952159),(1192,4058752127206357917737),(1193,8523224525002375504008),(1194,815244452360896658),(1195,99517145063570),(1196,15100919969),(1197,828761849185280169),(1198,1807988108998335512592),(1199,9445602257235738886297),(1200,224852409729028),(1201,905319193217540233),(1202,3911115109376611991556),(1203,4381456084685895986383111464607794),(1204,32989040254996),(1205,4026966052),(1206,1697253593662491852804),(1207,1026915284316102803),(1208,3984965149814423920681),(1209,486445391383207977),(1210,792728653180051565),(1211,9445746397716004733073),(1212,101167217918105),(1213,436884902144081945),(1214,8707917141872414662796),(1215,4026966036),(1216,31435797858561011438919716),(1217,8560118005452541993105),(1218,1044961022799421613),(1219,463904850171019305),(1220,42207978893595701943987197653829189764),(1221,1153027620231028896),(1222,126456052408487),(1223,454896551270432813),(1224,270245118056177705),(1225,1049448671051579432),(1226,4058752127205888016406),(1227,117110136520868),(1228,990910679572750483),(1229,9076798002144061595846),(1230,117661167190105),(1231,12148170884),(1232,35667370430758769427669033),(1233,75566055071195379099230367),(1234,9076798002144061595798),(1235,129757876101316),(1236,4685909894469522219040),(1237,9076870067985375895718),(1238,117110337872019),(1239,968391031162069145),(1240,609136322690525066581593317528),(1241,3911115109377417396240),(1242,572024230804963383),(1243,9445804950007913652393),(1244,833265447134036008),(1245,9445804952208547520681),(1246,7859114700806403817619),(1247,959355791340642436),(1248,833258850064269364),(1249,2449687),(1250,69218419556783805007446152),(1251,97318120980524),(1252,7121258459103539544200),(1253,106115020038291),(1254,101167217713299),(1255,7859128224799693914259),(1256,3320801259330159706135),(1257,819749694543994934),(1258,391859901389021204),(1259,47834460618772),(1260,69219378967641615043338372),(1261,574473094970082794893887996036),(1262,990912329042010260),(1263,125906430894243),(1264,101167217844387),(1265,106114751733918),(1266,8560158545546373832840),(1267,8523265057398015074454),(1268,74355727132375418508853392),(1269,12819243169),(1270,3732416504209231532651395471024160),(1271,1031417234474549380),(1272,869295345141883030),(1273,30240126828564),(1274,69825498456117),(1275,56631627382820),(1276,9076626847213192241302),(1277,70124191579785292424700040),(1278,8560320698775009566884),(1279,8560158544446727987336),(1280,8523368657784919367830),(1281,2409291026140213539063020765713803474749972863032867618839),(1282,8560118012050081652872),(1283,101167217877155),(1284,99517413482644),(1285,1062977070912282820),(1287,1031425481348817032),(1288,105564659490869),(1289,57430765657765662059315344),(1290,7785057475544413298758),(1291,8560118009301034098824),(1292,140200686117008),(1293,3732416491514034475475223639154761),(1294,12349513875),(1295,1022438076189417620),(1296,1022374296796299300),(1297,572024229395619902),(1298,9445881521098324631742),(1299,270245117116358661),(1300,3837377657284981891077),(1301,869299194036560032),(1302,9408708773487305965718),(1303,8449437547608159887508),(1304,8191327264458147430550),(1305,1062977070777532579),(1306,31433584114150981452881941),(1307,7932955736791659724950),(1308,3557064724),(1309,1044961020786090148),(1310,1044961020786090153),(1311,8560320691627378450601),(1312,8707908163813708046537),(1313,70124745022643749386526856),(1314,8523276310),(1315,9445881511201578803369),(1316,69825297104947),(1317,571991241563455530),(1318,3726625148993857298457),(1319,3837319124235667931153),(1320,4353854988144777797654),(1321,139653010940059),(1322,499958389490360388),(1323,35738288791561),(1324,9076843046385531412643),(1325,210466129132587454921537937429),(1326,59380540940324),(1327,4362510372),(1328,12953460894),(1329,9445881511203122495678),(1330,8449581680390569140357),(1331,8707921674611717644457),(1332,129208187396292),(1333,11879653534),(1334,824254399589310608),(1335,9076811514592278274246),(1336,1108014716520554694),(1337,8560320698775009304709),(1338,1040457422299799716),(1339,8449599696438547857613),(1340,1153061708312854623),(1341,9445602264932320223377),(1342,382838957232390169),(1343,3800358072196287201288),(1344,3837386668332997222436),(1345,3800484172986323378212),(1346,69823915520289693616095378),(1347,1040457422434017446),(1348,74356870835014338048475289),(1349,74356833937021490886369432),(1350,32988905971753),(1351,3557138473),(1352,680091924392255508),(1353,8560320698774203957381),(1354,328785314464317460),(1355,14631002263),(1356,15704875175),(1357,37887379407770423859198230295972487316),(1358,64874877411369),(1359,1062962223813861540),(1360,6161744002556537618502),(1361,31435318297265438485454873),(1362,53199119402182096639008866),(1363,9076653869361651851427),(1364,455615133428830169469295992983),(1365,116561655046169),(1366,382835108740366361),(1367,55617339989819574268903557),(1368,3247009808025748152345),(1369,9261328500421825994916),(1370,77078097622773474673238160),(1371,3246955742287815188500),(1372,3136275277845557878804),(1373,992859345976468878535279493125),(1374,7932955736791659724953),(1375,3726656682439263985684),(1376,257522057127387096415266742308),(1377,31435797948646748888268820),(1378,292766963879583761),(1379,752158315597078564),(1380,7969961829224420925593),(1381,486445941273698372),(1382,414379550068875332),(1383,17047142519),(1384,968375087236694163),(1385,436884901674197017),(1386,14905257468874591666192),(1387,56629211357225),(1388,9076626847213795401751),(1389,129757876101284),(1390,1031423832416952468),(1391,1031430429688086697),(1392,125909249663177),(1393,414379000178352148),(1394,74357461157846844609806505),(1395,531460493849018406),(1396,64875548565542),(1397,1049365104208166948),(1398,122610177499282),(1399,55529699713065),(1400,7268485587786221010952),(1401,959367887847833753),(1402,292766964148150304),(1403,66498779337643682792120370),(1404,4353927054535982620742),(1405,106114751766686),(1406,4353895527688249614374),(1407,391847256133091353),(1408,792729203540041861),(1409,35667149065323534627446819),(1410,3394597273063037247508),(1411,1058471818326024355),(1412,454893802491289620),(1413,16624427273292065200537604),(1414,553993337607725076),(1415,3800475185030400983044),(1416,9261121310098747441318),(1417,382835107532316680),(1418,14610114065644726239257),(1419,31435650374687562276151304),(1420,990910129817329812),(1421,531454996156563478),(1422,4362510356),(1423,572024226576678938),(1424,869294245227561108),(1425,21103604058729286973118767725164175384),(1426,572024230805094455),(1427,3246874668697624141832),(1428,70125113957525223174881433),(1429,213857293451268),(1430,4353868500592994476102),(1431,70125113957525223174881425),(1432,905324691513983121),(1433,9224389968582155886770),(1434,40878142403238240929929655794224275476),(1435,9445602264933326987424),(1436,9445602264933259878560),(1437,9224480048271284650147),(1438,9076798002144061571095),(1440,9445602261633785397393),(1441,617050326306177060),(1442,4353827965997123420182),(1443,129208187396260),(1444,129207985578148),(1445,65289927187904618030112904),(1446,140200551833744),(1447,32989040255012),(1448,270246217769132073),(1449,106115691372688),(1450,8560284664479895593158),(1451,9076793500193768792262),(1452,9445602261633181343881),(1453,1076430138118160446),(1454,1076465322825826422),(1455,131407546130650),(1456,9445777922363506688176),(1457,55617339931263982684496008),(1458,959355791340642450),(1459,9076798002144061104275),(1460,3837377677628765667349),(1461,50583374045252),(1462,8560262142083443769353),(1463,454896551404675113),(1464,9445881512850846253229),(1465,1153027620231053345),(1466,70126220762173494709846185),(1467,531458844581601318),(1468,14362787959),(1469,109961364119641),(1470,463904850171043881),(1471,292185285143130409415026720791),(1472,7969714099905477402633),(1473,7969822190145161560087),(1474,8523395679932774949014),(1475,257522056942901639629253148693),(1476,633883637500336694137533497496),(1477,382838957366747161),(1478,1071986469458567338),(1479,65289410679062857581273236),(1480,8191327264457341984921),(1482,9445804952208547651729),(1483,8302034753246343725209),(1484,963840146628419646),(1485,923333042776555660),(1486,631423777496863933121885970598),(1487,382838957232504857),(1488,3984965149813551734820),(1489,463895503181217827),(1490,3837386668332527419400),(1491,30528623955072464741277704),(1492,4353823444802960932889),(1493,1787962040972025876),(1494,25993159635432724009992196),(1495,50583374045204),(1496,8781695141208057897161),(1497,4353927054535982620710),(1498,9408708773487305949344),(1499,7121298991500185829529),(1500,1115157053444195247357667415343249374509662212),(1501,9408852908468805566609),(1502,1130524467246309524),(1503,117659959255191),(1504,8523276326),(1505,3726571092053426774024),(1506,3763523139640452431888),(1507,3837170490052855488520),(1508,3394597273063909392389),(1509,16624242828369326241873924),(1510,7099155351487682704178845464133662),(1511,5638727773255976118991888419274760),(1512,4685720715243397709828),(1513,609138438938069845619039060134),(1514,8117549276667510505612),(1515,32038231518424479794610180),(1516,33549388792942766262992900),(1517,99517815996548),(1518,4095654622002202001424),(1519,314472437053580263088481058832),(1520,1270067323734286354),(1521,414379549934125075),(1522,3837107435809445978117),(1523,69823915659915026832359586),(1524,3579064680812099280904),(1525,3579064689608527872017),(1526,38387305919409498479771664),(1528,31435797948646749223813140),(1529,30528623955072462795079700),(1530,4353895527687310065702),(1531,463926291654434857),(1532,3763460089245669244944),(1533,38387305919409498815537198),(1534,1837526928593756245),(1535,463926292661215268),(1536,257522057127369080366684348457),(1537,887266307975430180),(1538,8560320698774204096645),(1539,69825498636350),(1540,31435797948646747076198405),(1541,680091923922452488),(1542,1071984270166646947),(1543,69825498636353),(1544,1071983718397567139),(1545,3911115112128210075664),(1546,486445391383273513),(1547,1783495275789672464),(1548,40878466961410817424006821977403351122),(1549,571992890830872617),(1550,9076653868811559428119),(1551,9445602261634725028000),(1552,40878588658345829868817308748528033828),(1553,69826907463703),(1554,436899197540278292),(1555,12148031637),(1556,2109588495269298967992738181750792),(1557,831925026319285443900576366608),(1558,549472142706892826),(1559,572024230804963393),(1560,46733606690841),(1561,828761848849531013),(1562,9076843046387409870887),(1563,973051399502263973480839151634),(1564,302093036734689096261987229717),(1565,69826908004383),(1566,3505034512886631948292),(1567,572024230804463647),(1568,3726688208735562776580),(1569,25993897523213369436422148),(1570,25692736069540179337207812),(1571,1153061708850094302),(1572,292185285143085369019565654038),(1573,3505277726508231893012),(1574,292768063391211537),(1575,3136275277845490769940),(1576,35738154819625),(1578,35738154688537),(1579,797194311400996900),(1580,64874877280281),(1581,486447590608248900),(1582,4095654622005155168305),(1583,499956736397221924),(1584,162180246945796),(1585,4501537032622934736915),(1586,237713202778018648455519567888),(1587,477434343301267532),(1588,11543257149),(1589,396363501956341780),(1590,1346637318593495086),(1591,436899747295649815),(1592,481942341511651369),(1593,20273120522523690143943372127068110852),(1594,58828033122330),(1595,396363501016350739),(1596,127008962420909),(1597,3246811622151467204613),(1598,81919455436868),(1599,7084364968207005712532),(1600,217707530608656),(1601,69825498636343),(1602,4501537039771236974642),(1603,3579082731499056005151),(1604,106115154485396),(1605,4353900032386247475235),(1607,3837251552646923583513),(1608,4686022498752112500783),(1609,69823350808617),(1610,12148048019),(1611,468400752277372933),(1612,262472305979671139439463776276),(1613,99516675170450),(1614,1044961019779457187),(1615,71335257415373853759479971),(1616,32644834507276465109377092),(1617,1153027619828375712),(1618,572024230268117079),(1619,3246919713490326421521),(1620,572024229194113079),(1621,1022435876964696212),(1622,89070710726802),(1623,70126147119328882098208916),(1624,1765480877145907216),(1625,100067638698036),(1626,391847256132993049),(1627,436884902009765913),(1628,46733271146521),(1629,51682885672982),(1630,9445746397716005101728),(1631,3837125451857222836232),(1632,1062975421308764229),(1633,216057726263300),(1635,12282388612),(1636,12885401653),(1637,69823436044575708728975513),(1638,3911101602428839280644),(1639,9076622342513851834518),(1640,17249067072),(1641,8523265057399155925136),(1642,572022031244574771),(1643,564567156804165031984178462917),(1644,68916889258320926755881160),(1645,4381515518200931344485162485579785),(1646,2576118588751622084346302048043070),(1647,9076626847213795401767),(1648,571992890495377430),(1649,454892702778163205),(1650,3173164278886158188548),(1651,257522661147534504764931063812),(1652,572010483352567839),(1653,436884902009823263),(1654,7859258841836089974932),(1655,1031430429688012948),(1656,990910679572963476),(1657,7969961829224554422295),(1658,9076838541686392299686),(1659,125905692565650),(1660,38387490386846387553165344),(1661,8523224525001905651848),(1662,436884902143983641),(1663,4685909894469522219088),(1664,35667370430758769427931209),(1665,584377824689863854081204355237),(1666,26598175997108993214586900),(1667,7969952822025367265413),(1668,572022031244836955),(1669,532378599941069271115811201170),(1670,33249297426088779860983830),(1671,6789163018732611969033),(1672,4686026979260921790480),(1673,990910679707459780),(1674,972895731307806813),(1676,4381456084685895995382613198315558),(1677,4686004471159463534630),(1678,4353854988144777797702),(1679,1004356049123803168),(1680,99517748903973),(1681,1040435979809480854),(1683,10256632915856673923093),(1685,127008962355369),(1686,128657961754828),(1687,990909030103941189),(1688,38387305887873854989656080),(1689,3984965149811873849380),(1690,148568824678609120487421378564),(1691,32040113316027771239383056),(1693,436884902009741329),(1694,436884902009708561),(1695,262472608100382515613655294000),(1696,3914960668636651497293875316981847),(1697,35665710034617308832768041),(1698,1031449121452834983),(1699,571992890495377446),(1700,14499672296930857369604),(1701,1769961385082691605),(1702,118780208786918950998032392),(1703,671084725137514504),(1704,35667112104275346490728470),(1705,4353827965996116631574),(1706,16624611794784794387357705),(1707,3800421132487614578713),(1709,16624242828372074685399044),(1710,35667112131297494144983062),(1711,3579064684110969749512),(1712,270245118056128547),(1713,9445804952208480247977),(1714,35667112131297494145056841),(1716,9224371956933029675167),(1717,292185285143112391168226803750),(1718,783719254499467401),(1719,1148555359906701527),(1720,534855083523274103454310801556),(1721,112711553065124),(1722,106114550341776),(1723,70125077104573321095487640),(1724,7342335617775384059989),(1725,1108014716520554662),(1726,8560158544446459527332),(1727,129208120172745),(1728,12953436321),(1729,14647169687227289714692),(1730,3837377668281373466660),(1732,4353900032388126613551),(1733,119687235224578136406892576),(1735,65288746528717261757423752),(1736,7416383844085396471847),(1737,25390246441303525124358148),(1738,3837377677628094578708),(1739,4686004478308705255474),(1740,486444290798067732),(1741,454892702174224403),(1742,1058442681066487971),(1743,3578997135614587117588),(1744,38387453524891685003911241),(1745,8560329707623531749549),(1746,571997516532545009258778001554),(1747,1026919682362613907),(1749,828761848581095570),(1750,1026937276964839561),(1751,7969822190145161576581),(1752,1040432681274597526),(1753,1108014716453175462),(1754,9445881518899301408958),(1755,3578997148809330630676),(1756,7711207445555250233352),(1757,70125113957525223174865041),(1758,70125113957525223174865049),(1759,1148553157863170223),(1760,959366237305086084),(1761,66498890031626628634001540),(1762,1044962120431878255),(1763,70126146975193350909526149),(1764,572024229798092847),(1765,14646953510047129419780),(1766,12081004605),(1767,70124486732196270763475077),(1768,106114550341785),(1769,9408668240540568248489),(1770,101167217803411),(1771,68916741670855888258367620),(1772,15705284821),(1773,9224385468831423414426),(1774,8707894651364685750405),(1775,59546385810566066260443269),(1777,94569275318337),(1778,4685909892270431715390),(1779,32040260867454665727688722),(1780,31435650374687562141933576),(1781,3579082729848782200849),(1782,999917328065290387),(1783,1058471270181019780),(1784,9076870068535265927331),(1785,574473396020810952250481614981),(1786,9408947493956786774206),(1788,71335183677956398759051412),(1789,117108861214852),(1790,14295515285),(1791,3726638666391285735444),(1792,70125113998062017867710609),(1793,1040457421293019305),(1794,1112518865903722660),(1795,486445391383437348),(1796,3837377684774920298501),(1797,9445795942808658911377),(1798,3800421132487614603289),(1799,9371846778646071795783),(1800,8449581680390569533588),(1801,900812295256481924),(1802,4381530368342877960579801465110664),(1803,6789217068525546578053),(1805,1144036915731415198),(1806,126455314186407),(1807,14610258191279034998814),(1808,14610258191279974645790),(1809,15906586797),(1810,463901001746030614),(1811,4685936917165052977193),(1812,99517413499026),(1813,74356059205296692592320662),(1814,130307497607372),(1815,15906676954),(1816,25993897577256564964868112),(1817,1153061705292906656),(1818,201763470950416),(1819,3579064689608527888401),(1820,572024230804963375),(1821,1031423832416870548),(1822,454896551270391828),(1823,1153052362061488304),(1824,8449599694786998206597),(1825,1062962223813861546),(1826,101167217803410),(1827,31435797948646747076239365),(1828,3394597273064513642521),(1829,584376917626496703240326119556),(1830,38387195193896963911598121),(1831,31435650374687562276347921),(1832,130307497607341),(1833,14499523677043374071812),(1835,109957941469253),(1836,531454995149824019),(1837,14462540114705189806110),(1838,32039854976030249945767966),(1839,1031430429688012966),(1840,6778429485),(1841,64875347238950),(1842,4353679326865300561939),(1843,3837377660033761067016),(1844,69825901027369),(1845,3726571092053426774041),(1846,117110941868213),(1847,15089873537195483340830),(1848,100617461899412),(1849,97311141642272),(1850,1787962040971984900),(1851,55529699713069),(1852,21762361988639290457923588),(1853,3837386664484639416328),(1855,74355727132375418844422291),(1856,5571448186699267104838),(1857,819750801170038951),(1858,3726467505962992566307),(1859,828761848245592197),(1860,117112149655684),(1861,1031441426817654949),(1862,12282405017),(1863,117110270763161),(1864,869299194036617369),(1865,2393460521748304015173008079585284),(1866,13904085938255664949362692),(1867,1842001386934575125),(1868,26599061575950111810437140),(1869,179772432990212),(1870,35738154885168),(1871,3726625153942532038681),(1872,15705284692),(1873,436900846807654432),(1874,8449599696438547783828),(1875,15906676780),(1876,14832853076),(1877,756693258285949060),(1878,74357461171357093333377177),(1879,17282032968886920589289217169884839944),(1881,1031445275377049801),(1882,81917173448740),(1884,8560230603689764896913),(1885,292763116193030185),(1886,7099155351487940967603626408411166),(1887,15053110669932885622814),(1888,3579064702802667421704),(1889,819750800968704165),(1891,1277940373854844526293606509707268),(1893,3246910701343672049672),(1894,7121303500597371281545),(1895,140203772854416),(1896,10872889493),(1897,1053962173867958469),(1898,900812295524974729),(1899,127008962281516),(1900,4056954869442127651517530127909012),(1901,8781713156152967176329),(1902,12886376509),(1903,3579091739248066830367),(1904,1053968221517553861),(1905,3394597273064513806341),(1906,69826908110910),(1907,564532093564526115562130579492),(1908,5152341173534742342002605238239382),(1909,119688341907599528437202960),(1910,89070710726788),(1911,38387748641263419956830278),(1912,117656267792449),(1914,118780872923781789647544352),(1915,7896021705798877626412),(1918,572010484829167638),(1919,99516675203221),(1920,125906229436562),(1921,292768064196681769),(1922,1031419433430794380),(1923,69826907979838),(1924,1237835654360820280514395700397278241803804704),(1925,292766964148076561),(1926,11601817866735947878391402132773323092585940713495),(1927,3541982045879048273929),(1929,716157013416116364),(1930,14757638469841804517394),(1931,5571448186699267104853),(1933,237704134875028256913866604568),(1934,761197407736316041),(1935,455613017550364399190490120338),(1936,69826907979841),(1938,38387933203288546393972774),(1939,21103969179242167676440714274107015184),(1941,29016618026736847700607000),(1945,6789185538379278893189),(1946,55617007930408000696795282),(1947,16322195845417702990692356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480832,get4 s2480832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251e35c84031645 0x24f42cd88f51182 0x166c482493d8252 0x13c214893d1202) (w 0x24f63d28ca88853 0x23ca214c429127d 0x1d6c4c385511e1a 0x17dc5118de51492)) (q (w 0x3bbc34b87be941b 0x2c8e654875d0736 0xff42b381291419 0x100c5914b3f809e) (w 0x2cfc2fb88b9117e 0x252c02785670852 0x94c42a494b809e 0x17643df839b1647))) (q (q (w 0x33743ae87a10f46 0x248c47d84031952 0x12544a588c71216 0x10a42a485f70b4a) (w 0x274a214c567009e 0x1a02420c84115ba 0x231e3de87591a42 0x110462f83270ff9)) (q (w 0x176431487bb10da 0x1a0456087590cc2 0x23ee2fd85f308be 0x23ea485c62b0881) (w 0x117c36188c71a42 0x166c478884111f2 0x50c2b388f511e6 0x231e3cc89889083)))) (q (q (q (w 0x1304378847d134d 0x1dec06285d10f5e 0x19ac4638557001e 0x5040a1859b0f32) (w 0x231c1f688d4918f 0x2b741c582450462 0x16fc21d48c78286 0x16fe463814315ba)) (q (w 0x231e46c845f11a1 0x5ec2ea8ee71235 0x7fc44085670052 0x1d6465448f18716) (w 0x234446388fb0d02 0x1ab246cc88111b2 0x1e7c389877b0aae 0x155e3cc8ca90f7e))) (q (q (w 0x142c1ce80ab0a59 0x245a47dc7e31986 0xec00980171586 0x155c31487fd11f6) (w 0xa340d781b704a6 0x23641908441050e 0x9240f0867303de 0x155e0ff85671102)) (q (w 0x43c37389c30569 0x2a741f487bb049e 0xd5c3d28bc1148a 0x2a428e80c502aa) (w 0x8b449e85fb001e 0xe2c4788557058a 0x171c26f4557924a 0x1b40bd81730066))))) (q (q (q (q (w 0x4a42cd855689bf 0x21040a081450286 0x11c0098c088283 0x6dc12987ed0fea) (w 0x1104143828d035e 0x119c34040478d7e 0xe743b08cc30aaf 0x1ff4054880f021e)) (q (w 0x8b42fd800f0fda 0xc8446a893d047e 0x7fc0238327063e 0x24ac24a838b0d7e) (w 0x4a40a085a5123e 0x11e42081430ace 0x32a43df87a117b9 0xf342df80468283))) (q (q (w 0x3a023c429009e 0xd8c1b28c6909be 0x10ec1908ed68b7f 0x137c46945bf8b7e) (w 0x16fa3fac00f10b2 0xdfc0a381450286 0x32a448584a28b7f 0x23643d2828104fe)) (q (w 0x231c46888cd0736 0x137c4cf48419102 0x159c2cd88591082 0xd340a381450286) (w 0x1c4c25344df86fe 0xe6c3d2824d0f76 0x1ddc26f88f50b4a 0x16fc3fa876d069a)))) (q (q (q (w 0x51c0a28143009e 0x11c1bf836306ca 0xff4214804f079a 0x212c2ec886c808f) (w 0x12243d087a319ba 0x1a9a253ceef1446 0x93424187130d96 0x1d6c1cd854f0f7e)) (q (w 0x23cc2fb8ca90eba 0x137e24a8693094e 0x16fe389824d0d4d 0xe6c1ce81091ab5) (w 0x220611f838a8feb 0x10a4027856709bd 0x137e02385490b4a 0x21440db88131405))) (q (q (w 0x3bbc2448bf91096 0x1014479850714a2 0x125426f8403080e 0x11c2a485f70b4a) (w 0x1a4c2b3804f0252 0x97a023c8c90852 0x215c3dd82ff104e 0x1d6433086630ea6)) (q (w 0x2b0434084d30bae 0x1eea214c45f0d06 0x175c3ac87531646 0x31c456086810bb2) (w 0x237226fc45f0422 0x11c4864813811e 0x204455d87e2808f 0x63c38c810f101a)))))) (q (q (q (q (q (w 0x20244a8835906b6 0x100c12b89871c4e 0x231e0ff868086b3 0x2dfa466c24d1781) (w 0x1ae471388090ea6 0x7bc18948d184ae 0x1a0a189c6a90d46 0x11945b588d589a6)) (q (w 0x11e023893691b3 0x43a46ec9f511bd 0x1fb447d880f0002 0x23c66f58c6f0ffa) (w 0x350a47dca0d094d 0x13c46e88eb1992 0x242e361891a91bb 0x1104688862b0f79))) (q (q (w 0x127c24e828309d6 0x245e6f58c6f178a 0x210246ec8dd1219 0x267c122823f10b2) (w 0x3a41c3838d069a 0x216411f88d29083 0xe1c1c68363001e 0x159c42088d3943a)) (q (w 0x216477b484181d2 0xe1c1c68363001e 0x159c09488fb143a 0x21042cd849501d2) (w 0x13c46e80e911a6 0x233a420c3fd008e 0x91411f890909be 0xd341b18987001e)))) (q (q (q (w 0x1b0c1c68a1d070e 0x166c603890489bf 0x237407484df1202 0x240c02788ef008e) (w 0x23bc20685671082 0x10a226fc04f1082 0x10a635e845f13ee 0x235a26fc4df1191)) (q (w 0xd8c0078859047e 0x3a41c68a1d070e 0x21040bf88e89083 0x230c20180470252) (w 0x137c483804f11ee 0x5fe60788f4808f 0x24ba26fc02b08fd 0x6dc78448418b2a))) (q (q (w 0x5fa461c2530282 0x230c1cd417f8b2a 0x29243df87a10f46 0x234e4a78a231bca) (w 0x17dc201856711a2 0x13c464817f1082 0x11e49b890d008e 0x2bf20bfc1af1cdd)) (q (w 0xe944fb484184ae 0x13c47e43a594ba 0x17bc3898bd291af 0x9343ae8a490f76) (w 0x23763cc8399073a 0x3b8a47dc80d021d 0x1ff41ce8cc30ec6 0x3aba478cdeb11e2))))) (q (q (q (q (w 0x189c22083270506 0x94c12788f10c52 0x237607d88dc91e3 0x2f02491c48d170a) (w 0x15fc20186c311e2 0x24f448d85fb128e 0x248a478c5490252 0x23c449e893f0bde)) (q (w 0x4a42a489470806 0x1de459e839c91e3 0x11c478493d869a 0x155a46bc92511ae) (w 0x1db449e4557842e 0x6dc192844091e3 0x3bc446b88c8927b 0x252e049895c91af))) (q (q (w 0xbcc17b8cd50735 0x269e12b8bb29313 0x300246bc8d71219 0x4642ae49c38afa) (w 0x280e0768c3293a7 0x43a506c0cd17c5 0x245a087c5070a16 0x1b0c6708d4704a6)) (q (w 0x11cc201891b0b12 0x15042a185d508b6 0x245e094894701d6 0x24ec10a8edd169d) (w 0x152447e891706da 0x235c02388c90a2a 0x23444a34917809e 0x230c5cc49478806)))) (q (q (q (w 0x1e8c0858d470a9e 0x32a4355875b0f42 0x251c49785f70ae6 0x232409488fd0806) (w 0xcea461c04f122e 0x251c49f4917899a 0x31e46f14abb8252 0x123446e4abb9576)) (q (w 0x3c4c30f48dd9402 0x1b44cb88f114a6 0x14542a085e3047e 0x23746eb8de301e2) (w 0x4a44a38403127e 0x23ac55d80f10a2a 0x230c023804f11fa 0x1fc2023c8c911ae))) (q (q (w 0x1c6c42a889709da 0x18d417f869709db 0xe6c4a7854f0f7e 0x1d743ad87a10f46) (w 0x15cc2fb84031952 0x17dc2b988d28a9f 0x4a44a3892f0806 0x13c02388c911fa)) (q (w 0x33cc3de4047921a 0x1aec2428d6a912f 0xfac5a745718ae2 0x1ae446883589187) (w 0x33cc65443598806 0x3a468c7a5148a 0x38a41c548d3845a 0x11c49b48d791e2))))))) (q (q (q (q (q (q (w 0x226c1038374808f 0x237658280d51ca6 0x17643148d110f79 0xc943f687fd11ba) (w 0x33a421d843d063a 0x34ec3fe48dd87e2 0x287472249478fc6 0x294c50e895694a7)) (q (w 0x2aee11b8e0494a7 0x25e2582c0cd18ed 0x1a5c1cd49798792 0x129c77787bf1492) (w 0x36aa253c4030bee 0xf24591c0e9143a 0x270459188e0967b 0x2c8e06a8ce29383))) (q (q (w 0x6dc22080930c6d 0x121417f8140967f 0x253c77787bf036e 0x15fc2fb854f094e) (w 0xbdc4a541418806 0x3b7a2a7c4410c6e 0x8744fb494b8bf6 0x17dc0a08d1a96ff)) (q (w 0x1e943b241418806 0x15fc35e8ac0970b 0x2be63588af89727 0x237620188dd11b5) (w 0x24ea5ccc3c911d5 0x9f4201891b0852 0xe34475823b03fe 0x10a64758b9901d2)))) (q (q (q (w 0x23ac5e9c2330741 0x166c2144be39732 0x129c4974bef8ace 0x30061e48bd2894f) (w 0x129a607c2330719 0x27d45f785a5092a 0x129e48688fd0ace 0x8a411c8115001d)) (q (w 0x15c074838d029e 0x237421488eb1732 0x10a44fa8be28853 0x504497442991fa) (w 0x129c2bf88fd0852 0x2494023804f121a 0x2d3c05589348283 0x2d3a214cd4719c2))) (q (q (w 0x335c68944a78436 0xe2411d8a9a91bb 0xd3c2148376926b 0x23f466485230252) (w 0x10a64758141009e 0xe344d689e112a9 0x10a41e480f112ab 0x200a0a0c141008e)) (q (w 0x1af452a442992c2 0x5060a0890c9007 0xbcc04781810ac5 0xe2254dc43b087a) (w 0x2a6a5ccc36501ba 0x4a43558d4707d6 0x50447b89070806 0x2cf4474404f809e))))) (q (q (q (q (w 0x11e0a08047009e 0x23c17b8c3f0ac5 0x212c244404f887a 0x23c1798e948283) (w 0x23a621d843d16ee 0x356a47bc207128d 0x3bc4ec49078082 0x29d47458542928f)) (q (w 0x9141c64a9b88e6 0x2ac4744be381da 0x250a474c01b0d56 0x397469f4047808e) (w 0x133c46a4bef99d6 0x1e8c2f987bc91ab 0x4e468784409867 0x22b4618892098a7))) (q (q (w 0x1eea456c04713ea 0x10c5dc49218a9e 0x540698215007a 0x30c623285309773) (w 0x176e3f388730bb5 0x31de284850b02ad 0x323612680350545 0x216e44d885b0ec9)) (q (w 0x1d22654c0d31471 0xbf434d4cc58e26 0x22b6456890c99af 0xa2408880d11795) (w 0x16041af8139026e 0x352c3af8b029797 0x160435c85310a56 0x4446a581329607)))) (q (q (q (w 0x55c5ef835706ba 0x2fb479386e306be 0x203c3fe85f7046a 0x17ec40088190fda) (w 0x20663dd81b50b02 0x1c5a5efc3211785 0x217c43687fb0f42 0x2b0238bc4f110c2)) (q (w 0x32444ae4cdd8d82 0x121c5814c918f4a 0x1c5c25c84c909da 0x1b8c5e544b98ffa) (w 0x12e402186c317f6 0xbdc775884d101e 0x11043d287bb0a9e 0x18dc4a58b3f046a))) (q (q (w 0x16040da86330bee 0xd841dd895a8973 0x153e1dd89e089db 0x1c5e1b083bb070d) (w 0x10f24adcc991619 0x252c4904b0387da 0x12e42ec88189243 0xc9c18f87a50f7a)) (q (w 0x33f240cc8c919fa 0x22c440c88c90642 0x1b0c1464819808e 0xff440c4b0d8086) (w 0x1b8c62086689033 0x2f043b281eb161e 0xe341dd88fd06ae 0x31c06880cb0a4a)))))) (q (q (q (q (q (w 0x17ec648808b0272 0x1e943dd87bd0882 0x12e411985d90bae 0x6d42c0827d11b6) (w 0x6d458141eb9162 0x20641fe81eb1162 0x7ae02388ad11d6 0x12e628e811f0abd)) (q (w 0x3c12334c70b0e9d 0x34463d470b8486 0x2b743bb89849033 0x235e28e88d69607) (w 0xe1c50e802d11a5 0x148c0f548d3870a 0x11f20f5c7b1085e 0xeec4644bcb8056))) (q (q (w 0x278464d4bfb91fa 0x22c263dcdd5071a 0x32663d8842f008e 0x16040da8d0519f9) (w 0x7fc13e8c7f018e 0x326421787b1008e 0x324264dc1eb07fa 0x295c3d287bd0bf6)) (q (w 0x6d42c084410272 0x24863d289209923 0x1d9434a86e310a9 0x1eec17b83571782) (w 0x24842ec85250f4a 0x3244063838d17f6 0x10f42208235059e 0x326c0da858103fe)))) (q (q (q (w 0x23ac0f583fd1932 0x10bc3d88523115a 0x14961188a3283d7 0x1a565e08c350f75) (w 0x1ff20f5c1eb126d 0xbdc4ae46e38362 0x255c71488b4915b 0x24863cd8ae4916b)) (q (w 0x3432519c56b1aa1 0x15ac6b24ae58f6e 0x120c550456b8a0e 0x1e7408d8b91199e) (w 0x26c4fc8efe9543 0xd842cc879d0236 0x19cc70b800e8137 0x1d603a81ba986b))) (q (q (w 0x54a0ddc05102a5 0x202648c1cf01d2 0x326636b8a6b1b76 0x326e08e81590189) (w 0x29ac64c82690541 0x28cc4974ce98dae 0x3c6a519c0fb0236 0x306e60d843d030a)) (q (w 0xa2a679c18111d1 0x2a43f34d058086 0xf840f3825e9a1f 0x2c560d58b149a23) (w 0x4c268bc1850ac5 0x1b8a098c6810dc2 0x1e7454446e18356 0x2a2660e81368dc7))))) (q (q (q (q (w 0x256a60dcc1b0f79 0x256e3d087a30eb6 0x30762d180571921 0x10f44b48cf3169d) (w 0x330c1ce4c9199c2 0x33ce090808099c3 0x33468dc35506ed 0x34a61858e829a4b)) (q (w 0xe8226fc4e309bd 0x148c7544d39878e 0x29663cd8a589a77 0x3b7269fc7951be9) (w 0x1e7425c4d43885e 0x2dde1a28b768973 0x368a355c3450d55 0x164c6654d478d8a))) (q (q (w 0x35461e48e169997 0x2bf209fc3bd027d 0x16846834afd8f1a 0x15ae3c6856a9a0f) (w 0x38ca64dc3691935 0x12fc7254d598fae 0x2c6e1a28b1a9acf 0x3ab24d8c3671361)) (q (w 0x1e444204d6b8f36 0x1e263c48eee9083 0x3c9235ac6b5134d 0x8f46f947518ea2) (w 0x342e28a8d0a934f 0x26a6c3c1a11db1 0x4146af409b877a 0x15c63c685709abf)))) (q (q (q (w 0x270a3e1c79b0f85 0x1e2c49149c38d82 0x1fd63c887f49247 0x26c247bc3f111ed) (w 0x1e5c55a49b18f36 0x1e262b48788956b 0x24b235ac78f0d69 0x15d46af492d8f36)) (q (w 0x2e8635e8ba09abf 0x30d2560c57d1581 0xdcc4744c358792 0x23de10c88f691d3) (w 0x10f421d808f1a2d 0x61c524839c9a2f 0x34445e04a498316 0xe72688c3570f4a))) (q (q (w 0x36360c08c3f0eba 0xf241b288b50719 0x158a4bcc97901d2 0xbc2704da39b1a) (w 0x2fe2270c38b005f 0x2d1409b8043007a 0x335457f4da98ade 0xeec51b4cd58f16)) (q (w 0x36ae016800e946f 0xe141c389e1023e 0x24826ddc3bb146e 0x2c47184dd58776) (w 0x46c4584de1830e 0x16645504de3925e 0x277c6138e709543 0x2a842fe892e9be7)))))))) (q (q (q (q (q (q (q (w 0x7fc38a85ef074a 0x197c1c687bb0f7a 0x24ec07483fd1926 0x1dfc35c8df303d6) (w 0x28bc49d43a58f4a 0x52401a849f08be 0x15b424286b71466 0x73c60e892f1236)) (q (w 0xe94464809b01d2 0x1dfc1b081eb1162 0x28be66f8286874b 0x28ce07682450711) (w 0xd8464988d311b5 0x337e07c8dc09543 0x370602b804b1bad 0x3c52483c03b120d))) (q (q (w 0xc400747e98fd2 0x2b6c3448a591baf 0x151a52cc66b0d8a 0xeb26f9c47b01de) (w 0x251c6574df584de 0x11cc36a894793fa 0x33542df83989bef 0x118c24f45bf820e)) (q (w 0x37ee29f8dfa99ab 0x2bfa70bc53f1b85 0x137c2a34d539aa6 0x389e71488da9c33) (w 0x225e3d288971489 0x1502719c70d0e9d 0x1e2c34a4dfb9bf6 0x354e0838d528d2b)))) (q (q (q (w 0x1a22332c6650d31 0x9441444e458e12 0x1fec42f84f29c97 0x39561ab8afe9ca7) (w 0xf4272ec5ef11e1 0x15d44d44e6f8466 0x18d475184f08aeb 0x96c12c8b0a9353)) (q (w 0x260273ec39b073a 0x15c5024981842a 0x24a64948980940b 0x22a24c0c3bd1541) (w 0x1ec4217804703d6 0x117c3e04aa18efe 0x231c1c44e838b06 0x3a5622f8d84918f))) (q (q (w 0x1b343dd848f1b89 0x1e9404d8c1d04da 0x26041d288c9127e 0x1dfc55088eb077a) (w 0x1e9402787ba8137 0x10bc04d8cc90876 0x1dfc1fe8aa10c4a 0xb445ff404f9162)) (q (w 0x1b5c3a6409b8d66 0x3cac3d28c3e874b 0x8cc6b946b3887a 0xd663bf83589303) (w 0x215441080750881 0x17f42ff87eb18ba 0x11040208da280eb 0x8441908c5f051a))))) (q (q (q (q (w 0x2342410c6bf0efe 0x23463bf859911ae 0x19f425182810ea5 0x2dac46c84d30996) (w 0x1ef42c1835900ea 0x1afc22f87bb14aa 0x3a446844cb8efe 0x24ba468c8db11d6)) (q (w 0x17bc3d988d10996 0x1894410849515de 0x1dfc772877f1e0e 0x119436d80748997) (w 0x17842f48b6b098a 0x248c5cb892f0baa 0x73c49f86250bde 0x246c1ac8f070b46))) (q (q (w 0x23f4772877f0996 0x1d655088b10efe 0x236a1acc04f11f9 0x36341e48f2b17a6) (w 0x1dfc21e8c9111d6 0x350a265c6251192 0xfb43d9c8db1802 0x22c455084cb1192)) (q (w 0xd641fe804f00ea 0x1b5c502404f9276 0xb2c70340758792 0x13c49242cb858e) (w 0x35410c837c809f 0x2a8431286b286b3 0x22b2265c3fd0efe 0x23c3d287bb187e)))) (q (q (q (w 0xff4265843b087a 0x2322265c77f04fa 0x1e9460d46b39926 0x1dfc550862507fa) (w 0x1a2a265c4cb1192 0x138c5e548219a06 0x8ec1e48c7a89c7 0x372463248ad9192)) (q (w 0x1e943de893f1896 0x161c0f5862507fa 0x31c65388d18efe 0x4a463c824118fe) (w 0x31a413e8587085e 0x32746138b028483 0x1b4c46448d798d2 0x9066a1824111ae))) (q (q (w 0x248e01e83270519 0x33a2030c06118c9 0x12e42494a058776 0x1d2c365864f095e) (w 0x16a257c4fb0e92 0x99414f82a10dae 0xe2a327c00b0776 0x29a550c3630466)) (q (w 0x388c3a54aef80aa 0x17f422f8c729607 0x24bc28388d916d6 0x3ec52288fd023e) (w 0x131436d8b8d018a 0x17842f482e105be 0x148c37481730baa 0x232435f87a50efe)))))) (q (q (q (q (q (w 0x38c216fc0a903fe 0x127c09b854d1846 0x12ba5b5c45f0086 0xb86170806f0902) (w 0x5e42f086491605 0x2dac48d84fb05c2 0xcc41938bd111fa 0x74c0e1844100b2)) (q (w 0x2a41b282df0352 0x7fc714823f18be 0x10bc0948c2718fe 0x31a46a181eb0a46) (w 0x1ef42f787bb0e26 0x1afc72387a507fa 0x161c120893b1192 0x5c463f42df8efe))) (q (q (w 0x388c26282bb05d6 0x5c611685e10bd2 0xadc171816b18fd 0xc0e189590662) (w 0x232416f822d02e2 0x7ac291842f0252 0x5c63bf8c691a86 0x5cc0368c95001d)) (q (w 0xbfc03042df984e 0x312c32788fd1782 0x5d40bb80c700d2 0xb7c6ce84c50bc2) (w 0x1eec0f586250252 0x1e942c383fd0f7a 0x5c41198d73067a 0x186634877f1a86)))) (q (q (q (w 0xc5c155881b07d1 0x109c57f824d01fe 0xd5c5e08a4518b2 0x1dfc3d88bfb0776) (w 0x314a16fc27d0f4a 0xe340638c2704c6 0x1840d4895905be 0x10bc0b88233067a)) (q (w 0x31a46a181eb0c4a 0xff43dd87130f7a 0x1863bf85870f4a 0x10bc094816718fd) (w 0x31fa0b3c0611a86 0x23240b3800302c2 0x350c291842f0252 0x564040416780c2))) (q (q (w 0x2c04379800f00d2 0xcf4613838d05be 0x234439e87c282e3 0x20c4bb88fd17f6) (w 0x7ec1f4808106ae 0xbb417182ab056e 0x17bc55080c702ca 0x17841b1827d02aa)) (q (w 0x5c46ce84c502b6 0x1e943de87bb0e26 0x7ac3128d4307fa 0x59c6b9833d085e) (w 0x56e0308c690efe 0x5844ac82df0719 0x10bc0b3833d02b6 0x31a46a181eb0c4a))))) (q (q (q (q (w 0xff43dd87130f7a 0x56e030877f0f4a 0x2584232888b0e01 0xd7442986db0d02) (w 0x17a40b484c50ec2 0x5860ae80a9058a 0x1d8427b8c0309cd 0xaac15c83e9098a)) (q (w 0xc0b1895905d2 0xcc435f8e4702c2 0x5740ac88c91c46 0x56c0ff8e290466) (w 0xff43d2806102aa 0x148c0948c691276 0x9043bf858703d6 0x256c13040619a86))) (q (q (w 0xabc525415b8efe 0x3104340416186ba 0xd745f083e282c7 0x32c06887e7102a) (w 0xbdc0ad8b150dc2 0x18943d287bb0f7a 0x6ac21d808f03d6 0x1dfc2c383fd087a)) (q (w 0x1f54512406180c2 0xb6c00c806282b7 0xeec1c6401985ba 0x596079888080c7) (w 0x3b3a0b3ca6b15dd 0x1f543e687cb0c22 0x25642f4897682d3 0x195c394895882e3)))) (q (q (q (w 0xacc61641ab8f9e 0x1b620f5cd4b02ae 0x9d471f874b0e12 0x16a432d8959060e) (w 0x390a0fdc5e909ee 0x6aa120c70d0662 0x18340d5c4f70bd2 0x26041e842618faa)) (q (w 0x13e41a18e3284c7 0xb6e2ec8c30855f 0x24da16fc9570715 0x24bc1fa815b82b6) (w 0x1b4c04d893a85c3 0x110c154891b12ba 0x255c0418049140a 0x33cc49f800f14d6))) (q (q (w 0x2a9c6e98121023e 0x9f451b8dd50776 0x388a175c3610f2a 0x38740fc82e50cf6) (w 0x2a443ca83b71a46 0x5941c5800f018e 0x7b20b2ce2906c2 0x814098c6630262)) (q (w 0x4cc6a5835d106a 0xedc49d824d0d7e 0x38408f8e3115ba 0x236c44481650152) (w 0xc9c19080790ffa 0xfec1fc83f50632 0x23f41b0892f0f2a 0xbac22188c907ee))))))) (q (q (q (q (q (q (w 0x6d447e892f07ea 0xfe41fd83f705c2 0x13e405342e191d6 0x6a453580670092) (w 0x48408f800f19e6 0xeec5538dd305d6 0x1261b08795146e 0x19e3d582610989)) (q (w 0x2a641db42618f5a 0x309c08f8c9b1736 0x388c0b2806f193e 0x110c18c832111b6) (w 0x1dc41b0879507ea 0x23243d687ab098a 0x109e2f4893685d7 0xbac0d481b50dd2))) (q (q (w 0xfd429181290092 0x1eac26283fb07f2 0xb841fb88fd0f5a 0x2e8a024c8eb125e) (w 0xa1a170c20104a2 0x161c02442eb8422 0x12061fb88fc8093 0x9e40fc800d0a41)) (q (w 0x59c65d80fb076e 0x17a40358bbb0b52 0x17bc3908725098a 0x14043e687cb1b6a) (w 0x1f5403e807b03a6 0x1e5c2a4852302d2 0x21f41ee8e8482cf 0xe2c56e81ff1276)))) (q (q (q (w 0x4040f0835d184e 0x34f4190881911b6 0xec41db8bfb049a 0x15bc28383f501f6) (w 0x6d41b0838f0f06 0x121448d43dd85ea 0x1c9425a893f095f 0x1f343e987330e6e)) (q (w 0x4dc2f78483006a 0x110c1ee8cbb168a 0x59c49b85a7036a 0x15241fa85230252) (w 0xd843cb87830ade 0x1afc14344e78902 0x236c49d83210422 0x2a640fd824115c2))) (q (q (w 0xedc5fd83bb049a 0x3c5c1b0838f0762 0x6ac2f787c50c22 0x1e0c2a485230faa) (w 0x1eb4262876f0f2e 0x20540f541ab8f56 0x32c04589b30ffa 0x32ec09981370be2)) (q (w 0x24dc0da844307ba 0x15bc1fa81290356 0xfe43cf84810f2e 0x1eb426284c707f6) (w 0x12447584e70f56 0x7ae2ea80028093 0x17bc30e86330332 0x21b4243866483f7))))) (q (q (q (q (w 0x13c44318861109a 0x232435c84d50086 0x175c24083611b76 0x20c26386330c6a) (w 0x24fc04084c50f02 0x161c39287290e42 0x184c2f78a25126e 0x1f2c38987cd0c32)) (q (w 0x10c41fa892f0f2a 0x90647580490866 0x7fc3a4824d15d5 0x47c64a84e9076e) (w 0x388c19881650c6a 0x1f4c69f85ef0c32 0xd846dd88c90f2a 0x147433b877a87bb))) (q (q (w 0x1c8446b8165001a 0xf7439287330e72 0x1e543ea893718d2 0xfd424083611b76) (w 0x9042c384330862 0x59649788eb0092 0x1abc35f88d71275 0x21fc2788bcc8483)) (q (w 0xf43fd87f110be 0x24dc12084d50086 0x23f44698bfb04c2 0xfe41fd83f7098e) (w 0x1eb43d58c69098a 0x1e542c381650ee6 0x10c41fa8061125e 0x59647580490866)))) (q (q (q (w 0x4a4240836102cd 0x17240fd426187ea 0x24fc32f893a83f7 0x1f4c392873311ae) (w 0x19743bd81fb0f9a 0xf4c469876517f6 0x1e5c1b08c6907ae 0x148c0948481071e)) (q (w 0x24dc2a4843307ea 0x15bc3c1850704c2 0x7ee0b288eb0092 0x21f432f81011b51) (w 0xf448d8ae11276 0xfd412084d50086 0x23f41fd83f90862 0x141c1e987830eca))) (q (q (w 0x31a44698bfb1032 0x1314219856f07ee 0x1d9c3cf87ad0f56 0x5940fd876f0ee6) (w 0xe1a024c04911d6 0x30aa0b2c38b1cde 0x1220fdc60518d6 0x12602483eb1972)) (q (w 0x9860998beb1c61 0x12602480611285 0x32f21e9c9570709 0x1c8426283d78bd2) (w 0x25ec49b43dd8f92 0x135628d8dda87f7 0x55c63b85b70a59 0x1fc440a873f07c6)))))) (q (q (q (q (q (w 0x4ac17981b10dc2 0x316421e843b01fe 0x161c024839d0736 0x19a273c3570f0a) (w 0x19e3ca8a251b6a 0x6741eb84d50989 0xc54390842512b2 0x19c30687950f92)) (q (w 0x135627388fc87af 0x2f521eec7ab07b9 0x1ae25f85e900d6 0x2fec4648a1d07a5) (w 0x17841ee84c487a7 0x2d344ac800302e2 0x1e5c3ea80670842 0x148c09483fb0c1a))) (q (q (w 0x6ac0b340678092 0x2dc4262416786c2 0x1ac00185010bc2 0x59c2118b4d00d7) (w 0x6a418c832111b6 0x148c3ea843d0876 0x4a41c7836107a6 0x19c49785870092)) (q (w 0xfec1b0838f07a6 0x1d12033c04909aa 0x30da0b3c7090da2 0x63c30141ab9a96) (w 0xfee0ff897487bb 0x23aa02ac0550961 0x1b9c0f644b19972 0x12c226acb0f0d36)))) (q (q (q (w 0x65c212406780ce 0x10963c88d52832f 0x5a2156c2ad0605 0x195a0b4c797169a) (w 0x14040e981711a5a 0x35bc0b48c470e52 0x4020b8c7d50c1a 0xc0e300828b04aa)) (q (w 0x19e03080671285 0x12c60248c4d1039 0x2bfc49787d507ad 0x10bc47e83570092) (w 0x55c3d383e887af 0x1f9c40a886d03ce 0x1814068887910ee 0x204c2ec85d70272))) (q (q (w 0x11040308b3f14ae 0x25720f3c1b50092 0xbcc62c82c504fa 0x139e3c283570736) (w 0x139c46488190961 0xe7422080ff03ce 0x6d462c8aff0736 0x1e141ab83d7126e)) (q (w 0x31a42c3804911fa 0x31bc71841e780ce 0x309c0b88a8a87af 0x4a411983bb071a) (w 0x350c0f3879718d2 0xd0c035417180ce 0x1f540b4807b03a6 0x148c09481711192))))) (q (q (q (q (w 0x19c6a181e718d2 0x309c54889f880d7 0x8cc1dd838d018e 0x217c0fd41698f2e) (w 0x20043fd850b10f6 0x161c6128d9f04c2 0x1f9c63a8ef482e3 0x18d4278886310c2)) (q (w 0x3f46378c4b0bb2 0x31340308de102e2 0x124220831f1032 0x161c0da81331b3e) (w 0x211439f846a81fb 0x40463587fb0fe2 0x141c3c189d5020a 0x31346cf813301fa))) (q (q (w 0x161c220831f1032 0x77a07ec1b50092 0x310433e816307f6 0x175c294817d0dd2) (w 0xf5c71885d50bb2 0x4c441a41058a46 0x1ff444187e306ba 0x14a40b141318ff6)) (q (w 0x7b20b8c5d90bae 0x245c3f382b306ba 0x3104278867f10c6 0x18dc29585f50992) (w 0x2da409881710c66 0x161c14282830086 0x236438041318196 0x81441a87a71106)))) (q (q (q (w 0x357c080887d0ff6 0x4dc08285070f06 0x32c56e893b0262 0xc6418f80fd018e) (w 0x9042208c4d1032 0x24dc0da81691192 0x124217812900d6 0xe3c63482c50b0e)) (q (w 0x19c6a181e706c2 0x10bc094826280d7 0x17a40ef40fd91a6 0xedc05f817902e6) (w 0x1f403f830d1532 0x25f41748e290706 0x1c34739806f153e 0x1eac2628767085e))) (q (q (w 0x2fe3b988d30f5a 0x6a40da84270005 0x3f41c783d3017e 0x1eac6a18c69098a) (w 0x4a403587730f5a 0xe03380490a46 0x303a024c6171ad1 0xc4a140678776)) (q (w 0x87c6c1400380c2 0x1ae10d8e0680c3 0xa8205fc1e30445 0x3b8472240fd8456) (w 0x3ec2f785548203 0x4c636b8a3e820b 0x24ba0b4c3690fbd 0xfc04a4179820e))))))))) (q (q (q (q (q (q (q (q (w 0x79e4d688b483bf 0x24920fdc7090e9d 0x6c478542418006 0x98e71a871c84c3) (w 0x2552141c4cf0cf9 0x60c76542b397f6 0xd0e10a828c85d3 0xf4e1b083b9075d)) (q (w 0x1e0c24286b70d39 0xfee0ae800e87af 0x29d2235c1950249 0x31a448644b19e02) (w 0x139e018838a899f 0x2e7227cc3f710b1 0x38540a7452184d6 0x3540b88ac08a53))) (q (q (w 0x15f435e8ac3019a 0x3a041db456f88be 0x15f63cb87cb0ee6 0x1c422d3c6d30cd1) (w 0x15522dbc4bf0986 0xbec3dd45e995ca 0x1ef22f8c40f07c2 0x62e20883e30316)) (q (w 0x3412208c4ff0e99 0x3445e446178d76 0x2fcc06581708c3b 0x19263608e4719ba) (w 0x193e1ab8c591d25 0x122401e8d4d1095 0x95c129819117f2 0x210c1cf8aff049e)))) (q (q (q (w 0x199608385070aa6 0x19a601f81b3026d 0x2c9233dc5ef1ab9 0x103444b46c18f4a) (w 0x1cde414825e8e4b 0xdce00d83731a69 0x27ba39cc3f11c79 0x1cf66fb86d514e6)) (q (w 0x1eec05581e317b1 0x10345228bc11496 0x2f5a39fc5f10036 0x1eec37381e5015a) (w 0x17c400d8a4b07c6 0x147408a8560815b 0x1b345ba89208f3f 0xd141a88b848f87))) (q (q (w 0x1f7e2e68aec8f8b 0x156c5378613008d 0xa92023c3450a36 0x1f4a28dc0570d9e) (w 0x346a40cc5ef0e52 0x1b44520481b8192 0x18dc049828c9087 0x2b0a43dc1b3007a)) (q (w 0xbf478740d181a2 0x10ec143828d0306 0x93c63682b49103 0xda40e58ab49113) (w 0x2d8a445c3c30226 0x10644f140dd81ba 0x2f12468c45908a6 0x1ddc01748d385e6))))) (q (q (q (q (w 0x2912017c38d070a 0x1e944da48d7820e 0x25661b289ce91b3 0x3b1a4adc0ed0715) (w 0x110c0c6808b002a 0x6d40998139087a 0x561bb835306fa 0x251a48acd3d1229)) (q (w 0x216a4a3c4730b42 0xd441f3485b868a 0x14542ca854092eb 0x3f613280fc92ef) (w 0x2ad24c0c04b1b8d 0x1e5c53d8dd11b7e 0xefc1a387d7176a 0x26d62cd8b4a935b))) (q (q (w 0xaa24e7c06110ad 0xdf24f7c0570796 0x1f0606a87c1003e 0x4f66e8813d13e1) (w 0x1cfa056c7a50159 0xd1c22a473f8f4a 0x287605d87de940b 0x2362265c0030995)) (q (w 0x33c67148d98f0a 0x28de1ab839e944b 0x2c3453f88d30511 0x10c5d248d38086) (w 0x290662f87ba947f 0x29be143808b0511 0xf3a545c1810879 0x2a4622a84530672)))) (q (q (q (w 0x2a661a386d30e9d 0x24fa54fc7030e89 0x254c49f46c58d8a 0x1246349849092a7) (w 0x124a397c6930e5d 0x19ac49f44938d26 0x19c6338893e8cd7 0x24fa33bc6930ced)) (q (w 0x1a8c49f46a18d42 0x1aa6354893e8d47 0x24fa352c6a5127d 0x1ab449f46a78d4e) (w 0x9ee349827a8d5b 0x263213cc69304f1 0x1b2c49f498d8d26 0x1b1e363893e8d97))) (q (q (w 0x1b623cdc79b127d 0x1b3c49f46d98d26 0x1b26364893e8d9f 0x24fa366c6cd127d) (w 0x1e4c49f47998f32 0x9b6136893e8f27 0x24fa339c673127d 0x1cac49f471f8e3e)) (q (w 0x1cb6396893e8e57 0x24fa393c727127d 0x9cc49f448d891a 0x99e133893e84e7) (w 0x24fa135c26b127d 0x9c449f427584ea 0x2806500893e84e3 0x24fa543ca87127d)))))) (q (q (q (q (q (w 0x1a4c48c4a7594ea 0x2a86610893e9233 0x24fa570cc0d127d 0x334c49f4ae59822) (w 0x2bb660c893e95d7 0x24fa56dcadb127d 0x35fc49f4aef9af6 0x2c0e5f3893e9603)) (q (w 0x24fa505ca0b127d 0x2ec449f4a6394c6 0x2c96695893e961f 0x24fa5a5cc79127d) (w 0x33d449f4b639b66 0x1ce039893e96d7 0x24fa5b8cda5127d 0x2a1449f4b859a8e))) (q (q (w 0x1a4e3498e1c950b 0x24fa496c92d127d 0x33ec49f49e793ce 0x2e5e6b1893e971b) (w 0x24fa5bacb75127d 0x26ac49f470f8e1e 0x26c64d8893e9357 0x24fa5cdcd6b127d)) (q (w 0x332c49f4b9d9b62 0xc4e189893e974b 0x24fa54dca9b127d 0x248449f4bb19c06) (w 0x2ed66ea893e9243 0x24fa5ddcc35127d 0x296449f4bc59be2 0x16fe2df893e94b3)))) (q (q (q (w 0x24fa538ca71127d 0x12c449f46958d2a 0x1f0e3e1893e8963 0x24fa28dc51b127d) (w 0xf1422c45218a42 0x15f653c857c927f 0x1b343cd826d0d51 0x1b5c27f805494f3)) (q (w 0x46c2cc8ee880ab 0x156a564c79d1592 0x30fc3194bc98b26 0xc7421d4bcb8bf6) (w 0xddc62a837307f2 0xd441f78375040e 0x322a130c3ef04c2 0xf046d74373890e))) (q (q (w 0x2e825e6ccc70236 0xc1c13b4bd38422 0x14543cc877a97ab 0xa24167828a97af) (w 0xbd40458e7897c3 0x2df40c68a831cce 0x95c1a78345073e 0x654050808097cf)) (q (w 0x2c5a050c453060e 0x3c44bb4195807e 0x2c1406a8c40962f 0x23a654588e897e7) (w 0xfc4221820d1101 0x2a2e08b83ac9103 0x11261e5844913c6 0x26b2060c3c10181))))) (q (q (q (q (w 0x2d4c22b49ad8836 0x300676687c297f3 0x30422884171ba1 0xecc01a8c0a9807) (w 0x9b43cd8b7512a6 0x97c07f8c60806b 0x5421d9cbc1148a 0x168439e4b759ba2)) (q (w 0x1da40fc83ae8e7b 0x1da6201843c83f3 0x1a9a605c5931401 0x20f43e44c0d8d9a) (w 0x21665178858981f 0x28be1de83611465 0x1e7a519c7750d1d 0x8fc4ad4c11891a))) (q (q (w 0x300c0e28a6092b7 0x12c40728a9a9807 0x32bc29985449833 0xf2c594453388e6) (w 0x306e180871c9653 0xd1c5988b530f85 0x3b0a598c26d077e 0x168454d4307860e)) (q (w 0x11440eb8a189537 0x30761a38a199ab2 0x146a0ddc1d70375 0x1c4c35641d784ce) (w 0x1f3c248883c8a37 0xf141c44c218ab6 0x35f2611c3630452 0x8a611482670d9a)))) (q (q (q (w 0x1fb2615c6d113f9 0x1fbe3f7828b007a 0x39fa616c66b1085 0x1b5c6de4c3186d2) (w 0x20fe41f8d26986b 0x2d3c1bb88e90739 0x254a474c34f068a 0x2aa44f849539802)) (q (w 0x2862554cdd104d2 0x12645fb4a198fae 0x16844ec4a7f94fe 0x2c541954c0188e6) (w 0x1bfa61bc08f1072 0x1edc31946ff939e 0x77e27781de939f 0x359234ac40d0d29))) (q (q (w 0x163c5514c3f8aee 0x2ca61a38b289547 0x2dca551c6c31545 0x12343544b7387ea) (w 0x167449b46a98f32 0x7560ea89368b3b 0x24da3ecc7d9126d 0x190c49b459f8b3e)) (q (w 0x1f6e3ed89368c87 0x24da0e9c1d3126d 0x179c49b41cf839e 0x1f563ea89368bcf) (w 0x24da2f2c5e5126d 0x18ec49b44f789ee 0x183630689368c77 0x24da304c609126d))))))) (q (q (q (q (q (q (w 0x184449b460b8c16 0x183e30789368c23 0x24da31cc639126d 0x13f449b44fb89f6) (w 0x192e325893689fb 0x24da280c501126d 0x190449b464d8c9a 0x191e32389368c83)) (q (w 0x24da31ec63d126d 0x168c49b46458c8a 0x165e2cb89368b47 0x24da2ccc599126d) (w 0x18fc49b45918b22 0x76e0ed89368c7f 0x24da2efc5df126d 0x181c49b45e18bc2))) (q (q (w 0x7260e489368c0f 0x24da0e3c1c7126d 0x77449b41c38386 0x7660ec893683bb) (w 0x24da32dc65b126d 0x195449b46518ca2 0x195e32b89368cab 0x24da329c653126d)) (q (w 0x189430d46598cb2 0x188631286208c37 0x140a30fc6250c3d 0x18942d545038c4a) (w 0x17b631285ec8b57 0x16922d6c6250b59 0x18943ee45a58c4a 0x1f763698a3c8c4b)))) (q (q (q (w 0x23420b3c4f502cd 0x1e2c36048d1877e 0x24de2cd8c108d83 0x2ca20ddc3cb0375) (w 0x9f44bc4a3d8dae 0x19a62c5866892f3 0x652594c78d1ac9 0xf0460141958b16)) (q (w 0x254e1e589529807 0x2922554c3cb1551 0x12fc0804a498f16 0x1aee35d8a3e8203) (w 0x363251fc78d187d 0x1e940c54c118306 0x17c63d285f08317 0x344250dc7871435))) (q (q (w 0x1e2c44b4c4b881a 0x1e3e3c78e7c912f 0x135201ac6cd0069 0x76c32d44d5800a) (w 0x1c9c3a64c538b46 0x77462ec08114c2 0x666328865b0332 0x12d425984d70989)) (q (w 0x318627d874e8967 0x31963ca860d188d 0x28e32a80a30ca1 0x3062634c48d1791) (w 0x17943284c198b3a 0x145446e4c6d89ee 0x2c0476984ac91bb 0x13ec2ce8607091a))))) (q (q (q (q (w 0x3b4c38f8bc498e7 0x1dac28c8517001e 0x13f425a4c7588ea 0x166c307808112c6) (w 0x2e6611d8b9898ef 0x31e624685970959 0x31ee27e81dd0cb1 0x173e2e785d10ef5)) (q (w 0x194a2e4c5c90b95 0xe5434e45cb8c16 0x300c06043958ec2 0x300e0ee8b528183) (w 0x2ec41368ad1091d 0x2400682469917 0x325627b865a9923 0x2eb264ec1ef04f1))) (q (q (w 0x2f045228c83049e 0x18343ea8c46975b 0x1df63be8acf16f2 0x2822529ca5311bd) (w 0x212442b4acf81e2 0x1e6428a8c68988f 0x303e3c98c0e98d3 0x327e0ee834b08a9)) (q (w 0x1dea54fc71f153d 0x31ca657c3610f36 0x1e642468bc90d96 0x177c4a24bc98a2a) (w 0x2d1c3aa49458a2e 0x7740e48c5c8eab 0x2d546d64c5d8fb6 0x317463c865b096a)))) (q (q (q (w 0x13ec3658597091a 0x2d5c0e385ca98e7 0x11c413884c512c6 0x31e45438b03096a) (w 0x13ec5808799091a 0x5322e5c6cb0b46 0x2af263cc0f1078e 0x5445e6805316a6)) (q (w 0x2af608d83c103b6 0x12342ae827518ed 0x172c2d1811b150e 0x1576448871a84eb) (w 0x31822e5ca6b0e99 0x19345fc471b8dae 0x75422a4a878a02 0x2fe603e8502979b))) (q (q (w 0x83c18d83231615 0x10c35d8617178e 0x7fc35d4c6184ae 0x32f6280865898ef) (w 0x21ba664c4fb0969 0x202437c5dd0fc2 0x1d2a665c1c903ba 0x12345ab4cd38662)) (q (w 0x19746574cdd8f32 0x156a657c67f14ba 0x13a468f4ce38c1a 0x33ee24786a299eb) (w 0x114422981c913c5 0x2d4c0ee88d09a07 0x87423186809a0b 0x15dc2fb8a1a9a23)))))) (q (q (q (q (q (w 0x347e041878e9a37 0x291a66dccdb0519 0x2d4c2284a478dae 0x2b1e5638b629a47) (w 0x1d12607c609181d 0x3a26bc68909ae 0x27364ef89cd17c6 0x1adc6804be3878e)) (q (w 0x2c5400d87e69a03 0x2c7440d82f103ca 0xf8421d843d14be 0x2e620f2c3eb06a2) (w 0x741be4b998792 0x326c0404d27803e 0x326e08980db0396 0x28bc152833504f5))) (q (q (w 0xf24005804b1302 0x8244b242a58476 0x1b341368aee945f 0x1bf437d8a2e9a57) (w 0x1b5c27d84b6945f 0xbfc52a8262896f 0x2bf434c8a4f031e 0x197c22f856b168a)) (q (w 0x1f6c6514d2d890a 0x2a1e3ed8a869947 0x2df269fc6d513f9 0x2e041cf4d4787ea) (w 0x2f925c0c34f1cce 0x16545324be5842e 0x3fc12787e29a97 0x35366618ce10736)))) (q (q (q (w 0x1fb4585884d06e5 0x27ca1b9c1070206 0x11f26a9c213019e 0x1f6c4dd4d5989ee) (w 0x34163ed8d049377 0xd1c68287db08a1 0x100c4744d05877e 0x1f6c0ed84569abb)) (q (w 0xa2c5f0832a9abf 0x358e048862e97c3 0x21604280870c69 0x21e45888ad1195) (w 0x22b602b85a102a5 0xe4e3b183930aa1 0x1f8a3b1c5dd0c65 0xa14195820f178e))) (q (q (w 0x35a6335868a9acb 0x18cc31780910371 0x358e6b186328123 0x26e445283c5113d) (w 0xcce1998dd0914b 0x12926b5c3c71d21 0x28aa252c483142a 0x4242a84a158796)) (q (w 0x13ec3a24a2b8a1e 0x35ce3ed86589adf 0x195a5c7c5a3171d 0x1f6c5024d7b98ba) (w 0x35f62068afe940b 0x16746bfc4fb0cb5 0x19cc13386a89b07 0xc9418e87ec9b1b))))) (q (q (q (q (w 0x76427e86589b3b 0x2d3418a819689fb 0x38820cbc7c90f9a 0x207c10387e71b3a) (w 0x2026cec3f114be 0x12720e3c1d9038e 0x14ca6d1c4d1099a 0x1e5467145338daa)) (q (w 0x254a671c5910a2a 0x2aa422749539736 0x2e6e0288b530786 0x1db45cd82950769) (w 0xed65b28924852b 0xa7c55483a3089d 0xa561e18295068e 0x2d961e183471869))) (q (q (w 0x2b2426186770b91 0x169400780bd1bda 0x1f4401389bf0922 0xea436987430292) (w 0xa7c1548265074e 0x28645a9841900a2 0xa541e18347142a 0x1f6c5b28953027a)) (q (w 0x1445a9844e804f 0x1124554829f017b 0x29b40a6413d8786 0xa566e883c30376) (w 0x9a414a82651da1 0x3bb2013c027027a 0x1e04624413d9b5e 0x23441998aa88553)))) (q (q (q (w 0x168c0a84027804e 0x2d4c1d6433380ae 0x9c1e1829100a2 0x27c46e881488523) (w 0x27c45ba43a98786 0x19de603859e8893 0x1d0e08980df0751 0x26fe0ed859f02a5)) (q (w 0x27c64a983c31a35 0x357c3ed8cbd16a5 0x3ac4df4a1983b6 0x246c49783c313e2) (w 0x26fe4a98491135e 0x26fe4df89ad1285 0x27c64938d1b1a09 0x44c5688a2d123e))) (q (q (w 0x28b64a983c306d2 0x1b8c48f89ad13e1 0x254c1e1800f03e6 0x1f420f9c0270526) (w 0x357c0a98b53150e 0x249c48f8d1b03b6 0xa41d489ad0236 0x26fc51681f3005a)) (q (w 0xa644a983c31236 0x11220f9c0270526 0x1b5c0f942938786 0xa663a1800e83e7) (w 0x278c224c4191515 0x9c1e181ef142e 0xa9c1d3844e8e87 0xb41d4811713c6)))))))) (q (q (q (q (q (q (q (w 0x374401383c30532 0x169214cc74313ca 0x29ec325805580aa 0x124c1538893074e) (w 0x45c08d89e30102 0xb401483a9052a 0x9c4a983c30062 0x7cc14c89e51ba2)) (q (w 0x44c06d83a88533 0x7cc3a18299001e 0xea40168eec83e7 0x357a14cc265004e) (w 0x36ac14a405580aa 0x9a414c82650226 0x2042498055004e 0x45c08d83a71bae))) (q (q (w 0x99414782990226 0x9c4a983c304d2 0x341202ac1f30a46 0x7cc2918a3d0b4a) (w 0x140432d429580aa 0x1f6c31185c116a6 0x76c4d68a191abe 0x1541e1844913c6)) (q (w 0x112c18b4299852a 0x2fc448943179ba2 0x3bf470743a79256 0x54c06383a7168a) (w 0x26b40608733062e 0x1abc4a9878103fe 0xf0c22489e3054e 0xa5414980fb00aa)))) (q (q (q (w 0x7c40f982990afe 0xa9c36b80270456 0x1541e1844913c6 0xf0c0e6815283e3) (w 0x44c0f88dab052a 0x7c601382950526 0x2b441d489f91b55 0x1540f8811b0f3a)) (q (w 0x2f202ac0270786 0xa5c1e182910276 0xb02013c02700aa 0x3f4182833d168e) (w 0xd9c132822b03fa 0x12c6e740558786 0x2bf43338222817b 0x9a464d413b87ae))) (q (q (w 0xda41e186e30a3a 0x88c696880683e3 0xeac00d813b03c6 0x12143c08b1d14be) (w 0x7ce094827d0aee 0x432132c2ff1e6d 0x20342b58b45031e 0x6c10387e3100e)) (q (w 0x7cc58e8a5f0756 0x4a41c784850aee 0x6a44f6410d8f02 0x3ccc0e5814900fe) (w 0x27e40078ed10096 0x434498811b0f3a 0x17c468b410d8786 0x1e943bf89f50f7a))))) (q (q (q (q (w 0x3a0e5c35107fa 0x2abc00741f39862 0x25e4465829183e2 0x1e7408d89f907da) (w 0xa4446742938786 0x46c4fc802707de 0x238414983c30f3a 0xa4659e8293004e)) (q (w 0xa4e1e1851d1935 0x9a41498d51001d 0x46c4fc8361199e 0x3cca14ac3c30f3a) (w 0x5c214bc11b0786 0x117c5c9837b160a 0x7fc11e86af1212 0xd34184829f054e))) (q (q (w 0x1fc13489e91426 0x2404481829700fa 0x159c2cc859b0b2a 0x440258149029e) (w 0xa443ce811b0786 0xa56013829511c2 0x3c56882690525 0x1e7408d89f9052a)) (q (w 0x24bc06d82938786 0x46c4fc8293195a 0xa4e49783c30f3a 0x1e740b489f91e69) (w 0x46c1e183ad04d2 0xe8c4f44295925e 0xf0c6d7855903b2 0x166414a879d0236)))) (q (q (q (w 0x7640a84297925e 0x12445c8429980a2 0x20419982c1834a 0x9a4136829913d2) (w 0x166414b8cc70dc6 0x24bc3ce811b0786 0xb040404297852a 0x331c371826904da)) (q (w 0x5446d7805700a2 0xa54497811b0786 0xa4c148843c8533 0xa6449781a907ea) (w 0x4344764291852a 0x8f4356804f1236 0xa9c14f87770d5e 0xc2418a86e3199e))) (q (q (w 0xf0c09482690842 0x16542cd82950526 0x46c3ce804b0522 0x46c1e18f33125e) (w 0xf0c4fc800f125e 0x436497811b0f3a 0x43608681f1125d 0x2b4400786cd1259)) (q (w 0x166c086849104da 0x46c3ce89f90522 0xf92086c3c3125e 0xbc40f8c3df0eba) (w 0xa4e4c0800e8523 0xa5602b85a31991 0x1ddc1d6852114d9 0x15241e18ab5169a)))))) (q (q (q (q (q (w 0xa66136879b021a 0x1ab2160c4fb0ca5 0xcf461a4305891e 0xa5636b8294862f) (w 0x10645a989e3165d 0xc46ef4333877e 0x66e0cd85d28063 0x146428a846b0761)) (q (w 0x115a1bdc7790ed6 0x2bb21d1c7db1996 0xe9e28385690bee 0x6e21d4c45b13ed) (w 0x8d471c8d631796 0x34fa11ac5f30f46 0x1b3c6c643df8cde 0x37243a887be87cb))) (q (q (w 0x148638c8255080a 0x9cc33986cb0d51 0x34d43f282908ab3 0x1ea421e843b0362) (w 0xddc06480cf03ca 0x4ea148cc5506a2 0x99468040bf817e 0x349c487426595fa)) (q (w 0x3614699835306aa 0xd4c6b0456986ea 0x9722e9c81b1e6e 0x192e34c869d05fe) (w 0x1b8e18082f70875 0x1c723a1c5911a25 0x2ecc13646e38dc6 0x2b1469a4751849a)))) (q (q (q (w 0x1f4666586568ebb 0x360a449c3671675 0x233e3ed81d50bce 0xcca476c7db0e35) (w 0x2982199c26d0d9e 0x28422849038392 0x13f470d865a8143 0x106c20c8b53014a)) (q (w 0x168c55e845308b2 0x240c22840a583b6 0x26d2481c7db08a6 0x1b0c647490992c6) (w 0x247e658881c921f 0x2682493c35b18c5 0x3992495c7850d72 0x6c144492d86b6))) (q (q (w 0xc6455049318026 0x298c306848e92a7 0x1f5441e86cd0f9e 0x26062f78a3e92c7) (w 0x151444c84e708fd 0x22660d68c8689cf 0x268628a85951461 0x26b60a480fb0d55)) (q (w 0x150a4dac72b0fa5 0xc02743a98752 0x35c0f18a5e809f 0x14b400e80ab0fce) (w 0x202c407810f0a56 0xc59f8c6f0fda 0xf2445640d78afe 0x5c09c410f81e2))))) (q (q (q (q (w 0x64a09cc469003a 0x14b60818a490bf6 0x3212405c4010739 0x16744a246e58dca) (w 0x25163ea8c64915b 0x26fe28a85910a81 0x247a4f2ca3315ed 0x1b5c3a3491f8fc6)) (q (w 0x3e42a149e9938e 0x29bc1b940f988ea 0x330c1808205073e 0x121c4258d4d0fc6) (w 0x95c35a8bf71cb2 0xe7a4f6c6bf0f0a 0x49a1c9ccb50726 0x1c924f8c5190a2a))) (q (q (w 0x54a392c5150b22 0x14b24fac5a303b6 0x2da296c1ad082a 0x22d205bc96507b6) (w 0xf14590838706ca 0x14542d543db84fa 0x27e60698d98916b 0x1a524bfc3ef12fd)) (q (w 0x1e7444946958f4a 0xa7e135829e9127 0x22d62a288b50a8d 0x25d41f081890fc9) (w 0xd4425d82b10f4e 0x16f410c87e48313 0x1ef461d83750162 0xd1452283e302c2)))) (q (q (q (w 0x2c63d283ef069e 0xc120b0c22b07bd 0x19cc139879b15ca 0x534709814e8563) (w 0xc165ca8502829f 0x21b21efc4fb1ab1 0x1c74131888f0bea 0x2fd434c82ff17da)) (q (w 0xbf412e43e38cbe 0xb5c168844285fb 0x197c35e867d0d02 0x25d61808cd68b7b) (w 0x18a509ca531171 0x286645488a101ee 0x1e043fe89750875 0x2862516c1b7035e))) (q (q (w 0x3a7447e4a19821a 0x14aa50cc8c91432 0x12145964a338bae 0x1f8c2888a331432) (w 0x16f40da8a2d10da 0xb4416b86fb0dfa 0x84410d821d0412 0x1624340867d03fe)) (q (w 0xb4632f86bd0f02 0x10fc16bcdeb1a61 0x21d40bf871d0bba 0x21b43f5885d111e) (w 0x110c0db87f6887f 0x2cc2a94511929e 0x144479b850f0dca 0x1b9c52e82dd0412))))))) (q (q (q (q (q (w 0x117422f843f0df6 0xbfc59682d108c6 0x2bf432f84850d32 0xb763c086bd0b12) (w 0x14462a9818f187d 0x3cdc414850f00f2 0x121434c82ff0c96 0x143c37245bd8f02)) (q (w 0x1ff43f18cc30fef 0x2cb42de894f17de 0x1624242869905fe 0x5fc3b14a2d8f02) (w 0x1fac42e8d3710ea 0x28b40f18a5d0df6 0x117422f82dd064a 0xbfc59682d108c6))) (q (q (w 0x2bf432f84850d32 0xb763c086bd0b12 0x1d8e16982cf14b9 0x1c742ee89cf1bc9) (w 0x2174447887502fe 0x1ff24e7c86d0fd6 0x3cdc4a78397127a 0x2ca42aa850f0fc6)) (q (w 0x24f624285890f02 0x21cc1c887f70fcd 0x37ac0db85dd0882 0x162441287fd04ba) (w 0xd6c2de439185fe 0x17742878deb0dca 0x17e41c888690fc6 0x118c16e8763127a)))) (q (q (q (w 0x273c37d8a5d0412 0x1a645968afd05fe 0xb4422f845d090a 0x1e0435e85890cbe) (w 0x117422f89cf18e2 0x1a6417f8b2d05a2 0x162457e865f090a 0x26ca16ec7810d7a)) (q (w 0xc9438e85dd1296 0x1fac21f888f10ea 0x64421e435b90da 0x192c24b86350723) (w 0x1e042c481af19d6 0x13bc0468094887f 0x21419281b7011b 0x21dc21f86050ffa))) (q (q (w 0x1b92042c589104a 0x192c6618ce1016a 0x18bc21a843f892e 0x21fc41386050c66) (w 0x1f8c38a87f10fda 0xe4431945bd9bd6 0x37ac00c85bd035e 0x2143fc88690bba)) (q (w 0xb742318a5d0412 0x11741ad86e70e2a 0x1af432f82d108be 0xd6c37d85890f02) (w 0x1624168845d08be 0x6443f88ebe8033 0x18ba042c6330882 0x21fc4138605087e))))) (q (q (q (q (w 0x10cc0d7817f0fda 0x1f8c2ee8deb010a 0x1ff2042c71510d2 0x192a1adc1af036e) (w 0x6442008635092e 0x1ff4302808c8323 0x21dc1ad84410322 0x82416a8085104a)) (q (w 0x197c37d871514ba 0x117400c876308c6 0xb743c086bd0b12 0xb5a042c2d108be) (w 0x21d438e84410bba 0x21b43f5888f06b6 0x117c00c8763010a 0x662c482d108ba))) (q (q (w 0x13bc042c5b10c69 0x305c38e408d9bd6 0x7a45fa42d79122 0x16d42d984970eca) (w 0x17d40c886330c6a 0x1e0435e85890cbe 0x2fd40f4864a8723 0x18d42d984970eca)) (q (w 0x1edc3da84030c66 0xb5c413839104c6 0x1af404684bb0cbe 0x10f2046c5890f02) (w 0xb4404684410ec6 0x17cc3d18c2e811b 0x2340d781b704c6 0x663c080190976)))) (q (q (q (w 0x18d40d78c9304c5 0x1a5c020849b07c6 0x31c419082871786 0x1e042c480190422) (w 0x66168845d0d7a 0x18ba020c5f31a11 0x972046c5bb0b6a 0x18ba16bc1e91986)) (q (w 0x3afa1c8c5b90b66 0x18dc31781af02fe 0x23443687a10bba 0x32dc50c408d90d2) (w 0x297416682c703fe 0x21b437d86eb00d6 0x118c16b87650722 0x23424c8bdf0d36))) (w 0xb7400c8699092e 0x197c168845f08ba 0x1ae2c487810d7a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5704785945),(3,222653386473476),(10,29319698045378695052599316),(12,274853822287888689918575493165),(18,68916741670855888258367625),(19,106115154387097),(23,70126147101307335622434980),(24,7268845924141365510277),(26,455617249307282388811407106068),(32,572022031244861531),(34,5354813653491273922465216791248900),(35,609132695986992818824632541237),(36,9408965498459691565215),(39,1026937271796539457),(42,8560320675132556468377),(48,1787984580960362514),(49,824258248953856148),(51,824258249222332564),(53,7971714914111772814481801410363437),(57,8191322758109136601190),(58,905323042515001497),(60,222654191878160),(66,3579087235098683768864),(67,8449383440633104236568),(70,65300820269502208574475289552761659438),(72,240188780772721978633261137944),(77,3800484189480675581997),(80,9445602264933326971031),(81,9445732885817342435424),(82,77378668915749793855381600),(86,314472435577831729993401802773),(88,4685909877974632931373),(91,20439030593465968172176081332224598020),(94,70124486732196270763614341),(95,2089335803480809129154869171732484),(96,140750441865369),(104,257522056795314166892698214405),(107,240188176051454170395798986775),(108,14499519157499955658756),(110,55617340025843423485517960),(124,7969952822025367494789),(126,70126146975197199670255779),(128,8634121187518869840077),(130,8227927965295285297222),(134,100616656592982),(135,7859218298442515480729),(145,609131789255712101706524459157),(152,1031441426146500777),(156,802211744924353257518410235929),(157,2089303612807477411444746507927556),(158,65288783390680211382255765),(159,7969817698090406273160),(160,215511124738119),(167,534850550051423518200377278596),(173,1148555358362910816),(176,1031441426146468003),(177,257522056869060610790890029060),(178,58035154771594431362695316),(179,1153052361860161737),(180,9076766462650938220691),(184,2109620691987591973784272165289988),(188,117651435364375),(196,32340979522695697113694212),(197,572022027889033247),(200,1802303063642115545695522100656932495090650190946519744543),(202,3837359656632313913361),(203,633902378359595177780024975504),(204,633895425929192633554361434208),(205,75566055071195379098968215),(213,973051399502263973480839192594),(220,2361390425161636970512),(221,7969862727489610219665),(222,3542063117819367899152),(223,125355600388149),(225,10805829728),(227,95668317397088),(228,106113677910112),(229,571992890830921752),(231,10805780576),(233,10805715040),(234,12953329760),(235,60755311598652749063069798),(236,88520954880096),(237,106113677860960),(238,106113677795424),(239,29319144566479895058849804),(242,549474892828287001),(243,7859141737248580796456),(245,954851092134076457),(248,34088887336986),(249,74355727132368821506220164),(251,9224480046622017118371),(252,8375677594560688963747),(253,9445777926760882086064),(254,8449410519962276364451),(273,30224768984008544149979140),(274,1062975419295498403),(275,7969952807180618244249),(276,869294245227552870),(282,2576158202832879230026447457878040),(288,14227611673),(304,35737685041177),(305,4649079464410648657936),(306,160630393045894718059925143045566850285572),(307,92919941062758),(309,96218610196582),(310,100616656707686),(312,96218475946086),(313,100616522457190),(314,574473397164594652662899458144),(316,783718705347706983),(317,819750800901554279),(321,3984965149814424313933),(328,2398355985748044562457),(329,574473396020783930652583207058),(330,905332388095271008),(331,824251650809790550),(332,9408663729242681507942),(333,77380034168466581625315493),(335,55617081744409742328004710),(338,70126146961678702662951015),(340,31435871735624143372337174),(342,4058562945784431878182),(343,1153049061714403473),(344,1071974371340607590),(345,7859128219851488149544),(351,131403183644834),(352,8191345279405808418912),(356,3837138964855463813125),(357,3800484182881995169835),(360,31133566534268891171397677),(364,1153027619761332384),(365,3726679200437400870932),(366,31133566534276588088336429),(367,815249400431542418),(368,56627869065251),(372,396351403905458184),(373,3837377657285250457638),(375,807172572763133262769930436646),(382,10846969271807239315490),(385,17282053248809157928040318413396049924),(386,633897239908289924001361887329),(387,819752450236145829),(393,609136625364764877852272533606),(395,7416419875081774465177),(404,91882088771732427979923472),(406,7416419872882348507272),(408,11879686302),(409,7416460417374965014630),(413,490950639540076588),(417,3837377660034230853640),(418,974901),(428,382838957232463877),(429,1765464384605634593),(431,549504032302604307),(441,160630559239894627827267003932194306654212),(445,64383085276263205536276632),(456,436899197540261968),(457,292182262275129489041381335062),(458,35667149065308140458106903),(460,34088551759894),(464,101167217803417),(465,7121298997547969658976),(466,9445804936813304217769),(467,4990047234985534171455083749498965),(468,65289853518002668224421924),(469,4353827965996116385811),(470,855785096552431766),(473,314467599616235798551756742660),(474,729667262273962068),(489,9076667383459068944550),(491,463924643527991334),(493,869294245227429932),(494,12913288357932669026327),(495,954878033189175392),(498,968384432145981542),(505,46732801318937),(509,120407396147332),(520,9445804950007443751057),(530,3247018808627530489881),(531,14832738400),(532,27204004159657835187290116),(533,12080816193),(548,7121271975399778410649),(550,125906229436460),(565,963858841145106578),(576,12214345791),(582,118210990497894),(584,13423403111),(585,14362927207),(594,4462657536015967971639577086197847),(595,454896551404675117),(599,109958075703367),(600,8449568162992671047782),(601,70730720718609487465332872),(603,7969898771131109802080),(604,999917878961954963),(606,222658218901580),(613,954832945695694908),(615,12886310973),(618,160631057720752219636014487183603987144708),(619,77380034168492423705805005),(620,1153052361323290800),(623,125357748953229),(624,574473397570472579474476384420),(625,116561655931021),(627,4807495643222139361526742492004500),(630,100617462063273),(635,14027432032),(636,35737819258921),(637,14027399264),(638,77379443782593024921575520),(640,14026940512),(641,941364485729419361),(648,292184982358223636802780577823),(649,14942268070955837972498),(653,9076816006643677257830),(655,9224480046622621212819),(656,4685941425712683933737),(658,1062977070777671843),(659,35737148137504),(660,534854781291855219797137703048),(662,572010482681241625),(665,69219120699707185345888404),(667,950371684984594581),(671,990910679573217413),(679,100617462030499),(683,3837377684775725506565),(684,968384433085505638),(686,1783486482448433198),(689,3541982045879048273936),(692,31435797930625203016474660),(693,463922444504834121),(695,3726679198787327926308),(696,31133418946813199529615398),(698,4685909894469454659609),(702,42540468468883128537408631608762359878),(712,119311441764448),(715,119311441666144),(716,119311441272928),(718,119311307448416),(719,119311307055200),(721,119310501748832),(722,977398781112287329),(723,9445764404414980137129),(725,977398780306587745),(726,977397680794959969),(731,130307430506668),(735,574464024742419781414476505113),(740,1108009768114151602),(741,9445804950007913455774),(743,1108009767845380251),(745,148569127168372489870674960388),(749,29017651170514560356597764),(751,121510733455456),(752,14832853088),(754,121510330736736),(755,14832803936),(756,2576158204948905229210320479182870),(758,995415378645057633),(760,572022027889033263),(768,468400752277348360),(771,122610245099616),(772,140202699612256),(773,122610244640864),(774,140202699579488),(775,122609976205408),(776,140202699120736),(779,3800358068347996520473),(781,1144036915530088545),(782,3394597273063909433349),(783,1144036915529629793),(784,1144036915261194337),(786,141304291393633),(792,8227684756621756071968),(796,122610379268192),(797,141302211256416),(798,122610110832736),(799,122610110439520),(800,121510599204960),(801,141302077005920),(802,141302076940384),(803,121510061940832),(804,250093207633782273363243466777),(805,5963320608758734235036160794886178),(806,119311038685280),(807,292170473514115062158049017860),(808,9445732885817342951520),(809,8191345279406278180960),(810,9445732885817342558304),(811,9445732885816805687392),(812,9445732883617782431840),(813,9445723876418527690848),(818,2393542236975084184354286167466009),(820,436889297707253777),(821,15369789542),(824,15772442726),(825,15235047526),(827,8006846278831738380350),(829,67401968339036117913903126),(841,94019519832167),(842,9076843043631986950199),(848,124807925784678),(849,9076870068534930620518),(850,9076870068534930358374),(851,1071984267951915110),(852,8560307181928007909478),(853,34088551882774),(854,9076870065234516426854),(857,92367500091437),(858,495452590638030889),(861,3800358072196287201305),(864,8523726903),(866,15638241382),(867,128108474212454),(868,128108473950310),(869,15638012006),(870,15637749862),(871,128106594902118),(876,1049464070926041191),(880,1765446791144415257),(881,13503584176538449879100),(884,990908477529653400),(889,6494037635399687618700),(895,269902968419188923580549472274),(901,1031419433027993733),(903,8449437548707738624102),(907,100617462030484),(909,9445795925764081000544),(911,16040943718),(914,64987622018051470791540791),(915,16040452198),(917,140203773485158),(918,140203772993638),(919,1144045712696524903),(923,14905428604010761609250),(924,454899300049461268),(926,69219342060636069860417682),(927,314472435504022235700426743829),(929,990910129817288800),(936,55314591999032214910992485),(937,54429986775078),(938,8560320698775345209508),(942,1318505193062037218204455505436676),(945,463926291050405933),(948,571992890830938144),(958,129204831051872),(964,572010484829167686),(967,31132127499067310207008772),(969,17114783846),(972,16577650790),(973,16577388646),(975,9076770979995400216723),(985,761192454027714604),(991,69826371108926),(992,396363500479750149),(993,7010591510958192271462),(994,69825565704245),(999,1153061708313116862),(1000,77379443800611274406346848),(1002,17249067104),(1004,141304358510688),(1005,17248559200),(1006,125907236135081),(1007,14966546578),(1008,213862125879372),(1009,216056316706820),(1010,3320567072149536391172),(1011,218255339962372),(1012,16321753078515690612342788),(1013,220459195646028),(1014,217706389553168),(1015,17281079596588255268336518619606491154),(1016,224853215133712),(1018,215420307215227245216076529668),(1021,213858098855952),(1022,215507366297616),(1023,14757800630218742456338),(1024,220455168622608),(1025,499958389288804420),(1026,19608344260406572436241149817239355408),(1027,3099206139966084235268),(1028,463904850170945558),(1029,4353724365611158724630),(1031,3252503),(1033,436900846807425041),(1034,3219739),(1036,9408965512751396282463),(1037,32988905807891),(1038,292172589650920822259486687236),(1039,53330676514847),(1040,71335183677961896250147016),(1043,3252519),(1045,3350823),(1046,3186987),(1047,3219755),(1049,125909316288644),(1050,486445941138989091),(1054,17114718310),(1055,688331536072643242067096690709),(1056,3800484190580187258921),(1057,1062975421309165769),(1059,1115157053443850429061733371390255158077292548),(1060,3252549),(1062,3252551),(1063,3285319),(1065,486445941139071012),(1066,4095654622005155168302),(1067,217710416576588),(1068,40877493286893090413787632707876233252),(1069,8052418699641302172941567645597700),(1070,224307486343244),(1075,3187055),(1077,3219821),(1078,216061149134924),(1079,477432693832450124),(1080,990909029164671124),(1085,257520848017082000808675057681),(1086,549504032503906339),(1088,257520544789345295033002434584),(1090,1416263397510015110796392331549878651709440004),(1092,2251609940123301666887350513639463),(1093,9408663729242681540755),(1094,4501537037571811065906),(1097,9224403479381037998243),(1099,65289927305007551975243831),(1100,3579082731499055996953),(1101,218256615301124),(1102,7416383839136856023180),(1106,833265441161150488),(1110,1031444725486919776),(1114,66498779292607692693209185),(1121,35737819324452),(1122,1031423832416747666),(1123,455616644918064983299867820100),(1125,98967589756989),(1126,11208220727),(1127,117111478820960),(1128,1153027619761234080),(1129,17281708413190526589696146536373886992),(1130,468429892825489444),(1131,69824827285529),(1132,8523595831),(1134,68916889258322026468835528),(1140,292768064666525749),(1142,8707768532430694457440),(1144,67103352950424095817187383),(1147,240180014621494573192085487634),(1149,14462634679850527547410),(1153,106115624271968),(1155,22064925534484117701410825),(1156,532374972204375226847826526361),(1157,13422633001),(1159,328785315336847385),(1160,77379812740001846319915153),(1162,240180014879780513222387548178),(1163,490950639540117548),(1164,109962437927015),(1166,8707894644217054699668),(1167,21103887893607287786381126137806979076),(1168,7010591510958326489190),(1169,3837215523849770311697),(1171,4501537032622934777875),(1172,257522056647627616066335965208),(1173,495452590436704297),(1174,531454995149791251),(1176,468396903785209861),(1177,3099291723202612600836),(1178,4381527900321481439729077982666900),(1179,9076766468696171503718),(1180,68916741670855888258506900),(1183,9445602259984987791520),(1184,292763115857453076),(1186,140203504885856),(1187,8560320691627378376857),(1188,117657945514073),(1190,3468384250457521315862),(1191,3579064714899979952159),(1192,4058752127206357917737),(1193,40878588658329509370252511807982084132),(1194,959367887847760020),(1195,99517145063570),(1196,959366236768223379),(1197,815249400700018821),(1198,1807988108998335512592),(1199,9445602257235738886297),(1200,224852409729028),(1201,9408740301982292295776),(1202,3911115109376611991556),(1203,4381456084685895986383111464607794),(1204,32989040254996),(1205,4026966052),(1206,1697253593662491852804),(1207,1026915284316102803),(1208,3984965149814423920681),(1209,486445391383207977),(1210,4353900032388126728239),(1211,990910129816936596),(1212,99517144965164),(1213,436884902144081945),(1214,8707917141872414662796),(1215,3557138452),(1216,1004359347591594057),(1217,8560118005452541993105),(1218,1044961022799421613),(1219,463904850171019305),(1220,4686004453566807679023),(1221,1153027620231028896),(1222,100067035111527),(1223,454896551270432813),(1224,270245118056177705),(1225,1049448671051579432),(1226,4058752127205888016406),(1227,117110136520868),(1228,990910679572750483),(1229,9076798002144061595846),(1230,117661167190105),(1231,12148170884),(1232,8191322759758336958614),(1233,75566055071195379099230367),(1234,9076798002144061595798),(1235,70126146975196649444515973),(1236,101553347939365898644881424),(1237,9076870066881837711462),(1238,455610297135174820400791478325),(1239,968391031162069145),(1240,7896035226495378194534),(1241,3911115109377417396240),(1242,77078245480484180512456806),(1243,9445804950007913652393),(1244,833265447134036008),(1245,8781713156154108223584),(1246,7859114700806403817619),(1247,990910129816895584),(1248,864784047455862836),(1249,3726679198787327926313),(1250,69218419556783805007446152),(1251,97318120980524),(1252,7121258459103539544200),(1253,106115020038291),(1254,125906430894233),(1256,3320801259330159706135),(1257,8191327264457341788313),(1258,391859901389021204),(1259,47834460618772),(1260,69219378967641615043338372),(1261,574473094970082794893887996036),(1262,990912329042010260),(1263,125906430894243),(1264,101167217844387),(1265,106114751733918),(1266,4787215709498566198793150925283378),(1267,7121267459704650645606),(1268,77380034168475377247715372),(1269,12819243169),(1270,255046176642897876106415906820),(1271,70125113998057619821199513),(1272,959382731321753751),(1273,30240126828564),(1274,60755643707594021924831328),(1275,56631627382820),(1276,3984951630217771130905),(1277,70124191579785292424700040),(1278,8560320698775009566884),(1279,8560158544446727987336),(1280,7969961829224621981798),(1281,828761848849571973),(1282,869299193029853280),(1283,101167217877155),(1284,99517413482644),(1285,1062977070777794662),(1286,414379549934395411),(1287,1031425481348817032),(1288,105564659490869),(1289,828762390618603560),(1290,869299193029853337),(1291,8560118009301034098824),(1292,3326528126075471593815994936918040),(1293,455617247499204227614418591817),(1294,14966546581),(1295,1022438076189417620),(1296,1022374296796299300),(1297,572024229395619902),(1298,454892702778204165),(1299,270245117116358661),(1300,3837377657284981891077),(1301,4353854988144777551891),(1303,32946955232150242298314756),(1304,8191327264458147430550),(1305,3579078226249960276036),(1306,31433584114150981452881941),(1307,64874877337622),(1308,3557064724),(1309,1044961020786090148),(1311,463922444504809545),(1312,314473646569884845858921717796),(1313,70124745022643749386526856),(1314,8523276310),(1315,9445881498006969508009),(1316,571991241227755547),(1317,571991241563455530),(1318,3726625148993857298457),(1319,3837319124235667931153),(1320,4353854988144777797654),(1322,499958389490360388),(1323,35738288791561),(1324,8707894635969509474406),(1325,210466129132587454921537937429),(1326,59380540940324),(1327,4362510372),(1328,12953460894),(1330,8449581680390569140357),(1331,8707921674611717644457),(1332,129208187396292),(1333,11879653534),(1334,824254399589310608),(1335,468396903785332753),(1336,1108014716520284262),(1337,8560320698775009304709),(1338,1031441426146426982),(1339,8449599696438547857613),(1340,1017922379719188582),(1342,382838957232390169),(1343,31133566426180300218638372),(1344,3837386668332997222436),(1345,3800484172986323378212),(1346,69217792367483099657945190),(1348,4989943235028163053393220659781640),(1350,32988905971753),(1351,3557138473),(1352,633883637795493608715499864216),(1353,8560320698774203957381),(1354,328785314464317460),(1355,14631002263),(1356,9445795941159391469737),(1357,69218862391235961693569126),(1358,64874877411369),(1359,9445791439210440949862),(1361,360328107062009881),(1362,53199119402182096639008866),(1363,9076653869361651851427),(1365,116561655046169),(1366,382835108740366361),(1368,3247009808025748152345),(1369,9261328500421825994916),(1371,3246955742287815188500),(1372,3136275277845557878804),(1373,9113754549483296104617),(1375,3726656682439263985684),(1376,31435797989182994966454308),(1377,31435797948646748888268820),(1379,609137531025688538342926655524),(1381,486445941273698372),(1382,414379550068875332),(1383,959366238043398297),(1384,968375087236694163),(1385,436884901674197017),(1386,14905257468874591666192),(1387,56629211357225),(1388,9076626847213795401751),(1389,129757741351014),(1390,1031423832416952468),(1391,1031430429688086697),(1392,1071984266945257574),(1393,414379000178352148),(1395,531460493849018406),(1396,64875548565542),(1397,7121267469050499432550),(1399,1108014716520022118),(1400,7268485587786221010952),(1401,959367887847833753),(1402,292766964148150304),(1403,66498779337643682792120370),(1404,531485236082286662),(1405,106114751766686),(1406,463926292795432998),(1407,391847256133091353),(1408,129207046316134),(1409,69218936178212807294337126),(1410,396363501016621075),(1411,1058471818326024355),(1412,454893802491289620),(1413,16624427273292065200537604),(1414,328789163828871193),(1415,8781695138458540515430),(1416,9261121310098747441318),(1417,382835107532316680),(1418,1783461189653897241),(1419,990910129817165977),(1420,990910129817329812),(1421,30240126844950),(1422,4362510356),(1423,572024226576678938),(1424,869294245227561108),(1425,454910295165779973),(1426,125905692598374),(1427,3246874668697624141832),(1428,3800452665933491224649),(1429,213857293451268),(1430,4353868500592994476102),(1432,905329640255856742),(1433,9224389968582155886770),(1434,40878142403238240929929655794224275476),(1435,9445602264933326987424),(1436,9445602264933259878560),(1437,9224480048271284650147),(1438,12148088985),(1440,9445602261633785397393),(1441,617050326306177060),(1442,4353827965997123420182),(1443,129208187396260),(1444,129207985578148),(1445,125906229502054),(1447,32989040255012),(1448,270246217769132073),(1449,106115691372688),(1450,8560284664479895593158),(1451,9076793500193768792262),(1452,9445602261633181343881),(1453,1076430138118160446),(1454,1076465322825826422),(1455,131407546130650),(1456,9445777922363506688176),(1457,1108014714238320742),(1459,9076798002144061104275),(1460,3837377677628765667349),(1461,9076829517442761146470),(1462,8560262142083443769353),(1463,454896551404675113),(1464,567036991072847916094341660774),(1465,1153027619290603553),(1467,34088551882790),(1468,14362787959),(1469,109961364119641),(1470,463904850171043881),(1471,463926291520135173),(1472,294030552683181666027296840680247660978214),(1473,7969822190145161560087),(1474,1031441426146500710),(1475,257522056942901639629253148693),(1476,633883637500336694137533497496),(1477,382838957366747161),(1478,6789226070776260657254),(1479,60755311598650549368684640),(1480,8191327264457341984921),(1483,9445804952204587901030),(1484,1031423831812808851),(1486,828762947690086502),(1487,382838957232504857),(1488,486444290798067748),(1489,463895503181217827),(1490,7933059328928937877606),(1491,30528623955072464741277704),(1492,4353823444802960932889),(1493,1787962040972025876),(1494,314466088458938756768922222596),(1495,50583374045204),(1496,1031433178601300070),(1498,7010587006259187490918),(1499,7121298991500185829529),(1500,1785062510947989906970636508667913),(1501,68613218786218541195608166),(1502,1130524467246309524),(1503,117659959255191),(1504,8523276326),(1506,9076870068531105128550),(1507,3837170490052855488520),(1508,968391031362732128),(1509,38387896309796549945917471),(1510,1153027620231053408),(1511,5638727773255976118991888419274760),(1512,4685720715243397709828),(1513,3984951630217771065385),(1514,819752450236145826),(1515,9224389968582357172326),(1516,33549388792942766262992900),(1517,99517815996548),(1518,4095654622002202001424),(1519,3726571101399275610120),(1520,6166110030383342991776328167063560),(1521,125907034874009),(1522,3837377653436489867269),(1523,17282053283478733099583598636000542724),(1524,3579064680812099280904),(1525,3579064689608527872017),(1529,2048768509300675169246986050641941),(1532,941364485729673313),(1533,101716972716072),(1534,1837526928593756245),(1535,463926292661215268),(1536,8449631219985866236036),(1537,869299743725199456),(1538,8560320698774204096645),(1539,69825498636350),(1540,31435797948646747076198405),(1541,7933059333877948137574),(1542,1071965574308085862),(1543,9445881521097921052768),(1544,572022027553349663),(1545,3911115112128210075664),(1546,486445391383273513),(1547,1783495275789672464),(1548,8449568162992670687328),(1549,1648386740300103743),(1550,9445881489759491399833),(1551,9445602261634725028000),(1552,5192928282311992406034847274434750),(1553,869294245227552916),(1554,436899197540278292),(1555,12148031637),(1556,2109588495269298967992738181750792),(1557,1031448573777617060),(1558,1062975420436652134),(1560,9076626847212990832787),(1561,572022030372397118),(1562,7416419876731041906841),(1563,14610042008051426533401),(1564,302093036734689096261987229717),(1565,69826908004383),(1566,3505034512886631948292),(1568,3726688208735562776580),(1569,25993897523213369436422148),(1570,25692736069540179337207812),(1571,178677753790540),(1573,88860733674070117599002664),(1574,292768063391211537),(1575,3136275277845490769940),(1576,35738154819625),(1577,77379369959587935748825184),(1578,35738154688537),(1579,797194311400996900),(1580,64874877280281),(1581,486447590608248900),(1582,8560226105037402456160),(1583,499956736397221924),(1584,257522660704686531363129729047),(1587,477434343301267532),(1588,999917329072070758),(1589,396363501956341780),(1590,9445732883618118344800),(1591,436899747295649815),(1592,481942341511651369),(1593,633894216818887559941291032672),(1594,70125556800993927917543526),(1595,6087889455221636931609),(1596,65289853441459620326613142),(1597,77379443782593027605930080),(1598,81919455436868),(1599,7084364968207005712532),(1600,217707530608656),(1601,69825498636343),(1604,106115154485396),(1605,69218382699329952165290086),(1606,8560081976655387877385),(1608,810742502202318995),(1610,9445723876418326364256),(1611,468400752277372933),(1612,7416419875631530279070),(1614,783718705347731559),(1615,1153027620230799456),(1616,32644834507276465109377092),(1617,869295894763405408),(1618,572024230268117079),(1619,3246919713490326421521),(1620,46732801245209),(1621,1022435876964696212),(1623,619033495000543447372092186660),(1625,100067638698036),(1628,46733271146521),(1629,51682885672982),(1630,9445732883614561083488),(1631,3837125451857222836232),(1632,1062975421308764229),(1633,216057726263300),(1634,1062977069368344687),(1635,12282388612),(1637,106114550341728),(1638,3911101602428839280644),(1640,17249067072),(1641,9445804952206936744094),(1642,31435797948640151952490501),(1644,68916889258320926755881160),(1645,35893375125102029574022451082675167268),(1646,8154447287659701805158),(1647,117110136389781),(1649,1148536116775272544),(1650,3173164278886158188548),(1651,257522661147534504764931063812),(1652,7416419880579332604062),(1653,436884902009823263),(1654,7859258841836089974932),(1655,1031430429688012948),(1656,990910679572963476),(1657,968374536876777616),(1658,1004417622379003936),(1659,125905692565650),(1660,38387490386846387553165344),(1661,74357719601438152717828198),(1662,436884902143983641),(1663,4685909894469522219088),(1664,4353927053985891147849),(1665,9445602264933326987360),(1666,106115154387040),(1667,959382182840967301),(1669,64987621946024666032447634),(1670,33249297426088779860983830),(1671,218262923395076),(1672,3837377684774920232965),(1674,972895731307806813),(1676,4381456084685895995382613198315558),(1677,55617339782617703767531593),(1678,4353854988144777797702),(1679,43827361269562908573114372),(1680,99517748903973),(1681,9445602261634725052560),(1682,46733271146515),(1683,37937178124293),(1684,100067035119783),(1685,1108014713231712358),(1686,2555875795345253617333719280558153),(1687,990909030103941189),(1690,148568824678609120487421378564),(1692,106115020128409),(1693,14832853205),(1694,436884902009708561),(1696,3914960668636651497293875316981847),(1697,12080128061),(1698,1031449121452834983),(1699,860244157368016937),(1700,14499672296930857369604),(1701,8449577176790941769861),(1702,118781315487992128087465988),(1703,671084725137514504),(1705,247727119315181573),(1706,16624611794784794387357705),(1707,3800421132487614578713),(1709,16624242828372074685399044),(1710,571992890830938165),(1711,7121298997547969486944),(1713,436900847076179985),(1714,534974393573084163096935488125231522005008),(1715,71335072952453208495915140),(1716,1062977070777532518),(1717,869299193835290777),(1718,783719254499467401),(1719,9445804952208547586144),(1720,534855083523274103454310801556),(1721,8191327260608715554912),(1722,106114550341776),(1723,70125077104573321095487640),(1724,7342335617775384059989),(1725,633895426002997624247709122656),(1726,572004985123258393),(1727,9445723876418057928800),(1728,12953436321),(1729,9445723874768790487136),(1730,3837377668281373466660),(1731,495233748711197223085636001940),(1732,4353900032388126613551),(1733,119687235224578136406892576),(1735,65288746528717261757423752),(1736,7416383844085396471847),(1737,25390246441303525124358148),(1738,3837377677628094578708),(1739,4686004478308705255474),(1740,486444290798067732),(1741,454892702174224403),(1742,3578961113415510278148),(1743,3578997135614587117588),(1744,38387453524891685003911241),(1745,4021858630813608386630),(1747,1026919682362613907),(1750,1026937276964839561),(1755,3578997148809330630676),(1756,7711207445555250233352),(1760,564565947767651419570452988041),(1761,66498890031626628634001540),(1765,14646953510047129419780),(1766,12081004605),(1768,106114550341785),(1771,108312969625746),(1772,15705284821),(1774,8707894651364685750405),(1777,100615448084504),(1779,32040260867454665727688722),(1780,31435650374687562141933576),(1782,999917328065290387),(1783,1058471270181019780),(1785,8449599696438547390597),(1786,7010591510958125113494),(1788,71335183677956398759051412),(1789,990910679573217442),(1790,14295515285),(1791,3726638666391285735444),(1792,70125113998062017867710609),(1794,1112518865903722660),(1796,3837377684774920298501),(1797,9445795942808658911377),(1798,3800421132487614603289),(1800,8449581680390569533588),(1803,8117540287063797440674),(1804,68916889258320926084333709),(1807,14610258191279034998814),(1809,15906586797),(1810,463901001746030614),(1811,99516876472364),(1813,74356059205296692592320662),(1814,130307497607372),(1815,15906676954),(1816,25993897577256564964868112),(1819,3579064689608527888401),(1820,572024230804963375),(1821,1031423832416870548),(1823,1153052362061488304),(1824,8449599694786998206597),(1827,31435797948646747076239365),(1828,3394597273064513642521),(1829,3837386660635610472456),(1830,38387195193896963911598121),(1831,31435650374687562276347921),(1832,130307497607341),(1833,3542139695506580029456),(1834,47832917008409),(1835,109957941469253),(1836,531454995149824019),(1837,14462540114705189806110),(1838,65289927165350881402535991),(1839,1031430429688012966),(1840,6778429485),(1841,64875347238950),(1844,69825901027369),(1845,3726571092053426774041),(1846,117110941868213),(1848,100617461899412),(1850,1787962040971984900),(1851,55529699713069),(1853,3837386664484639416328),(1857,3726625148993857298452),(1858,3726467505962992566307),(1859,828761848245592197),(1860,117112149655684),(1861,1031441426817654949),(1862,12282405017),(1863,117110270763161),(1865,2393460521748304015173008079585284),(1866,31435797935129352399659044),(1867,1842001386934575125),(1868,26599061575950111810437140),(1869,179772432990212),(1871,3726625153942532038681),(1872,15705284692),(1873,436900846807654432),(1874,8449599696438547783828),(1875,15906676780),(1877,756693258285949060),(1881,1031445275377049801),(1882,81917173448740),(1884,8560230603689764896913),(1885,292763116193030185),(1886,7099155351487940967603626408411166),(1888,3579064702802667421704),(1889,819750800968704165),(1897,1053962173867958469),(1898,900812295524974729),(1901,8781713156152967176329),(1904,1053968221517553861),(1918,572010484829167638),(1920,125906229436562),(1921,292768064196681769),(1923,69826907979838),(1934,761197407736316041),(1935,455613017550364399190490120338),(1936,69826907979841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1c0ff8ec11431 0x1ce40bfca5d059a 0x2bc05a86fb0dd6 0x197c1c8851310da) (w 0x1bec0bf86ea815f 0x21431b417f8cbe 0x2140d78e1e810b 0xd54059817f10ba)) (q (w 0x2bc3b281e90fc6 0x1ac41488271056 0x118c22e845f011a 0x2f7c24b869b05ba) (w 0x197c00c86990932 0x1e0435e858905a2 0x110c6758e5a80d7 0x6443fe408d86b6))) (q (q (w 0x1d8c16a8441012a 0x2974104825d011a 0x177443a87eb0df6 0x20941ad8637010a) (w 0x125c24c8bdf00d6 0x162400c86990d36 0x117c32f86bd0f02 0x237a00cc2d108ba)) (q (w 0x1ae4518a130792 0xe6c0598cc311f5 0x434035825b0732 0x232421d83f11162) (w 0x11040da807708c6 0x6418e865f12ea 0x1e0435e82d105ba 0x84412a8286811b)))) (q (q (q (w 0x1af400c831d011a 0x4344d788c08033 0x25635e8d10811b 0x2be37d86fd10d9) (w 0x2ce45485911155 0x230444f89af117d 0x2a9c66f893482ff 0x39d20c8c3bb06c2)) (q (w 0x22cc4508c170436 0x14544cd860d0322 0x22a445580b30f3a 0x6461fa817f052e) (w 0x1e5430687d51841 0x2cc20185151166 0xfd445188a91156 0x7a620189428167))) (q (q (w 0x7a60f483fd11fd 0x18342ad877102b5 0x23d20adc5990f2a 0xfd40f4815b07ee) (w 0x2ce24881910166 0x266a0adc3fd1285 0x183412081918b22 0x1254248815b0f2a)) (q (w 0xc94059892f0032 0x2bd404a8443087a 0x2ce00c865f092a 0x26e059809b0885) (w 0x2ce29184cb1a59 0xdd41aa835304c9 0x1e04475821b169e 0x2bd432f80950cbe))))) (q (q (q (q (w 0x1edc50d40958136 0x2fec2be894302b7 0x12142bb878111fa 0x56a0f4c3f50e26) (w 0x1f544a188fd17f6 0x121434c801903d2 0x15dc57e824d0cbe 0x10f404a809b15ea)) (q (w 0x394a04ac7810d7a 0x200c37e8ccd0a22 0x1af434c867d093a 0x12142bb865f0f02) (w 0x1a6417f82090032 0x121435e87810cbe 0x15dc35e8a4f15fa 0x26e5bf89f7090a))) (q (q (w 0x1a920adcc4708d9 0x7a615f82bd0616 0x236a104c3cb1839 0xd0446d425b855e) (w 0x322c1368b7084cb 0xabe60f88da852f 0xbba15eca3b11b5 0x20443338251109e)) (q (w 0x1ff215fc1111886 0xad2163ce391ac6 0x103452542cd85e2 0x84434142d186ae) (w 0xb760e3865885af 0xbbe27d87d50ca1 0x6060c281811299 0x6160ed87d908ad)))) (q (q (q (w 0x1312178c70f1241 0x285c13d430b884e 0x3ae403e809f063b 0x27e3a68e3f0a06) (w 0x236a1c8c23711b5 0x139426243e3930a 0x384475285170803 0x8be11788da8867)) (q (w 0x1c7c3cc848f0d4d 0x182c530443f95de 0x1f6c62e874f0cae 0x125e27d8c5288db) (w 0x64a24cc5e10615 0x10546378a491822 0x8dc4f741938bf6 0x1b4c55d42378daa))) (q (q (w 0xb7627d82dc882b 0x151224dc78115f1 0x7c205dc0c30176 0x30e2048b7705f2) (w 0x72a0f8ca0711b5 0x1b1c54941cb87d6 0x2841d84409848a 0x135e38484d68143)) (q (w 0x121424d45118d8a 0x13ec3658c5c8a27 0xbc619982f08afb 0x1dea199c3570ec9) (w 0x30222dace8906d2 0x93428d45b981aa 0x38ea28dcbc10f76 0x1fc443245bb86c6)))))) (q (q (q (q (q (w 0x24c449688068b7b 0x30a417a8b0a8beb 0x4ae096812b1262 0x17e630b8c9719c9) (w 0x2faa302c6b51275 0x21443f187f11262 0x179426246999096 0x11cc4568eb314d2)) (q (w 0x1ad648d892f0da2 0xfd42fc83191799 0x199c72c89510d3e 0xc486892b0fb6) (w 0x95c4588785124a 0x39a44a146c78d72 0x12542488ce30dcb 0x181436386b5125e))) (q (q (w 0x1b1e03c8ad48d6b 0x95c35c81071329 0x4ac6db86c68dd7 0x37a2095c2f50206) (w 0x7fc753812b1982 0x121c02186bb18c2 0x199c2fc82f50d32 0x1a7c4a881030cba)) (q (w 0x1e1472c89951256 0x163430282570d72 0x4ae45886eb0d6a 0x34e46b581ff18ad) (w 0x4ac5f188ea8bf3 0x1f5c37246058c0a 0x24341a081cd08aa 0x1ae44a883f50256)))) (q (q (q (w 0x1814486412b91b6 0x18d2095c12b151e 0xfdc09543419d7a 0x250a095c6b912a2) (w 0x24c45f346058f2a 0x341c6004667842a 0x1b443a746998eea 0x328c46d469f89f6)) (q (w 0x54a35ac1db078e 0x115205cc1510172 0xc8c131415195f6 0x1c3e3ec890c8dd7) (w 0x24340ed8c7911d5 0x346239cc9250b3e 0x246c0c285a30632 0x24bc475856b078e))) (q (q (w 0x1ce42f786b903b6 0x18343c2839f01f6 0x2b5c12b870f0f9e 0x261c1fa812b0e26) (w 0x54446d418586ae 0x6143e78a8f0c22 0x24340ed83f50e1e 0x1c4c56b8357130e)) (q (w 0x95c5e089430256 0x18340bc88b082a3 0x5444a1870f0f9e 0x2f0456b812b0e26) (w 0xfd43c28257073e 0x30a20a8c357130e 0x33420bcc03d1026 0x2f841f3418595ae))))) (q (q (q (q (w 0x1b9c27881570086 0x217c40a84bb0f4e 0x1fec3fe82631076 0x18d4751817900f2) (w 0x5e612b840b06ae 0xa2c144883b1ac9 0x6cc09780790ffa 0x6143e785ef02f2)) (q (w 0x4ac3898e590b1a 0xe7c5e08a9d15ae 0xd5c4c3840b07ea 0x1e1435c825702a2) (w 0x224047828a80f3 0x1e445840898372 0x1e612b8bc11286 0x262a097cad71219))) (q (q (w 0x23ac54788db0fae 0x1b9409781cd0bf2 0x1ae44c383f500f2 0x236a03cc35704ae) (w 0x199c584412f85c6 0xc045bb415184ae 0x14fc007417985fe 0x6162ca85151332)) (q (w 0xf2c03f81c51ae1 0x2c620680b08373 0x14bc635801f016d 0x7e069875b0f42) (w 0x195205bc7771775 0x120c2df41c58b32 0x32c5934263884a 0x1f9c17487ec8517)))) (q (q (q (w 0x83c40483230636 0x1aec6308617178e 0x1fba171c2570086 0xe7c0818b0b0646) (w 0x3964107830106ae 0x121a180c20104ae 0x1d4c1cc869d020e 0x8043f1884b0602)) (q (w 0x80612b8e59041e 0x317c01b8373146d 0xb8c100828914de 0x1ae472c812b0b0e) (w 0xab2100c78504ae 0x317c18d825512ea 0xab601e8cbe841f 0x236a171c94f0fe9))) (q (q (w 0x8cc46d4301867e 0xcf619e88da8467 0x236a121c24311b5 0x8b446d423f847e) (w 0xcfe38688da845b 0x236a1ccc70511b5 0xb9446d42ed85da 0x1be03788da85cb)) (q (w 0x236a173c2e711b5 0xb14038439f92fa 0x91e162824680e3 0x236a124c2c50491) (w 0x1b446d43398672 0xf9e162871080db 0x236a205c70711b5 0xcbc46d42bb8576))))))) (q (q (q (q (q (q (w 0xade15b88da865f 0x236a15cc2b911b5 0x272446d406980d2 0x15ae4e288da884b) (w 0x236a2dfc9ff11b5 0x282446d45f9941e 0xcc619888da8ccf 0x236a372cafb11b5)) (q (w 0x33dc46d4705976e 0x1bce37988da8e0f 0x236a386caa511b5 0x394446d470f960e) (w 0x1ce671188da8e23 0x236a3a9cadd11b5 0xb14508475b964a 0x1ed616288ca8f2b))) (q (q (w 0x236a276c4ed11b5 0x1d446d470b8e16 0x4c609888da80eb 0x236a3eec7dd11b5) (w 0x59446d406780ce 0x133e16284ce82cb 0x25ba2d3c5a711b5 0xb142db47eb858a)) (q (w 0x1fc654888da8b6f 0x236a3facb9711b5 0x2d2c46d47f7970a 0x200e1628c908ff3) (w 0x236a404ca0311b5 0x2b3c46d481192b6 0x20ae6ee88da902b 0x21a41dccd311b5)))) (q (q (q (w 0xb146e64087858a 0xc5e18b88da909f 0x236a0f4c2c503d1 0x8dc46d40bd817a) (w 0xb1620a88da846f 0x4ba20ac7110d15 0x3a22184c30d0612 0x3a2449c430d847e)) (q (w 0x8b61c1823f045a 0xe0e1b2823f001d 0xc36333830d0715 0x342388c8710a8a) (w 0xaec37b40d188ce 0x23c19442bb8cea 0x197c21d843d1b12 0xb9a194c3450d62))) (q (q (w 0xa9a33ac693193a 0x65c32c42a7863a 0x22c20cbc0810c22 0x42c40542418482) (w 0x37e401689d88217 0xc7675382bd0d12 0x2372349c34f11f9 0x7ea405c5910bbe)) (q (w 0x9ac4d541fb89ee 0xe6417648658e4e 0x27b412b8be490d3 0x1c7c4dd487f8d7e) (w 0xd1c1df8034911f 0x196c22d8db89157 0x1d22459c5910e86 0x352441b48c197f2))))) (q (q (q (q (w 0xa1c01b832b06e6 0x1e1462f828914de 0x1b1a195c6b904ae 0x137c17643739026) (w 0x299468385431272 0xbcc36340ef81de 0x13be277890f161a 0x374420b832f08a1)) (q (w 0xcea41bc3c1055e 0x2b0c2688ba309aa 0xd7412882050a12 0x155c43e8c39106a) (w 0x1f6c24b44d58cbe 0x80c1a98374892f 0x21f618f8e7a906b 0x3a1206ec3bd01b9))) (q (q (w 0xf6661c824f07b2 0xf823d3c7a71119 0x30c17c81570f52 0xfdc1cd825f00ee) (w 0x20ea03bc351068a 0x12c0a940c389ee 0x260c14c40ed81da 0x3a0abc6cd04da)) (q (w 0x8da12fc3e5126e 0x145460542378672 0x1e941fe81e48533 0x2b6a0e5c1cb03cb) (w 0x95c2fa42f99d4e 0x31543ae43e192d2 0x297c109820318a2 0x19e078806687cb)))) (q (q (q (w 0x128a2fac3631675 0x1b5c208475d8c5a 0xf2c4dc88b68f53 0x3954497488d885e) (w 0x15f46bf48cb9162 0x1ec4f848db8b3a 0x7c466f48dd80ba 0x7f20f8c16507a2)) (q (w 0x29b20fec26f056e 0x71c0a9814d00a2 0x23d60e78b8e87a3 0x26b247dc5e70a81) (w 0x1e6412f48ff80a2 0x24ae11589fa84bf 0x1cf406f851919d9 0x28d458d473d88e6))) (q (q (w 0x24c6101824f13e6 0x53249ace891bf5 0x9c47e493796b2 0x157671c855c927b) (w 0x1e6424680470965 0x166c02b86d71602 0x12ce6078942808f 0x357a4a5cf010711)) (q (w 0x44c0a7494f94c2 0x3844745894692a3 0x1b34352494781e2 0x256e3b6877704d6) (w 0x256a4b7c3451965 0x2d3c47e495b8e4e 0x1d644ba87be92fb 0x2460488e390e32)))))) (q (q (q (q (q (w 0x4ac04887b716f9 0x2a3446440918326 0x19fa1f8c3f10327 0x257a3dfc6610df6) (w 0x1b6438f495f83b6 0x19042d1874b0e9e 0x260e1268b4292eb 0x35c24c2c21117fd)) (q (w 0x28ba4c5c1c70b32 0x1be44fc421d843a 0x266e30589a2932b 0x7124d1c7270e8d) (w 0xae437b41c58c0e 0x26b6120890c9357 0xddc06385e7137d 0x225e20688969377))) (q (q (w 0x1c924e2c5e514ed 0x1e9428d47258f0a 0x151228dc76b0eea 0x337448849c98b8a) (w 0x9d425a865b00b2 0x15f43ed848d0b2e 0x178432b405989f6 0x15f6641892e84eb)) (q (w 0x24bc488cc8311f9 0x276669486f6939f 0x230618388c11d85 0xf3c3b3899b0745) (w 0x173c06247678626 0x1e6c6638a59023a 0x164429e848f0ece 0x20430586550b3e)))) (q (q (q (w 0x177c23685010e76 0x1c7c6658ee10a2e 0x11ec6b4866b0e4e 0x12e208ec7db1416) (w 0x173c2e480c50a7a 0x20aa236c11f0a2a 0x12a43a4440b8816 0x14f63ed88da8973)) (q (w 0x1c9e337823113f9 0x240a27fc4ff1c15 0xee43ed82d91806 0x165c30386588ecf) (w 0x16f62de84f091b7 0xe2a4cdc7db18e5 0x177c2a049ed8ee6 0xc324f7c5170b3e))) (q (q (w 0xc324f8c54119e2 0xc143a2430d8ef2 0x92e12586f2860b 0x2c824fdc7db193d) (w 0x1dcc58842398472 0x250c3eb820893fb 0xd1c3ed895e8413 0x280e306894293ff)) (q (w 0x18d409b84e916d9 0x123450085ef01f6 0x164c28a86cb18d2 0x4043ba89c49403) (w 0x11cc3688a69098a 0x128a456c8ad0b3a 0x1f544a149c58d6e 0x13242668682940f))))) (q (q (q (q (w 0x4dc0558e30899b 0xe2a504c0431b3e 0x282e0ff82851a9e 0x2c34146803d0b79) (w 0x36dc65385bc941f 0x283c0ff838b018e 0x61c4e84a0f8b1a 0xcf436680bc830f)) (q (w 0xdf4499837493a3 0x20f641e894286fb 0xb9a440c3211101 0x1dfc7904933931a) (w 0x141c25785529423 0x43452d8157062e 0x22c41a2838f0786 0xfdc194807682af))) (q (q (w 0x20e4414815711fa 0x82c0308007102e 0x23240ff83eb0006 0x222c1e1829280ef) (w 0x7840f18ae711fa 0x1dc49d82230da6 0x24546ce88c9067a 0x297c1a880031162)) (q (w 0x15fc3e08d25103e 0x250c1a28b1d018e 0x23ac49283eb0996 0x34946e5837480ef) (w 0x1c7c352415786b2 0x402111c6c50cda 0x2841e941018982 0x1312050c3b906c2)))) (q (q (q (w 0xbbc63682938bbe 0x24bc30689450faa 0x159c2c7857b1236 0xca60f2894285df) (w 0x4ee48d813b12c5 0x13ec5de8a47032d 0x1f54088813b0b3a 0x110c041808b026e)) (q (w 0x23f43708d350f2e 0xfd41fb83f904ba 0x1f8c148880d104a 0xf9452f81bf0416) (w 0x31c06780c918aa 0x179c1f5842f06ee 0xc492832905de 0x1eac4da411186a2))) (q (q (w 0x131c37184c50936 0x15342a585dd0f4e 0xd0404281370bde 0x1e5c049808b1026) (w 0x21cc43c88911b16 0x82c03088fd1a6a 0x207c1a88a5f07ee 0xfd440d87b10006)) (q (w 0x6d4221843d05ea 0xd141f58015019e 0x206404040618b1a 0x34d43cb80831026) (w 0x297c1fb820b11fa 0x10f417a83f5103e 0x5406781b50886 0x1eb4024858d07d6)))))))) (q (q (q (q (q (q (q (w 0x44403085170bc6 0x24ec1948003124a 0x484307855e802b 0x98400a40498f3a) (w 0x1634456891a802b 0x5400189250b1e 0x216304894280c3 0xd4452f81ff13c9)) (q (w 0x24bc242849f08b6 0x18475383eb19c6 0x246c021890b0bce 0x249400a88ad0922) (w 0x33c05f41118006 0x250c49782f90222 0x2c740f289bb03fe 0x22b448d835114be))) (q (q (w 0x206c00189250cf2 0x271205fc3eb002a 0x24c045891b08b6 0x257417c81310fba) (w 0x207c1f281ff1192 0xbd4001892514be 0x6d42218015087a 0x98403080bf07d6)) (q (w 0x18617d8bd8802b 0x123a045c0df12a1 0x24e0868bb10a92 0xe4a05fc6990e79) (w 0x3362088c57b020e 0x4c63b586390c7a 0xc1a09dc4cb1249 0x13c4924197851e)))) (q (q (q (w 0x7962c7891a809f 0x5a212ec3611769 0xd9c0fc41698f3a 0x9863cd8d2a83f3) (w 0xb12147c3c10891 0x19b420542919d4e 0xbbe0138d76858b 0x169a17dce891b85)) (q (w 0x161430e4307867a 0xd063628a9e8653 0x28aa1acc5a309f9 0xd1c47643938f22) (w 0x156369805487cb 0xbc21fcc66b0811 0xf2407642f1877e 0x7f611781fc81db))) (q (q (w 0x251a1a4c3490f51 0x1b3c63a44098b42 0x11262c78ab68817 0xa921cac7570729) (w 0x1de446242a58da6 0x1ae03588b8895f 0x28ca052c3c10149 0x8bc20a44cb8a12)) (q (w 0xb762d182dc882b 0xf4227ec66b0a21 0x1e4408543d18786 0x14465e4899a8217) (w 0x34022a5c78b1821 0x24c14b45858f1a 0x163e17b86ea852f 0x35ea0c0c1830301))))) (q (q (q (q (w 0x2404541838fb6 0x16062c086488117 0x1ee22d3c4131311 0xda423645e38efe) (w 0x4463c8811088db 0x34b2304c0151101 0x1e34059460d8f1a 0x183e32189748167)) (q (w 0x234a30ec7910cc9 0x21c17c463d8d86 0xb1e5e582c6810f 0x28221aec35d07b1) (w 0x164c4d243d98b16 0x190e3cb89428b17 0x250a324c7ab1285 0x1e4c4a146658f5a))) (q (q (w 0x1b3e3eb89428d33 0x250a370c7c71285 0x1ca44a146e38e42 0x106e20d89428dd7) (w 0x250a390c72d1285 0x184c4a146198c32 0x108e21189428c27 0x250a210c4211285)) (q (w 0x107c4a1441d883a 0x1ca63958942883f 0x250a395c7d91285 0x1f3c4a146118c22) (w 0x1cf63e589428e5b 0x250a3abc7cd1285 0x1f4c4a1478b8f92 0x188e3d886228f1b)))) (q (q (q (w 0x1882397c7b10e5d 0x1ec430d46218f62 0x187e3d8861e8c37 0x10b23c8c7b10f5d) (w 0x1ec4312442d8f62 0x1e4e37580808c4b 0x144e38985131079 0x9d21d2ca6b0749)) (q (w 0x70c040427583a6 0x3962051c6550146 0x280c2474797849a 0x19c4394878b0d5a) (w 0x13407381528f4f 0x39e0d1861e809b 0x745f445618ac2 0x760ad89b30072))) (q (q (w 0xe607585e70a8d 0x27720adcd3b13b9 0x15e424f45df8bbe 0x3ac4bb47a9890a) (w 0x167c07588fa8f57 0x1ebe26f817a8f5b 0x3ac01c85e71b06 0x1b2c6b747b18b3e)) (q (w 0x1f06034817a8f73 0x1f1e2f780fb00e5 0x28c20bbc06902ed 0x16443028a030b16) (w 0x30f43de47c98a2a 0x1f0a1f4c7a507d2 0x10423dec3bf068e 0x295442a44118d96)))))) (q (q (q (q (q (w 0x26428142ff85fe 0xbb46d3815e8133 0x73422c47c382e6 0x39c63447cb8796) (w 0x19cc0fb40e78532 0x12b46d684b483ef 0x3a8c3d08c12895b 0xcdc4d144b58c6a)) (q (w 0x66e0d1819a8f9b 0x68e22f82111585 0xd8c0fb85350715 0x23f43be8e628a6b) (w 0x9dc26285350bda 0xfd420e85c11d86 0x1a64126873d0f16 0x13123bec83d0d9e))) (q (q (w 0x1df43e7c6650c92 0x396454e87ee8efb 0xa1c10888f9115e 0x2de41c283c71192) (w 0xd8c39686190632 0x65c5ea817d083e 0x1df426c826514c2 0x1b3c12686af0d8a)) (q (w 0x13943a24197907a 0x1864262848f09ea 0x1cb435186650c92 0x2f5420f86730e7a) (w 0x20f4367869914c2 0x9dc29a85ec8efb 0x10742e086391d86 0x1d343e7873d0f16)))) (q (q (q (w 0x20f40cb877d09b2 0x186a0cbc6990d9e 0x19cc31c85ed17ae 0x265c2f644d986c6) (w 0x246c2c18dfe8a6b 0x5cc28280c71276 0x11540d0819d1462 0x2040388bd7124a)) (q (w 0x191c2808641091e 0xe6426c853509f6 0x7bc26286a30e06 0x2c339827106c6) (w 0x6763a68747032e 0x7be2f6864708a9 0x140c07389490c6d 0x11440d48647078e))) (q (q (w 0x7bc27485d508aa 0x9dc03e83110e9a 0x34ec0cec197033a 0x276c2b3863683df) (w 0x8fc3bd8eab0d42 0x7340b7812f06fe 0x175422a84510352 0x1fe42e1874d09d2)) (q (w 0x684039857c825f 0x3a039c311085a 0x19ac2dd83f90a3e 0x1154097816d0b6e) (w 0x1d1c0cb8d2900e6 0x1ce47e85c30b82 0x140c03e81f704ed 0x6742e1874d00e6))))) (q (q (q (q (w 0x157c67d407383de 0x10b413b81a10ce6 0x191c32084550622 0x17042e1807309f6) (w 0x1ce3a68197033a 0x4be27285e10989 0x1f403d842d13f5 0x5be46b892e82db)) (q (w 0xee40cbc8fd1162 0x361c1c6419d878e 0x65c0d282dd01d2 0x11641a3833714c2) (w 0x240c3b387db03aa 0x106c3ab4197833a 0x12cc26241a18c86 0x172a0f7ca070f9e))) (q (q (w 0x1e2c39e8639034a 0x49a13bc6cd0d32 0x49e0a981490b32 0x1b5c27d87db136d) (w 0x107c20e80808623 0x13660ea845886ff 0x332c28085a90cb1 0x1e2c20e837f0c0a)) (q (w 0xdfa29ac7db0e5a 0xc5439782a700a2 0x232409588fc80a3 0x16a6376812e8afb) (w 0xb5e46482d71275 0x13622dbcbd500e5 0x17063ed83c5068e 0x172e3ed874109b1)))) (q (q (q (w 0x246a30dc703025d 0x1a86464893b17a6 0x172c3a682650c36 0x179c49285a90df2) (w 0x9922e5c5c10fb6 0x179c49285c10d42 0x1a6439e47418df2 0x1e6403986a48fa7)) (q (w 0x1bc43778535032e 0x17042f384e507ce 0x18e42e583c70772 0x16a43ed87410e9a) (w 0x2aac2c188a680e7 0x13142418b568a6b 0x22c4464891b1546 0x11541bf819d0f32))) (q (q (w 0x140432080730732 0x1d043a684e90c8e 0x17043ed85a909ca 0x16da039c5cb078e) (w 0x13142e285c303ee 0x7bc0ce87990d4a 0xee403987030cd6 0x1f6c2d484e50b96)) (q (w 0x1df457740738b82 0xf9c3b381970d32 0x1d34132861b0a22 0x139427d83110d96) (w 0xe620cbc7db0b52 0x1b14366812f0d42 0x179c492819700e6 0xd8459940738df2))))))) (q (q (q (q (q (q (w 0x65e4b9893a825f 0x1be449d89730e71 0xf9e73488fc833b 0x64650186050321) (w 0x16a650186050f15 0x1af42c1845f1941 0x16de48d893b124a 0x186c2ea86f90bce)) (q (w 0x17162728e2c8b87 0x172e32184210e79 0x232230dca8311f9 0x1be436586d7032e) (w 0x10041cc85c50b86 0x19642ce89ac8c83 0xe94308872d13d6 0x191e27d8a071192))) (q (q (w 0x191c2d185e70959 0x281c3a684e50926 0x2322323c5c309f6 0x9de503864704ee) (w 0xbae1cc82eb1275 0x93417586bf1275 0xc6437786990d4a 0x170c27d8a070e9a)) (q (w 0x1bc437c8277032e 0x184439641978732 0x65c1a58a6106fe 0x281c20086410e9a) (w 0x17842e285c309f6 0x65c3e785a8832f 0x17845af8a0709ca 0x1cc55688ea832f)))) (q (q (q (w 0x1afc37c897310a6 0x170c18888c90422 0x24ec27284c50dda 0x24942f087391c5e) (w 0x35e449740738bce 0x25cc3658511095a 0x9de492893b09f6 0x15b44978a5d0a21)) (q (w 0x168c32c85ef04ee 0x75449280731162 0xc4446482110bce 0x65c3bf86f90fb6) (w 0x1bb4717893b0e72 0x13ec27285e1098a 0x179c02740738b86 0x17847178073121a))) (q (q (w 0x19143a44073832e 0xc2a13bc0730e8e 0x24bc2d486650c92 0x160c22f82eb959a) (w 0x175450387b91236 0xc2e2f3892500e6 0x1424285821d16d1 0x160c22f852b0a62)) (q (w 0x1ee448d85b70d7a 0xc2c027890d0fb6 0x249433c80730baa 0x1c7c24c421d8bce) (w 0x2d54256421d843a 0x100654788ea8617 0x13c48684ad8ece 0x19e438986e30afa))))) (q (q (q (q (w 0xc8466d44e59192 0x2a022dbc21109f6 0x12b43a588fd0632 0x84429186b109ca) (w 0x2434256c7db1192 0x13ec32f86b10b6e 0x1962272c6d71192 0x13c0e78a071406)) (q (w 0x12b42dbc90d135a 0x19e436b84e50926 0x12b2272c52309f6 0xc2c24985b707ca) (w 0x87433c807309ca 0xc2e291849909f6 0x23ac256c76711f9 0x141c4648e490402))) (q (q (w 0x26b4458892f07ca 0xc2c2b385a30b2e 0x87403985d50a46 0x13962f389248617) (w 0x261427245b78616 0x16dc10e88c91236 0xfac4e688ea89cb 0x1eb22dbc04f0276)) (q (w 0x16de2db8af30ef2 0xfd4201825d11f9 0x1a522e2c43d04bb 0x10bc0b287770eda) (w 0x2fec1f685e18e2e 0x232407b89550792 0x150420585468c83 0x22c40da859d0bce)))) (q (q (q (w 0x19042e281a9021e 0x1af4464891b01ee 0x13c35786b10d7e 0x146416f440b9276) (w 0xb0216fc0f70ef2 0x17bc0d4859d0bce 0xff4508843d12f6 0x6a43b442c19162)) (q (w 0x1684113810f00d6 0x9f41b682c10252 0x25544f08cde80d7 0x28442c98e5c821f) (w 0x1dfc21781651196 0x1d407b84ed11fa 0x23ea03ac7630862 0x6d407b82df0b3a))) (q (q (w 0x1d432042c19162 0xb04220827d0dae 0x43c1e48bfb0806 0x9f449d804f00d6) (w 0x198c585839c80d7 0x1a0c33f885308c6 0x1d6167832505a6 0xf2436680f70bc1)) (q (w 0xb0613e810f17f6 0x1c944ae86970329 0x232c62c8bc10d82 0x22c42d380750582) (w 0x10f408783c917f6 0x1d648d877f04fa 0x3dc16f87af0a89 0x22c44bd82c18bce)))))) (q (q (q (q (q (w 0x1ac03a84370352 0xb7e027893b0816 0x89e11386770219 0x96437382cb0569) (w 0x2f0416886c11896 0x1fb43fe8827105e 0x89c47e85a70a96 0x1d421b808f05be)) (q (w 0x102c13e893b009e 0x1d6035891b0efe 0x10d404a84ed11f9 0x1d4218840304ba) (w 0x1d6035891b1276 0x23e13e8bfb021d 0xf2445881b50581 0x100c220810f0352))) (q (q (w 0x13c0358075011e 0x165428a889680d7 0x23f403acc83125e 0x2c5a04ac04f1d1e) (w 0x43e04a804f0bce 0x2bc2113c54b0ac5 0x4242a68543120e 0x29145e0851b0bfe)) (q (w 0x123c2bb88411422 0x23f4201810f125e 0x2542cf85b7077a 0x232449d804f01e2) (w 0x12543bf840b00d6 0x17f426382fe812b 0x116c23f890f13ee 0x15140ff823f125e)))) (q (q (q (w 0x179c63f830d137e 0x1e9450887bb01ee 0x1254027842f07fa 0x254458804317be) (w 0x1dfc20588c91276 0x17ec783410980d6 0x15240f8838f07b2 0x24e471385ab06ca)) (q (w 0x33f418f830d18fe 0x4240da83fd189a 0x22c40218bdf01ee 0x13c2178495012a) (w 0x1dfc03588c91276 0x164c1d48a00812b 0x12d451141098b1a 0x43e3bf8c330bee))) (q (q (w 0x31c22d8d151669 0x282c3ce810913ee 0x3e443f899f11fa 0x24bc2c985151402) (w 0x246c6268cfd021e 0x26a207cc1b50b1a 0x1fec402885f0f6e 0x42620384050efe)) (q (w 0xc9c0558a29057d 0x197c0848ca71c6e 0x163448d877f1402 0x24bc2018407036a) (w 0x283c19385bc8213 0x4242fb86351d46 0x101c20188fd06c2 0x16340da80f9080a))))) (q (q (q (q (w 0x1a0436f870081f3 0x27c2084c1390d06 0xc84087c0f70bce 0x188a09cc59d1192) (w 0x56c3298175033e 0x11040d480f70bce 0x167427d83fd0272 0x152448d88c901f2)) (q (w 0x179c58c41399162 0x3e409c892f01ee 0x232449d804f1162 0x25448d840b00d6) (w 0x4e62d0810e81f3 0x94c2208a57044d 0x16dc1de88fd0806 0xc84108828d050e))) (q (q (w 0x39a09cc1290272 0x23f4641892f1cd2 0x3c42d0815b1ce2 0x25448d80f90272) (w 0x24ec205806b1192 0x1ebc01c406b809e 0x3e60e588ea812b 0x3e209cc7611c11)) (q (w 0x1c642e9406b80d6 0x72e32f8afd0b0a 0x310c69a86691a09 0x17c40c583750416) (w 0x22c440d81cb06a2 0x1ac486838f004e 0x24ec32f8e0904fa 0x38640bd41cb868a)))) (q (q (q (w 0x7c62f3859103aa 0xdd2113cc8313fd 0xd3c4b4898f0e7e 0xd1449d81cb11fa) (w 0x204012829e8397 0x14542ca81bb0372 0x24ba012c3390796 0x31c0ff8025044e)) (q (w 0xd3c4b4898f06ea 0x1ac486802711fa 0x1c39b40259276 0x289410584131636) (w 0xd3c5a78aff020e 0xda423541bb9036 0xfd449083ad089e 0x9b41df8339015a))) (q (q (w 0xd441bb83751cc2 0x243449781bb11fa 0xd1449d827d00d6 0x24940e580251162) (w 0x62c69a41bb892a 0x7c40ca83450be2 0x1ac4868377018e 0x82c4b088510916)) (q (w 0x249401288b11036 0x152449d821f092a 0xd441ba81cb0376 0x62e39f88fc804b) (w 0x36141b880270436 0x293422f8e831162 0x24ec035890d004a 0xf2c61a4025868a))))))))) (q (q (q (q (q (q (q (q (w 0x2b20cac91b121a 0x320c24340ad87ea 0x9ac47e865f0d3a 0x93448d8c9919d2) (w 0x10645bb88fc8377 0x6ec0e0844f07ea 0xd1436b82a1049a 0x86c19c81ff1236)) (q (w 0x754056844e8377 0xd141bb83390376 0xefc0c540ad8436 0x22c474b8851015a) (w 0x7fc1a28377032a 0x243410d83390416 0x24f445840ad86a2 0xdd42b48a7d069e))) (q (q (w 0x1ac4868025015a 0x378c4d040259276 0x532056c8b1125e 0x25c575413d827a) (w 0x36c1b4814902f6 0xe3204bc9e70782 0x13042f6418b9c4e 0xf04132844e832b)) (q (w 0x1cf20e5c1cd16a6 0x2642113c83d0d9e 0x9c464834d07de 0x72c575836111d6) (w 0x23ac0788c888397 0x94e01388c9151e 0x9761a586cf08ad 0xa7e35185a9091d)))) (q (q (q (w 0xafe46583f71219 0x126a160c01511d5 0x6a40bd42cb890e 0x1be4565895a85a3) (w 0xcf41b182ed0de6 0xb7e21783ed18fe 0xb4417fc4810879 0x375c26f845b05be)) (q (w 0x337c720887108ea 0x4a41b18365001e 0xb041b08003124a 0xd940078e411276) (w 0xd8c001892519be 0x1af448d42d18582 0x11d472082d11276 0xd940078cdf10e2))) (q (q (w 0xc49282c106c6 0x24940da85e685a3 0xc6443442df8006 0x1204750844100da) (w 0xb441b082df0006 0xd8c1b2800f047e 0x133c17f43258582 0xb4416f8325085e)) (q (w 0x1d5a160c2c106c2 0x393c48d42d19406 0xa6649782990916 0x8144b0885100f2) (w 0xa6216fc8c90d7e 0xe5c12b8d4d1096 0xa2214cc10701f6 0x41c07f829905be))))) (q (q (q (q (w 0x1afc71b803d01f6 0x2a7458542df9192 0x21fc60542ff840a 0x24bc28a80fb1236) (w 0x33546ad4325820e 0x40c08382890c7a 0xbfa081c04301fe 0x1e141928103042e)) (q (w 0x43424042899192 0x4143c642ff9192 0x190c1e189fd075a 0x38244038968820b) (w 0x25e42a988eb0a1e 0x23f41cb82590f66 0x93424d8713020a 0xbfc3068afd090a))) (q (q (w 0x1ac46483f50252 0x197c2c480190cf2 0x337a082c6b10f02 0x190c1dd8063154e) (w 0x5447582330902 0x6408288b10482 0x19e403588c907ea 0x18e16089968033)) (q (w 0x4162cc861113a5 0x1e0c3c2810d11f9 0x68e36181a285ff 0xc963bb8c05133d) (w 0x1a641bf87cf044d 0x20ac2da8706869b 0x33fa1b8c66d045e 0x76c6b943978ae6)))) (q (q (q (w 0xeb60e786528753 0xeba1fbc7db0181 0x7745a043fd8842 0x114c1978cca83bb) (w 0x1b94691432f88a2 0xabe15781c103a2 0x28620d86430141 0x1d3471f85010699)) (q (w 0x1e145d44403907a 0x18603083e8880b 0x3a4a1f4c24f12c9 0x5ea205c03d1aaa) (w 0x1eba218c5eb00de 0x43c2f387110b3a 0x4ac41e443581ee 0x1f6c5e644378e26))) (q (q (w 0x1cb4308894e88d7 0x1b8432b44758d9e 0x116420f8a60890f 0x126e1e381cd08a6) (w 0x24dc4fa44b58d9e 0x3b52263c1db0b46 0x123c189409d813a 0x102e096840a8627)) (q (w 0x2b8a287c0850341 0x7ac506454b81a6 0x1fb458987e70352 0x2fac10982031772) (w 0x34c291858d0252 0x167c075809483d7 0xefc22740958bce 0x107c372454d8672)))))) (q (q (q (q (q (w 0x158e22c84530aa7 0x164e1fa88ff06fd 0xd1c366872b0805 0x121460d8d0c8807) (w 0x2e422d3c10715fe 0x360c04a45b59406 0x75420d8b388b6f 0x184416e45bd8e56)) (q (w 0x171671f834c85bb 0x174e36786cb0822 0x19540a58a03177d 0x178633284b28297) (w 0x8822e5c6e30b95 0x198c5f987e11046 0x1a0c33e8c5b0036 0x160c22f86bd1b32))) (q (q (w 0x1314371883a8037 0x1844042842700e6 0x88627d86590cb6 0x16da2f6c5a3140e) (w 0x16de2f381cf140e 0x17c610a86bf1d29 0x23aa0dfc1bf1219 0xbaa087c59f021e)) (q (w 0xef40a542eb8baa 0xb3441f45fd82a6 0xa1c65d880f105a 0x16c4443888315d2) (w 0x1ab46338701049a 0x1d843ac86610cc6 0x2e8426986810cba 0x24bc2478783159a)))) (q (q (q (w 0x1b402e85fd0b32 0xbac0bd817500d2 0x2ffc5618699107a 0x281c35f81cf0252) (w 0x246c2c1845f01d2 0x9343d384c480bb 0xe6c03786990966 0x12040bd8ad706ae)) (q (w 0x23f43c2843705d6 0x7fc4f6838d077a 0x246c22f858300ba 0x3a4503893b039e) (w 0x1742d1822080bb 0x43c4928a0711d6 0x23240e7890d037e 0x123c56384c480bb))) (q (q (w 0x195464a8a03010a 0x1ab2087c699140e 0x123c143824d1442 0x1a6441e810f0b32) (w 0x246c4c2845f043a 0x196a087c2110d7e 0x43c2d184fb0616 0x1ec4492410f940e)) (q (w 0x281c4868321021e 0x232402e81cf1276 0x43e210872c80bb 0x20ea0dfc5231359) (w 0x74c1c184e70f26 0x31fc2ce864d0386 0x27c421a830d0cce 0x70e50385e701ee))))) (q (q (q (q (w 0x70c47580151161 0x17448681bf124a 0x27dc2528b62837f 0x116c769876b0bde) (w 0x177c2a385410ca2 0x246c126859d09f6 0x1e0c2bd8e6b050e 0x23ac07b89bf125e)) (q (w 0xc49285e7140e 0x243419088b1002a 0x24ec0df82110d7e 0x35fa02ec8c900ba) (w 0x1fc16e41bf8b46 0x70e3b885a880ff 0x74e32486e30b51 0x1942087c6eb021d))) (q (q (w 0x8760cb8739010a 0x1ce426281190185 0x16a43b886650abe 0x74c2cc8a030c0a) (w 0x4662f282928187 0x185a110c6e70e39 0xa4e02185791512 0xb3607489b90719)) (q (w 0x16a216ec83d0fe9 0x262c1c486eb0ee6 0x19ec606430b940e 0x41c1fa824d0e5a) (w 0xd141a78aff080a 0xff613483fc880b 0x252252c26d1819 0x1fc1d244e7839e)))) (q (q (q (w 0xff21d2c4fb107a 0x178439c43fd8c86 0x15b428980b30fea 0x15e60e785ec8167) (w 0x15e448d86bd0165 0x2ce4bc88eb07d6 0x168c27d821d0e35 0x2cc497421d867a)) (q (w 0x249400188b1124a 0x76465e40b3940e 0x204248810483b3 0x30c0ec86eb107a) (w 0x281c2cc8a03043a 0x24ec02e890d0166 0x30e1f588e88167 0x249400180b31161))) (q (q (w 0x1b343a640b3921a 0x281c1d24105907a 0x23ac3da84a683b3 0x1ddc463421d91fa) (w 0x144c36686a30cba 0x117c247809b0d32 0xe9649784950d7a 0x3a41d288f51235)) (q (w 0x12921d2c21d0792 0x12545ff8513091e 0x1fc2498b8c894b 0x129448d8057052a) (w 0x24bc475821b140e 0x2dc53c44a58786 0x123c04d826d1862 0x26e1e1849508be))))))) (q (q (q (q (q (q (w 0x4fc6c7832d001d 0x246c2d1805701da 0xd841fe81c70136 0xe9432183c3094a) (w 0x24ec486805d125e 0x255c074830a8137 0x280c5b3821d0792 0x152408686050b32)) (q (w 0x243402e893b0136 0xc45880b3124a 0x259204dc90d124a 0x3dc0b240b384b2) (w 0x22c42db809a816f 0x3dc4df82be81db 0x4a400a88eb0bce 0x4fe486809b01da))) (q (q (w 0x23aa0b2c4ed016d 0x3b400a813f011e 0x17604d890d00ba 0x52a047c2651711) (w 0xe432d81750952 0x1cac2cf80eb012a 0x2562f3805d03aa 0xf3c3f8855308b1)) (q (w 0x75421a872b012a 0x274093409580ba 0x131c22987eb1b0e 0x3a41e3838d09b2) (w 0x1f7c051409b83aa 0x5ec0bb80db0286 0x1074372845900d2 0x754395841f06fe)))) (q (q (q (w 0x3b62f28c94813b 0x1cac0ed83c70ac5 0x14c72b8acc824f 0x18e449780a70ada) (w 0xbaa029c5d51406 0x117c2c18bff0e52 0x126402983591236 0xdfc04e86e500d2)) (q (w 0x14e0ed872b083e 0x13140a184dd02f5 0x126433286550cae 0x4ac34c87290eae) (w 0x1b94308872d0e26 0x24940298455065e 0x76c1c7872b012a 0x17409388eb042a))) (q (q (w 0x1cf2029c93b1192 0x25634c86490e52 0x2dba029c0531161 0x24ec04d88eb109e) (w 0x174464838f0e56 0x23f2029c0531162 0xf0447e409b8836 0x174395809b065e)) (q (w 0x106c1328bcc8137 0x174395809b1146 0xd9c715409b80a6 0x27608b828f04f2) (w 0x11d4308873b0cad 0xf0422b84e5129e 0x22c447e81db0836 0x1cac49d80530136))))) (q (q (q (q (w 0x31ec0f2405380ba 0x1b945e6409b8ace 0x348208bc41b0c22 0xfd45e6412781ee) (w 0x15ec083894d027f 0x184450186e5125e 0x50e47e872b0bde 0x34407d87c91249)) (q (w 0x24bc40e839d042e 0x20c04d835715fe 0x1afc39583f506fe 0x10dc39640838f0a) (w 0x23f40a180838106 0x232449d805d0e56 0x1cac08b809b80a6 0x3ad4218411780ba))) (q (q (w 0xd44556892503aa 0x6843328649098a 0x2844758215022e 0x24ec02e872b0136) (w 0x50204dc0531192 0x25c434080af1bce 0x93c12b875f0a1a 0xe4c08885550aa2)) (q (w 0x15ec6388211020e 0x2492057c6bf0f06 0x18fc528800905f6 0x115c13780fb024a) (w 0xee41e983b10746 0x298454788eb06c2 0x23f4321841b09ca 0x24bc2bd8783015e)))) (q (q (q (w 0x1cac2f786111406 0x232449d812900ba 0x23f2088c09b00a6 0x20e464872b0106) (w 0x139437584f70fa1 0x1cb43328649098a 0x444041841b0342 0x1cac49d80530136)) (q (w 0x28740bd405380ba 0x2f32041c06902ee 0x131204dc3470e56 0x280c0e9825b04ea) (w 0x2bfc053892f053a 0x22c439580690a02 0xf14475834f0796 0x111c1bf83f500a6))) (q (q (w 0x24ec730805d088a 0x17402983c511d6 0x45e19c8bcc8223 0x26a0a0c60505a1) (w 0x23f402e80530222 0x1cac0ee837e8137 0x44604d805d00a6 0x26c088872b1a05)) (q (w 0x14c2de805d00a6 0x1c843e9405380ba 0x26e03b890c80bb 0x2ac6ca411180a6) (w 0x1102055c45f02c6 0x50e13f82810eba 0x198401d89170945 0x50c5d086810156)))))) (q (q (q (q (q (w 0x175c35f857f08be 0x19cc1fd40ab8bb2 0x1b2c3528aef098a 0x1bc03680ab1236) (w 0x35c2ea817b02ea 0x3a41ce8699049a 0xd5c56b8ae9153a 0x23f421b87850902)) (q (w 0x23f427c893b00a6 0x24344648925135a 0x1a444e41118222 0x3744c18c308287) (w 0xe841de81ff1c4e 0x3761de86bf0c86 0x374190821110b1 0x1afc1b089ad077a))) (q (q (w 0x190c029893b00ee 0x3764648111121a 0x1974497855705c5 0x1b2c35386a5091a) (w 0x93406b80ab1236 0x2a74193839d0d32 0x11041ab8ad715d2 0x1afc0d484370902)) (q (w 0x24942bf88fd0f0a 0x24ec029890d0a4e 0x14a055c0dd0352 0x3a344d640d780ee) (w 0x2324055890d01ae 0x197c34c877a8157 0x14e401940d78cba 0xce0a2814702f6)))) (q (q (q (w 0x20440a2843108fd 0x1684186854515e6 0xe8206ec0f113e2 0x3740bd8383028a) (w 0x27c42a285a109be 0x37640a80f1061a 0xfac10a86bf1251 0x446291893b11d6)) (q (w 0x23c407786190661 0x341c019848f0e72 0x267c713806d1012 0x9343bd86ad06ca) (w 0x2ba434c87290ce2 0x3764324848100f2 0x3c406e830d1a76 0x23f427c88fd0f0a))) (q (q (w 0x22c408880f11ce2 0xce464890d0156 0x1afc0218103026d 0x116c75087108157) (w 0xc3465786830c92 0x37bc1cf40dd81ee 0x2042ea80690e22 0xf640ac842118de)) (q (w 0x3ec2a48959076e 0xc6418f824d0b56 0x2c34487822d026e 0xb0409484950086) (w 0x190c1c780f7036a 0x14c2c6823f03fe 0x2124435810881df 0x1334278886310c2))))) (q (q (q (q (w 0x16340da80030c6e 0x1f3c06b41038d7e 0x1c4422d846f0d02 0x3bc48d81030baa) (w 0x1be47138387061a 0xe2c0ff805301ba 0x23ac35f80f70582 0x248c49d8003002a)) (q (w 0x2dc1c586bf03fe 0x26b407b82c11276 0x243400a88eb0252 0x243402981b50a4e) (w 0x2a2448740338066 0xcc46440b78086 0x35e302873c8067 0xa8a023c0471209))) (q (q (w 0x2a4496824d1e3a 0x37634c883d178a 0x2434029897900ed 0x201a077c0331162) (w 0x7fc10f820b01ba 0xbfc36683771186 0xd3c1f585231162 0x24b402b8d9081bb)) (q (w 0x82c00c88071236 0x25a406181ff043e 0x23ac1f580dd1186 0x22c417f827d12f2) (w 0x7ca06ec33d0a46 0x20f4158826d13a2 0x4342a483c30c86 0x6dc0d7895c8207)))) (q (q (q (w 0x161421e843b05ee 0xc5a00cc65f0032 0x6448d856903fe 0x23ac1f581030d62) (w 0x23f41e1810d00ce 0x22c4077852301ba 0xcc13e80531276 0x5944754019921a)) (q (w 0x5400182c1124a 0xcc48680190252 0x19e2328ca08033 0x9640f683d50735) (w 0x37632f834f0416 0x3be233821f13ed 0x6a018c03110e1 0x117c2658ca10bb2))) (q (q (w 0x11c480401b8afe 0x2cf473b88ea808f 0xcc49d8019121a 0x42622d88b48207) (w 0x23ac07b8ad30565 0x40c4588241002a 0xcc13e8053121a 0x290c15340198032)) (q (w 0x1b3c36b84570067 0xf2c01381cd068e 0x272081c01900ae 0x44622b8a61066e) (w 0xdd4169861b1191 0x23ac349821b14ba 0xf0408841459276 0x1b3c0a286430836)))))))) (q (q (q (q (q (q (w 0x40e00c8103039a 0x374412e809d0101 0x2761e0841b0c86 0x40e08184b50031) (w 0x2322088c33708ad 0x1b3c06041458412 0x27dc53f88fd0183 0x24ec0a282111236)) (q (w 0xb32081c1030032 0x39844754145885e 0x7441bf41479276 0xd1c49f84510297) (w 0x52c22c4163878a 0x32043c7414b88a2 0x18c4396416586ae 0xd243a6837f09d2))) (q (q (w 0x5de1a386cf0dae 0x23220d0c7e702c9 0x6be00c86cf02c6 0x31642c741b7828e) (w 0x22c44b982870df6 0x4ac10887810d62 0x1b3c05088fd04ae 0x24ec0818147036e)) (q (w 0x1dcc57541038032 0x74453085c483bb 0x7b641e86cf0382 0x107c53085d31235) (w 0x7ce41e8699044e 0x232448d83470ba5 0x254c2e94209907a 0x1a64350821b8d96)))) (q (q (q (w 0x24ec35f821104fa 0x6dc081883d0032 0x1d1427a834c843b 0x20f436786cb09fe) (w 0x6425a8146845b 0x8b42c0891a847f 0x844029821d0df2 0x6411f88b11276)) (q (w 0x86a10ec1b70206 0x86e41e86bf0d32 0x2074127cb730155 0x39ac23183190646) (w 0x28447e878505ae 0x214c367827d028e 0x86c48d858d0d7e 0x6dc108823f1162))) (q (q (w 0x40c00c893b00a6 0xa24127839c8437 0xd5c73583190646 0x9f405088fd0f0a) (w 0x246c2c686bf0422 0x249410d86f9045a 0x1b3c11f88b1043a 0x51c081801900a6)) (q (w 0x2a5a081c93b036e 0x5240bd81730b8e 0xd8c12480230052 0x7340748387071a) (w 0x1a43e14023878e 0x6420f837f0dca 0xce43e540298206 0x20f413285d2836f))))) (q (q (q (q (w 0x23f448d81510437 0x85441b86bf0ade 0x54609481b71192 0x13143f882b91ae9) (w 0xb94034806f06fe 0xdfa037c73905da 0x24ba10ec3f51a3e 0x20408386eb01ae)) (q (w 0x6a40e081d10266 0x1bc332821d0fe2 0x34c55681ff043e 0x23f41a789251162) (w 0x265416e40d791d6 0x52c1df80d70412 0x24942bf88c90672 0x32a206bc8eb1162))) (q (q (w 0x22c406b8133842a 0x1b3c49288eb02a2 0x40c00c80531276 0x1c142c988fc81af) (w 0x5460e680270796 0x5ec69d87390051 0x99422a837f00d2 0x23ac0758151039a)) (q (w 0xa600c810301ae 0x1a6433887290d49 0x64367802882a3 0x3c15b870c8053) (w 0x5ae07a80e302d6 0x175433e85171a5d 0x27a40bb86f90e72 0x1ce414d4177885e)))) (q (q (q (w 0x1014497861300de 0x1cb40bb891b0922 0x5ac0d4858d0dd6 0x1fc40e881c10102) (w 0x23f41a78a25043a 0x1ac4458814b077e 0x1be47583390cbe 0x140c69d80830f15)) (q (w 0x136c39c81ed0f9e 0x41416e86cd092a 0x232419c8209107a 0x14c49d806f0d32) (w 0x40c06b88c90052 0x323458d406f8032 0x3a041cb0b026a 0x1b40ae87e303c2))) (q (q (w 0x5ec0ba87fd098a 0x6a40d981ad0862 0x1b3c03741059bb2 0x1aec195406f8032) (w 0x5ae1c7827d0afa 0xd0c0be8a9d0815 0xd140a583190dca 0x2c246a983cf0d9e)) (q (w 0x366c35f827d071e 0x23aa0bbc8eb1162 0x4b4725417d86a2 0x5f451283791b26) (w 0x23ac4588d9b042a 0xd4c01b8d92825b 0x8820bec379026a 0xa1c34d8e8505ee)))))) (q (q (q (q (q (w 0x364c422825110ce 0x5f4067836f08d2 0x366c35f8569025a 0xd144fb84d10cbe) (w 0x23ac10a88b114ba 0x15142e58dd8819f 0x2043b98779018e 0x7040e880b70892)) (q (w 0x2c3418c84550352 0x106c3218523019e 0x22c410a89f708b6 0x23f42c686cf11d6) (w 0x246a067c8b102ee 0x1dcc02e412d8436 0x7040e880b70102 0xc641798455020a))) (q (q (w 0x254096890f161a 0x23f420d86430b1a 0xde406786cf018e 0x366c0bb8351144a) (w 0xa4458806f042a 0x23ac081801900a6 0x6bc014c93b01ae 0x1b3c24d88b080bb)) (q (w 0x193a037c0190052 0x8141458de91616 0x2a7422f85810086 0x21fc10d40b79c8e) (w 0x1afc05b891b0c3a 0x33e1ab87850b1a 0x1b439e83090de5 0x1b6713800f13da)))) (q (q (q (w 0x1b1c251846305bd 0xe2c0ff8b0d09de 0x246c021806d06ca 0x9f421786990436) (w 0x316454e858d0d7e 0x199c21b82650f0a 0x23f4067892501ee 0x81416f81a080db)) (q (w 0x95c0b58e5917ca 0x10bc067892500da 0x1e142c686bf04fa 0xa24327406d91fa) (w 0x163435f827d05be 0x1b3c03640cf8f0a 0x1b3c050406d871e 0x174037806d11fa))) (q (q (w 0x64029893b0052 0x9940a540198206 0x20043ff40298d9e 0x5140f388be80a7) (w 0x3dc1ed405d92f2 0x17444f88a900db 0x232202ec42f114a 0x184c3ab406f878a)) (q (w 0x5d2050c6050cca 0x10206bcd3b0b9a 0x310444287e70aba 0x6449d86610cc6) (w 0x11941f48b808207 0x246c11a852b0b36 0x16e40668b6902e2 0x1afc035857f0ade))))) (q (q (q (q (w 0x31c094877f1276 0x41600c8c83125e 0x35e07380d718d1 0xd3c4988d53123d) (w 0x32a445840e78efe 0x212c38a82ca825b 0x51649387e312ca 0x19e2ec86fd00cd)) (q (w 0x24320a5c1b303bd 0x5c600c816b80d6 0xe3446489cb12ad 0x378a0bbc0e9078e) (w 0x8a0bec0fb1dfa 0x51c0b8817704fa 0x1e9449340239162 0x24ec3df80d112ca))) (q (q (w 0x2ca0bbc0190efe 0x10341af8bc11866 0x146c3e340b38f4a 0x68620688d9148a) (w 0x30ec107835f12d9 0x6be15687a505c2 0x24ec2c6806702ed 0x153c0d788c882ef)) (q (w 0x3440bb88fd0efe 0x1ac40638c250cbe 0x78449d80190b1a 0xe120bbc147184e) (w 0x5dc0ff821100de 0x51c0b88c2706c6 0x2ca0bbc93b0046 0x322447e40b38efe)))) (q (q (q (w 0x3443df80b3035f 0x1634033814702e2 0x1ac400c865f0046 0xe32033c1771276) (w 0x2ce0ff821100de 0x5c449d817700ce 0x1e5c47e4067828e 0x1e2449785590d52)) (q (w 0x21b44b2884b0912 0x11943658c2518e2 0x68c561891b08ce 0x19cc46482110d7e) (w 0x31c61381e10452 0x16343bf893b028e 0x640b880670046 0x8e44cf838680cf))) (q (w 0x2f42068c06f1192 0x34435f8e47055a 0x6bc00c858d1276 0x19c0b881470046) (w 0x5c449d80670166 0x67828e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,5704785945),(3,222653386473476),(10,4362510361),(12,1867902),(13,267426484283631318524081045544),(14,1182075624587606485546049188262887233419460633),(15,172883881101906699988429179007506497945625),(17,15301189656),(18,8412476475774549327925),(19,106115154387097),(20,106115221143596),(23,70126147101307335622434980),(24,4462657530877295494643286656843909),(25,574461911225524617121948041319),(26,455617249307282388811407106068),(28,972894630654976096),(32,572022031244861531),(34,5354813653491273922465216791248900),(35,475420057846627844644841979957),(36,7969961829223414095968),(38,7969898764533436194949),(39,125358553686081),(40,325348827401290810495617364372725725077607),(41,222855202075916992452155818000),(42,1031424931324518553),(44,4706086069572359507212711395901536),(46,7121258410166882467864),(48,172883050760275552631922647741942443687940),(49,959366237438615577),(51,125350835822637),(52,9731940396),(53,15301861441),(54,959372835650084908),(55,106115288703016),(56,918813498284212269),(57,15906611296),(58,7859213779446906232887),(59,116560312934465),(60,6912663593),(63,9445638276685834993760),(65,21193736436933694006246111839862612131782034849796),(66,122610244370528),(67,69217054164396597198520344),(68,257510872681758054504749842456),(69,534854479650705150191821070483),(70,7859204788742070648872),(71,633883637500336689738950049836),(72,1416257950665934526023531455061164491360509976),(73,8449509606301105332326),(74,1153050709974827110),(75,66498041346259911011623014),(76,941364485729394785),(77,116561118920801),(78,58337423088455539783352423),(79,42540123653067608339101475412367958113),(80,1153041915560050814),(81,9445732885817342672992),(82,9445638295379546153056),(85,2048741269480658474229523193995280),(86,8191313745411115237400),(87,30528845324998651228266521),(88,572010482681421869),(89,7121258445355079802917),(91,19608222558519496532837518017451859993),(92,7969822190145161552008),(93,990909029164474515),(94,70124486732194070666453036),(95,1031441426146467993),(96,106115154255998),(97,35738289102901),(103,527392985691433337314512879620),(107,532378599608919772154179666017),(108,14499519157499955658756),(110,35667112162807845981954083),(115,314468204079177131612887466000),(118,9445705860370549440608),(119,463926292661051397),(124,12080635969),(126,70126146975197199670255779),(128,1044961022799683789),(129,310357791752408501569063834793822180753412),(130,310364106295282718962677113475593702506517),(132,66498779292583503168544837),(133,391848905400533023),(134,100616656592982),(135,1153043562679885950),(136,9445602264933327036576),(139,9445602264932319756332),(140,128657693253728),(142,325349159708378895057096490936897555447904),(145,609131789255712101706524459157),(147,117110136520741),(149,60480052191273),(150,83568588398628),(151,9224389968582155886773),(152,611611296406903128170872504416),(153,454910295165706265),(156,3837377671029682757637),(157,116556755902524),(158,7969822191245142990998),(159,1153027619290873919),(160,9445858983856384753760),(161,7416383839136856023084),(162,95043827731673459319997243437870209043728115693797380),(163,15302295597),(165,3578997139462407987212),(167,534850550051423518200377278596),(168,1058473466921992294),(171,14647097633482616487981),(173,120411020501140),(176,1031441426146468003),(177,1153027619627016318),(178,14610285207377831657476),(179,1153052361860161737),(180,968378385838825619),(181,15302393983),(182,869294793372459104),(183,117656267448345),(184,1867968),(188,61026586763311),(190,6752188444346927456280),(191,59848580335907143879557144),(192,396364599655669791),(193,70125888882923499357519968),(194,990910129817010329),(195,405371247275474967),(196,32340979522695697113694212),(197,828761847171792940),(200,968391031161602144),(201,92363003699245),(202,1058467423098404961),(203,130306959982688),(204,633895425929192633554361434208),(205,9224362949183414722711),(206,1067478470642950185),(208,64987179287186502507610167),(209,30528623955072463063556116),(213,973051399502263973480839192594),(219,1153027618821578796),(220,65289927228429318027944084),(221,443760277822683896644092259424266545963045),(222,3542063117819367899152),(223,9445723868168969199712),(225,9445804940662265593952),(226,77379370009135226016702560),(227,95668317397088),(228,106113677910112),(229,869295343665283174),(231,10805780576),(233,1153050711652548704),(234,12953329760),(235,60755311598652749063069798),(236,7416352310089361440864),(237,106113677860960),(238,9261134820345860194406),(242,13422501913),(244,74357498213457430378758189),(245,240186059250592644138935762969),(247,1053954471447281760),(248,68916704777362242811363424),(249,1126006018171256904),(251,9224480037823038382182),(252,1022421581367271587),(253,9445777926760680521824),(254,8449433042359063699500),(256,3800412115392084123673),(273,1108014716318695526),(274,1062975419295498403),(275,9224480028478732746854),(279,125905155678252),(281,99517145063468),(283,8449514115398290841644),(288,14228324417),(289,125905155432492),(291,6641584561993418833965),(293,4624835101245879880234078825381932),(297,959372835784171565),(302,7121298997546895679614),(303,7933005268139209949286),(304,129204898570342),(305,574442565386721367666364702745),(306,12953460780),(307,92919941062758),(309,96218610196582),(312,96218475946086),(313,100616522457190),(315,1071984269495500896),(317,819750800901554279),(321,3984965149814424313933),(324,4320569224866803636703383957725200),(328,135805055344684),(329,334869421927225035055233279425443191324697),(330,905332388095271008),(331,8449509606851800801382),(332,2375189994202629604357840425687670670489690116),(335,42540367076656659825509152104693678176),(338,8449424030210529992807),(340,31435871735624143372337174),(342,3837125451857222901777),(343,1153027619828457516),(347,96218744381484),(349,9224444023324233981996),(350,1044961020786016300),(352,12013019161),(354,1058471820808724524),(355,970583378696047932070993559640),(356,3837138964855463813125),(364,1153027619761332384),(365,3726679200437400870932),(370,1062946280492531756),(371,8707655929794820931628),(372,396351403905458184),(374,1062946280089681964),(375,8560190076241860485289),(376,8449514115399230496870),(380,125905088069676),(381,8117540287061851127940),(382,10846969271807239315490),(384,106114751537196),(385,17282053248809157928040318413396049924),(386,77380034168492422027870305),(387,1153047412648255532),(392,1071967225186164832),(393,4990047234988744256248665376858214),(398,70126147119328881762574380),(402,1044961021121700019),(404,414377899861417989),(408,11879563308),(409,549504032302579767),(412,106114751733804),(413,490950639540076588),(414,11879653420),(415,15906480172),(416,1153050712592744550),(418,974901),(422,918840436520370278),(429,1765464384605634593),(430,19608222558515868759119368567329677333),(431,549504032302604307),(440,5071211538747540371501252926021676),(441,240188780625039931406190739486),(445,64383085276263205536276632),(446,3099323249500321153028),(447,106115691053182),(456,125905424130092),(458,3837386676579804274711),(459,572010485164728400),(460,15906725932),(463,8707917141872414392364),(464,101167217803417),(467,4990047234985534171455083749498965),(468,8191327260608715497568),(469,4353827965996116385811),(470,8191345279406278123616),(473,314467599616235798551756742660),(474,729667262273962068),(488,65288746551240207293907040),(491,463924643527991334),(493,869294245227429932),(494,12913288357932669026327),(495,954878033189175392),(496,19608222563467326647912504459618697240),(497,1044961022799421484),(498,1062960025931423840),(499,100064081797161),(504,92363339243565),(505,46732801318937),(507,106115154255968),(508,1031434827734229094),(510,6789226075725204103294),(512,12079964201),(513,869287645271605344),(516,8560320691627378516121),(520,9445804932963335544934),(522,8560320698775344799788),(525,106115691372670),(526,106115691307134),(529,105015642677374),(530,7121258456904314716204),(531,14832738400),(532,27204004159657835187290116),(533,12080816193),(534,860287596064129151),(537,71637488919836350890975380),(538,8412674663848725970988),(543,1058473469204021350),(548,328785314934104084),(550,125906229436460),(565,106115624206432),(566,609134811717857617114618585235),(576,12214345791),(579,633897541549340921010334974048),(582,118210990497894),(584,13423403111),(585,14362927207),(587,990902431893364832),(588,15705284704),(598,106115019571254),(599,1031440325292490898),(600,8449568162992671047782),(601,9445858986051112845408),(602,106115020038270),(603,7969898771131109802080),(604,71939794175218854493814921),(606,222658218901580),(613,436899197540278340),(614,468429892020183076),(615,12885401645),(618,2474746156930646935637930140835875),(619,9445804950009323208909),(624,574473397570472579474476384420),(625,116561655931021),(626,995387883404394541),(627,1026937826451857504),(631,1967594299905833852116760302698521),(635,14027432032),(637,14027399264),(638,1153052361860161638),(639,9445795942808189149329),(640,14026940512),(647,77380476813767555505176672),(648,8412683682045311631456),(655,9224480046622621212819),(656,4685941425712683933737),(658,1062977070777671843),(660,534854781291855219797137703048),(662,572010482681241625),(665,69219120699707185345888404),(666,954873082366599253),(667,950371684984594581),(670,8117526769666704064608),(671,990910679573217413),(677,414379000178581529),(678,7121298996997743968300),(683,3837377684775725506565),(684,968384433085505638),(688,4990024949650259334720143267717217),(693,69218419556781605782618156),(695,3726679198787327926308),(696,31133418946813199529615398),(698,4685909894469454659609),(700,905307646197497900),(702,100066833317991),(704,30528955996465789567008793),(706,495452590436966473),(709,9076798001594171465878),(712,119311441764448),(715,119311441666144),(716,119311441272928),(718,119311307448416),(719,119311307055200),(721,119310501748832),(722,977398781112287329),(723,498194322663380463583713958163873307967513),(725,977398780306587745),(726,977397680794959969),(730,65289927250955012343316576),(733,125906229420180),(734,869295344738877536),(735,8560158544446459281452),(736,106115020169312),(737,130306960588896),(740,1108009768114151602),(743,1108009767845380251),(745,8781555508725532311654),(749,29017651170514560356597764),(753,69827176546398),(754,121510330736736),(755,14832803936),(756,2576158204948905229210320479182870),(760,3726625148993857298473),(762,9224480048271284674723),(764,1031425481080111148),(768,468400752277348360),(770,16577650814),(771,122610245099616),(772,3837355148633499344937),(773,122610244640864),(775,4787230567197184505073083910135904),(776,122606217838688),(777,122610245099646),(779,3800358068347996520473),(783,1004422574275289185),(784,1004420375252033633),(786,141300130111585),(796,122610379268192),(797,141302211256416),(801,16577388670),(804,16846250110),(805,5963320608758734235036160794886178),(808,9445732885817342951520),(810,9445732885817342558304),(811,9445732885816805687392),(813,9445723876418527690848),(818,16846119038),(821,15369789542),(826,584360897698986167643012915244),(841,12214247475),(842,9076843043631986950199),(844,16576921702),(847,9445795941158921568352),(849,9076870068534930620518),(850,9076870068534930358374),(851,1071984267951915110),(853,34088551882774),(857,92367500091437),(858,869294244153262124),(861,3800358072196287201305),(864,8523726903),(866,15638241382),(868,128108473950310),(869,15638012006),(870,15637749862),(871,17248559230),(876,1049464070926041191),(881,16040943742),(884,990908477529653400),(885,16040452222),(889,6494037630451750895660),(895,269902968419188923580549472274),(898,7121298989300558536748),(901,1031411185482768428),(903,1058471818325942316),(904,8117526766917120065580),(907,100617462030484),(911,16040943718),(914,7933059328375423500343),(915,8560320691627378516131),(916,131407411134566),(917,141300197212256),(918,1153052361390276734),(919,1076488965479981159),(924,15906586668),(926,9445859000902036734078),(929,990910129817288800),(936,55314591999032214910992485),(937,1031423832416747564),(938,8560320698775345209508),(941,125905423613996),(947,106115154485344),(965,9445859000902036996222),(967,31132127499067310207008772),(968,138004414546047),(970,105557210341421),(972,16577650790),(973,16577388646),(975,9076770979995400216723),(980,31435871731112847029248008),(981,120960709206169),(982,117112082473056),(986,98960409075757),(988,9445804952206466400352),(990,869299193969451110),(992,990879888885030956),(994,69825565704245),(998,9445795942807652130918),(999,16845996158),(1005,17248559200),(1006,125907236102188),(1007,14966546578),(1008,213862125879372),(1009,216056316706820),(1010,3320567072149536391172),(1011,218255339962372),(1012,16321753078515690612342788),(1014,217706389553168),(1019,1031441426145919020),(1020,125906228920364),(1024,220455168622608),(1025,810740302977589293),(1026,19608344260406572436241149817239355408),(1027,3099206139966084235268),(1029,68916852360329179306721376),(1031,3252503),(1033,436900846807425041),(1037,32988905807891),(1038,292172589650920822259486687236),(1040,71335183677961896250147016),(1043,3252519),(1045,8707894651364685422636),(1049,125909316288644),(1050,32988905938979),(1051,1153027619761102892),(1053,9445804952206936621100),(1054,16040050790),(1057,1062975421309165769),(1059,1115157053443850429061733371390255158077292548),(1062,3252551),(1063,12080095277),(1067,217710416576588),(1069,8052418699641302172941567645597700),(1070,224307486343244),(1074,1108011414159958118),(1077,3219821),(1078,216061149134924),(1079,477432693832450124),(1085,257520848017082000808675057681),(1086,3837386673830488252424),(1090,1416263397510015110796392331549878651709440004),(1092,2251609940123301666887350513639463),(1094,869296443176157224),(1095,71335294371918992561193056),(1097,9224403479381037998243),(1099,7969961829224554684471),(1100,3579082731499055996953),(1101,218256615301124),(1102,7416383839136856023180),(1109,58337423065901253399879700),(1110,125908377215072),(1113,42539758527608709396449622265197830152),(1114,66498779292607692693209185),(1120,39549320097733549837842482221934747745),(1121,35737819324452),(1125,117657945227319),(1126,11208220727),(1127,117111478820960),(1128,1153027619761234080),(1130,468429892825489444),(1132,8523595831),(1133,77379333097628834548940896),(1134,527426234952074045781106040964),(1147,240180014621494573192085487634),(1156,532374972204375226847826526361),(1159,328785315336847385),(1160,100064081748055),(1163,490950639540117548),(1164,109962437927015),(1166,8707894644217054699668),(1173,70126146939164004134969480),(1176,3837170494450901999641),(1177,584362711161498060632718368812),(1178,990910679572824196),(1182,106114214731830),(1184,292763115857453076),(1189,8449437547608159715474),(1194,959367887847760020),(1199,9445602257235738828896),(1200,224852409729028),(1203,4381456084685895986383111464607794),(1204,32989040254996),(1205,4026966052),(1207,12215287927),(1214,100059585093668),(1215,3557138452),(1216,1004359347591594057),(1219,463904850171019305),(1222,100067035111527),(1224,270245118056177705),(1225,1049448671051579432),(1228,990910679572750483),(1229,68916704772859192939429984),(1230,117661167190105),(1231,12148170884),(1235,70126146975196649444515973),(1237,75566645439072129009442860),(1238,14228652184),(1239,968391031162069145),(1240,7896035226495378194534),(1241,3911115109377417396240),(1246,7859114700806403817619),(1247,990910129816895584),(1248,864784047455862836),(1249,3726679198787327926313),(1251,97318120980524),(1252,9261251930432671875220),(1253,106115020038291),(1255,117659959025761),(1256,6789163011583706447916),(1258,391859901389021204),(1259,47834460618772),(1260,619041959436878880845826687143),(1263,125906430894243),(1265,106114751733918),(1270,138000857333908),(1271,986405426651365472),(1273,30240126828564),(1275,56631627382820),(1276,3984951630217771130905),(1278,1130507972424163494),(1279,106114214731872),(1281,122609975935072),(1282,869299193029853280),(1283,17248010336),(1286,414379549934395411),(1290,869299193029853337),(1295,1022438076189417620),(1298,454892702778204165),(1299,270245117116358661),(1300,3837377657284981891077),(1308,3557064724),(1311,463922444504809545),(1312,314473646569884845858921717796),(1314,8523276310),(1318,3726625148993857298457),(1324,8707894635969509474406),(1326,59380540940324),(1327,4362510372),(1328,12953460894),(1330,8449581680390569140357),(1331,8707921674611717644457),(1332,129208187396292),(1333,11879653534),(1335,468396903785332753),(1336,1108014716520284262),(1337,8560320698775009304709),(1338,1031441426146426982),(1346,69217792367483099657945190),(1351,3557138473),(1354,328785314464317460),(1355,14631002263),(1356,9445795941159391469737),(1357,69218862391235961693569126),(1358,64874877411369),(1363,9076653869361651851427),(1366,382835108740366361),(1368,3247009808025748152345),(1369,9261328500421825994916),(1372,3136275277845557878804),(1375,3726656682439263985684),(1376,31435797989182994966454308),(1384,968375087236694163),(1387,56629211357225),(1388,9076626847213795401751),(1389,129757741351014),(1391,1031430429688086697),(1392,1071984266945257574),(1396,64875548565542),(1402,292766964148150304),(1403,66498779337643682792120370),(1407,391847256133091353),(1409,69218936178212807294337126),(1410,396363501016621075),(1412,454893802491289620),(1413,16624427273292065200537604),(1414,328789163828871193),(1415,8781695138458540515430),(1418,1783461189653897241),(1420,990910129817329812),(1422,4362510356),(1423,572024226576678938),(1425,454910295165779973),(1428,3800452665933491224649),(1429,213857293451268),(1430,4353868500592994476102),(1432,905329640255856742),(1435,9445602264933326987424),(1442,4353827965997123420182),(1443,129208187396260),(1444,129207985578148),(1447,32989040255012),(1448,270246217769132073),(1449,106115691372688),(1451,9076793500193768792262),(1453,1076430138118160446),(1454,1076465322825826422),(1456,9445777922363506688176),(1459,9076798002144061104275),(1460,3837377677628765667349),(1461,9076829517442761146470),(1469,109961364119641),(1470,463904850171043881),(1473,7969822190145161560087),(1475,257522056942901639629253148693),(1477,382838957366747161),(1484,1031423831812808851),(1486,828762947690086502),(1487,382838957232504857),(1488,486444290798067748),(1490,7933059328928937877606),(1491,30528623955072464741277704),(1493,1787962040972025876),(1494,314466088458938756768922222596),(1495,50583374045204),(1502,1130524467246309524),(1504,8523276326),(1509,38387896309796549945917471),(1510,1153027620231053408),(1511,5638727773255976118991888419274760),(1512,4685720715243397709828),(1514,819752450236145826),(1515,9224389968582357172326),(1517,99517815996548),(1518,4095654622002202001424),(1525,3579064689608527872017),(1534,1837526928593756245),(1539,69825498636350),(1546,486445391383273513),(1548,8449568162992670687328),(1553,869294245227552916),(1554,436899197540278292),(1555,12148031637),(1557,1031448573777617060),(1558,1062975420436652134),(1561,572022030372397118),(1563,14610042008051426533401),(1564,302093036734689096261987229717),(1565,69826908004383),(1569,25993897523213369436422148),(1570,25692736069540179337207812),(1575,3136275277845490769940),(1583,499956736397221924),(1588,999917329072070758),(1595,6087889455221636931609),(1598,81919455436868),(1599,7084364968207005712532),(1601,69825498636343),(1604,106115154485396),(1618,572024230268117079),(1621,1022435876964696212),(1628,46733271146521),(1634,1062977069368344687),(1635,12282388612),(1637,106114550341728),(1651,257522661147534504764931063812),(1652,7416419880579332604062),(1653,436884902009823263),(1655,1031430429688012948),(1656,990910679572963476),(1657,968374536876777616),(1658,1004417622379003936),(1660,38387490386846387553165344),(1662,436884902143983641),(1666,106115154387040),(1669,64987621946024666032447634),(1671,218262923395076),(1677,55617339782617703767531593),(1678,4353854988144777797702),(1682,46733271146515),(1683,37937178124293),(1693,14832853205),(1694,436884902009708561),(1696,3914960668636651497293875316981847),(1697,12080128061),(1698,1031449121452834983),(1699,860244157368016937),(1701,8449577176790941769861),(1702,118781315487992128087465988),(1705,247727119315181573),(1707,3800421132487614578713),(1710,571992890830938165),(1715,71335072952453208495915140),(1718,783719254499467401),(1720,534855083523274103454310801556),(1726,572004985123258393),(1728,12953436321),(1729,9445723874768790487136),(1733,119687235224578136406892576),(1738,3837377677628094578708),(1739,4686004478308705255474),(1741,454892702174224403),(1742,3578961113415510278148),(1744,38387453524891685003911241),(1745,4021858630813608386630),(1747,1026919682362613907),(1760,564565947767651419570452988041),(1771,108312969625746),(1772,15705284821),(1780,31435650374687562141933576),(1782,999917328065290387),(1785,8449599696438547390597),(1786,7010591510958125113494),(1790,14295515285),(1791,3726638666391285735444),(1792,70125113998062017867710609),(1794,1112518865903722660),(1796,3837377684774920298501),(1798,3800421132487614603289),(1803,8117540287063797440674),(1810,463901001746030614),(1815,15906676954),(1819,3579064689608527888401),(1820,572024230804963375),(1824,8449599694786998206597),(1827,31435797948646747076239365),(1830,38387195193896963911598121),(1834,47832917008409),(1839,1031430429688012966),(1844,69825901027369),(1845,3726571092053426774041),(1846,117110941868213),(1859,828761848245592197),(1860,117112149655684),(1862,12282405017),(1863,117110270763161),(1868,26599061575950111810437140),(1869,179772432990212),(1871,3726625153942532038681),(1872,15705284692),(1874,8449599696438547783828),(1875,15906676780),(1885,292763116193030185),(1889,819750800968704165),(1901,8781713156152967176329),(1904,1053968221517553861),(1918,572010484829167638),(1920,125906229436562),(1921,292768064196681769),(1935,455613017550364399190490120338)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34603789551191 0x1afc15682891489 0x23f405980d104fa 0x19c49280f71912) (w 0x51c011858d02e2 0x682033c0191276 0x1e9419940b3891a 0x1ac2e0890c82ef)) (q (w 0x68603381470032 0x12b20d7c0ff0851 0x1ac48681470402 0x68446480230032) (w 0x2bc25641b380ce 0x1b2c0c1892f0bde 0x13940a384fb0a22 0x232400c806b121a))) (q (q (w 0x8c49d80670342 0x6ac43041838366 0x2da437e84f30cc6 0x2e8425186810196) (w 0x246c021845f0346 0x8c2c382ad0306 0x68446486bf0422 0x6720c1c93b00ce)) (q (w 0x1c4c497874b0c0e 0x17bc49d812b015e 0x4944fe812e815f 0x346fa81f904de) (w 0xee420b837b1c2e 0x332c53080af11fa 0x16746c186510392 0x24ec27287db09f6)))) (q (q (q (w 0x8c09481a11192 0x1ac4868183124a 0x2be0a380670032 0x1d0c3898585125d) (w 0x1be422d83190e8e 0x1b6452e89f71cd6 0x1f6c32f80af1236 0x2324108802309ca)) (q (w 0x60c492893b0342 0x19c00c806b121a 0x24bc0c081bc815f 0x1ac05581a91166) (w 0xc8c18d80430422 0x24ec35f80191cd6 0x14f40f2891b095a 0x23240c18925015e))) (q (q (w 0x1f6c01181a109ca 0x19c035890d028e 0x98a011c0191276 0x1c9446540678b0e) (w 0xc3c39740ab881a 0x30ec12c8060815f 0x1b04206835f148a 0x1dfc32f87a51782)) (q (w 0x24ec00c8b230046 0x97c48d4061869e 0x11c1e589d1125e 0x320c027802300c2) (w 0x7c0a240478032 0x2ab416d8c250416 0x197c45880d3173e 0x645918c830efe))))) (q (q (q (q (w 0x1861a7893b0afe 0x24bc092c0b31235 0x320c3bf804700c2 0x1e9458f40478032) (w 0xfd415586ab030e 0xf2c0e6844f05ca 0x132c6418023121a 0x642b781ff08be)) (q (w 0x186094893b0afe 0x24ec35e80230035 0x7c3f28b1e8037 0xaac4588a4d0a5a) (w 0x6c37c806105ca 0x132c58281ff0416 0x2c8c023845f0ade 0x271c2bf893b069e))) (q (q (w 0x7e0118019009e 0x62023c93d1219 0x142c74d40618f4a 0xde43b2820b0376) (w 0x197c358806106a2 0x23f41df88ab01de 0x11c48688b101a6 0x13c2bf877f1276)) (q (w 0x178a077c01f0032 0x1e7438a855b0bde 0x141449784910dfe 0xd46ca82db00c2) (w 0x6c0698e9f13aa 0x243447e83bf1162 0x132c58280470b5a 0x3bc24a86bd08be)))) (q (q (q (w 0x13c01189c7003e 0x23242bf80191276 0x844cf8384803f 0xf6c11983c50b7e) (w 0x243448d88eb0dae 0x3a41ed40218046 0x11e01189c111d6 0x7d4034805b0849)) (q (w 0x309c07982ed05ca 0x6c1ed82330df2 0x1254023890d11d6 0x232401189c70042) (w 0x6e00c804f003e 0x7e5ab85610ab5 0x2c7a00dc01b1249 0x4c40914021856a))) (q (q (w 0x7c407686550cb6 0x12443ed85e703aa 0x1552023c5150b22 0x12142c28aff0f6e) (w 0x197c023892f020e 0x1dfc48d81e5069e 0x23ac45888fd0032 0x202c26240479276)) (q (w 0x179427b819881db 0x1ce444740ef8fb6 0x1644077880b01da 0x11c0b786cd0046) (w 0x22c468288fd119e 0x6dc011806d0032 0x1ac48688c90fb6 0x20ea023c0230032)))))) (q (q (q (q (q (w 0x69431c842d062a 0x28e2035c0230032 0x3b649d8215018e 0x23f407681f102dd) (w 0x3b602388b10032 0x3824179889b186d 0x8c586890f0892 0x24ec35f82150ec2)) (q (w 0x3be49d821506f2 0x5ec0348b5308d5 0x3bc06385e703aa 0x3b448d8b0d0632) (w 0x24ec02382150046 0x2d4a023c8cf1162 0x75421a40ed80d2 0x11e02388eb0046))) (q (q (w 0x11c2f3849709cd 0x161c55f404782e2 0x5ac2e088c881df 0x142c2ed40f38032) (w 0x14bc105821f0a12 0x246c35e845f1b2a 0x48e37c84d307ca 0xc5439c860b0859)) (q (w 0x13ec18883e50cae 0x175409189f91236 0x234422a80191276 0x22c4069858703aa) (w 0x8c3ed826512be 0x196c46d8b608247 0x246c2cb84fb0dae 0x34c2a580ef125e)))) (q (q (q (w 0x23244af88b10246 0x24ec47582650fb6 0x24340ea802301e6 0x3be00c8047009e) (w 0x246a079c1331275 0x212c01e848b174e 0x35345e88e551336 0xfd447e83e71196)) (q (w 0x1f6c4758bcd05b2 0x75401180f304ca 0x11c00c877f1c8e 0x3bc35f88b10b0e) (w 0x1984010403d9276 0x2a7434081551062 0x3541ae81750fce 0x17c46ca80c7019a))) (q (q (w 0x1dfc24b891b08be 0x23f43d281d50d7e 0x85400c87db106e 0xf401186b511d6) (w 0x3652010c93b01de 0x246c2c1845f170e 0x1ac30783a909f6 0x842ea849900e6)) (q (w 0x2f3441b88eb042a 0x8c13287db0d6a 0x24ec07786bf04fa 0x2c7a010c171007a) (w 0x645e086c11112 0x84492403d8046 0x15644d84021808e 0x1ae38a8804808f))))) (q (q (q (q (w 0x2da408286611b2d 0x1afc10a86931612 0x1dfc49d80210036 0x73400c852311fa) (w 0x155c330803c819b 0x2a45d68c33030e 0x2a742068a451cd2 0x3a40c587a51876)) (q (w 0x22c406688eb078e 0x1dfc49d86bf0046 0x6c00c88fd1906 0x49201ec0210a46) (w 0x24bc01e83e7016e 0x1dfc49d857f0d7e 0x6c00c88fd1906 0x2b0201ec0210a46))) (q (q (w 0xe840bd81ff0baa 0x246c4e188eb01d2 0x113c5a98069113a 0x6c35f81cd0782) (w 0xf449d80210a46 0x301a05bc02304ca 0x640108efd15b2 0x1fb41fa8a40819b)) (q (w 0x1f9c0ff81691c6e 0x30e41c6818b1886 0xe3c01180c70196 0xf41dc86bf1c8e) (w 0x148c00d8c3b0f4a 0x1dfc49d80210afe 0x3222065c92f0032 0x11e1dc8047184e)))) (q (q (q (w 0x2a546ff82051889 0x32c023891b0b02 0x391c1c7879b019a 0xd841dc8c3b0d7e) (w 0x2dc45880f311d6 0x15fc291801b007a 0x643bf893b0042 0x350438a8bfc808f)) (q (w 0x64010857f194a 0x2a54035885c819b 0x310c16d8c2517d6 0xd7c4b080cd0196) (w 0x30ec023865f09aa 0x3cc47583b90f4a 0x99405b88b11c8e 0x15fc291801b0d7e))) (q (q (w 0x643bf893b0042 0x2434011803d071e 0xf600c8523009e 0x11e01089110031) (w 0x165428a80d7112d 0x249447e892f01d6 0x8400c803d039a 0x82023c8b1008e)) (q (w 0xf4492401b8036 0x2e746d386f2809f 0x5cc69d8a9702be 0x2d4c20c806902f6) (w 0x3224132844f082e 0x7341e0802701d6 0x11c02788b10046 0x23cc03c801a808f))))))) (q (q (q (q (q (q (w 0x1e447e401b807a 0x54a05bc04700d7 0x239c2ca85151b82 0x3ac0e688b7111a) (w 0x16541fa89668197 0x232449783cb0e0a 0x23f464180cb069e 0x73407580b700ba)) (q (w 0x1e1c011803d0042 0x22c4023801b0032 0x24006824a8037 0x5ec0b98d3b02be) (w 0x105c5a9841900d2 0x3ac6448265089e 0x7341e08027009e 0x36458801b0046))) (q (q (w 0x128c144862d026d 0x246c22d80431bd2 0x8c2ea8b190e22 0x84641892f0b1a) (w 0x6e49d86bf0032 0xa24067821710f5 0x842c68a4501fe 0x6c49d86bf0032)) (q (w 0x8c07b806d01a2 0x368c36e88568037 0x78c241867f10b6 0xecc2b286bd0cc6) (w 0x3ec07f85ef1236 0x23640598c3302f2 0x10343608bc1148a 0x1dfc01e87990f4a)))) (q (q (q (w 0x320c49785150b1a 0x64010834f144a 0x13c47e801b11d6 0x6ba023c00d1276) (w 0x29140bb80dd1866 0xf40108019081a 0x1ac4012893b0cbe 0x320c3bf88c9008e)) (q (w 0x64010834f144a 0x13c47e801b11d6 0x29ba012c00d1276 0x366c0738e370532) (w 0x289401286bf042a 0x23f400d88eb069e 0x24ec3bf858d009e 0x6e00680210032))) (q (q (w 0x18cc1fa81a90a99 0x8c00c85f31866 0x31c3e040258042 0x1ef44558b530896) (w 0x163401183bf055e 0x4e451240478042 0x401b8bce809f 0x28a417483728003)) (q (w 0x1afc2c68023006e 0xa0a01bc93b0042 0x1442d405d89a6 0x1a6c3dd8ca505fa) (w 0x21bc4398715104e 0x1f142d9805d0bba 0x1754023865f0d62 0x28943d2877f071e))))) (q (q (q (q (w 0x6401088c906a2 0xf44928e6d11d6 0x176006893b0036 0x19f432580b51d31) (w 0x197c35881bb0f8a 0x14064803506f2 0x21341638701110a 0x215c43688831052)) (q (w 0xce41c787e1097a 0xd4451283bf0f4a 0x23ac02e80251276 0x232401e89251cda) (w 0x1dfc010800d0b1a 0x16011801b0032 0x1ac435e8b311235 0x11c1308dd8806b))) (q (q (w 0xbb2023c03d124a 0x6a40ff854d01da 0x245c268863713ee 0x842c6893b0df2) (w 0x1b60118339001a 0x17bc2c5812119d1 0x132422e862f1236 0x1b452e867d03fe)) (q (w 0x1e743bf8025000a 0xce402e8d41125e 0x1e942c6803d124a 0x6401183bf006a) (w 0x2324023865f0042 0x1649d800d0036 0x2a9c6fe8031001d 0x1d441fa8ad1075e)))) (q (q (q (w 0x1b6c38a8ea10f76 0x1e7401a8047000a 0x1e9402e8d41125e 0x24ec4648339077e) (w 0xf4492858d0efe 0x8400680230036 0x289408140058032 0x8400c83510f8a)) (q (w 0x16cc49d8d9b007a 0x1afc46a877f0f46 0x39b44758005042a 0x3400d803d124a) (w 0x216a012c93b0032 0x32942fd86290002 0x203c33f86dd0bc6 0x21bc43986610f42))) (q (q (w 0x366c2c6803d0bba 0x8410a86bf11aa 0x221a000c93b0032 0x1c0401b87651136) (w 0x9471c865f182a 0x1e8c2f98c330b66 0x10bc46a80010976 0x84006877f071e)) (q (w 0x1410a86bf0032 0xf44928e6d11d6 0x649d80230036 0x31a417a8b0d1235) (w 0x17dc62f892f0f76 0x2f2c16389b30bde 0x21ec01e89250efe 0x24ec35f858d0032)))))) (q (q (q (q (q (w 0x14a012c86d0042 0x1eec65287c5081e 0x94330867f0dba 0x366c3bf80611796) (w 0x6410a800110f6 0x249473688eb0b1a 0x1afc006801b007a 0x96010893b000a)) (q (w 0x246c021845d0945 0xe5c2f7892f18d2 0x163400c84cd0c5e 0x1afc01e89250042) (w 0x38e45ee40319276 0x1e8c2f980411132 0x1dfc01880250976 0x6410a800110f6))) (q (q (w 0x249473688eb0b1a 0x1afc006801b007a 0x96010893b000a 0x20143f6804f0fcd) (w 0x1a6c652825504a2 0x1845e5833b0e2a 0x366c01080230032 0xc649d8c150cbe)) (q (w 0x17cc380886b058d 0x134401884bb0f46 0x21ec0128c1513ee 0x1435f82150002) (w 0x16344928e6d11d6 0x8c00c893b0efe 0x6c006803d0042 0x13bc251400182e2)))) (q (q (q (w 0x262006cc3b000b 0x2e74685401989ba 0x16545d2811b0116 0x200dc0270782) (w 0x3dc67740218cf2 0x1e6434a40238002 0x184c3aa402591ce 0xd2c2088ec3091e)) (q (w 0x1a94351878b00fa 0x20f4367834d0f9e 0x19ac36281010d32 0x4743a340318002) (w 0x1f6c3628ea704ca 0x201ac001115a 0x3dc63f40378ff2 0xe2a01ec001089a))) (q (q (w 0x1b1434a40418582 0x19ac641892f0f32 0x267a027c001008f 0x1f32029c0011c82) (w 0x1f6c0b680810d0e 0x3c0ac80bb0d8a 0x5d4029838b048a 0x23f402785e703aa)) (q (w 0xc400080f70b76 0x11c47e40238046 0x1b145a340478002 0x8c475404f8002) (w 0x11c60c80aa8047 0x14e00088fd0252 0x1dec24785190961 0x4043e786a317ae))))) (q (q (q (q (w 0x1a6433586c5107a 0xb04029805d8002 0x8e4758023121a 0x225c029c7f70001) (w 0x2030c5150b2a 0x9ac542406d8eb6 0x5346b889e3022a 0xf2c07581cd0372)) (q (w 0x2daa045c0010b2a 0x1dac744848f04ce 0x1b2453987ad0116 0x26600080bf0cd6) (w 0x1a92055c4030061 0x20f417c81011182 0x1a6433586c51d4e 0x93457440b38002))) (q (q (w 0x2e645ed8388816b 0x1b2453983c90476 0x2de00080f10cd6 0x10fc38f8bd504ed) (w 0x91411882fb0232 0x2dc33586c50eaa 0x3c44f78c190b3e 0x352c00740b78002)) (q (w 0x1de41b28363091e 0x20f402e84090d46 0x434c866b0d8a 0x40788a9a8177) (w 0x2dc03a80ba8193 0x23ac45880c911fa 0xefc14b40238046 0x143a03ac00105e2)))) (q (q (q (w 0x131205bc72b0cca 0x37c08989bd0b9e 0x20ac52c8cc714e2 0x4043fb8ea7091e) (w 0x43cd866b0d8a 0x187a00dc01b0177 0x29a421940c9833e 0x1b142398c2d0b42)) (q (w 0x1b5400040cb8002 0x33e2398000819b 0x2068c4710001 0x1b4c00040d78476) (w 0x39e753800081bb 0x2076c3e30001 0x19bc00040ef8cda 0x3fe348800081e7))) (q (q (w 0x2081c68f0001 0x1a2400041058d16 0x48623d80008233 0x2091c6850001) (w 0x11e400041258d0e 0x4c63848000825f 0x2099c4770001 0x8c400041378da2)) (q (w 0x51612280008273 0x20a3c23d0001 0x1a3400041538456 0x57e381800082ab) (w 0x20b4c0211325 0x17e4000416b8ad6 0x5c6559800082df 0x20bbcadf0001)))))))) (q (q (q (q (q (q (q (w 0x33bc0004181857a 0x61e4d380008307 0x20c5c9df0001 0x1c3c000419d9c0a) (w 0x6867178000833f 0x20d1cd670001 0x397c00041a594ce 0x6be77080008357)) (q (w 0x20d9ca650001 0x149400041b9923a 0x6f678080008377 0x20e0c70b0001) (w 0x37cc00041c989c2 0x77e5a3800083a3 0x20f1c8210001 0x89400041e78fba))) (q (q (w 0x59e0b3800083db 0x20f8c3070001 0x1b1400041f595b6 0x3f607e800083f3) (w 0x2102cea50001 0x29d400042099606 0xbe01780008417 0x2107c66b0001)) (q (w 0x210c00042119856 0x85e5348000842b 0x210dcb990001 0xd04000421d8a66) (w 0x8863aa8000843f 0x2112c2a50001 0x21c000422989ae 0x8ae6168000810f)))) (q (q (q (w 0x20b0c1610001 0x154000422d895e 0x8c61fc800080ab 0x2119c2970001) (w 0x8bc00042358866 0x8e620a8000845f 0x211dc4fd0001 0x1a7c000423d9056)) (q (w 0x9161488000847f 0x2124c44d0001 0x8dc000424b8ea6 0x93e1c88000846f) (w 0x2121c2430001 0x24ac00041fd83fa 0x96e2fa800084b3 0x20fdc1fb0001))) (q (q (w 0x2fc000425f863a 0x9864328000817f 0x2131c94b0001 0xbe400042678b76) (w 0x9b65a4800084d7 0x2137ca990001 0x24c00042758e4e 0x88e11180008127)) (q (w 0x202cc0590001 0x224c000411d823a 0x9fe456800084f3 0x2141c2c50001) (w 0x8442341018202 0xa2e1b880008513 0x200ec0210039 0x20cc0004021864a))))) (q (q (q (q (w 0x66a28000851f 0xa460118e6d11d5 0x3a2407289c90a3d 0x9d411881a1001e) (w 0x7e410780cf0456 0x1acc1dd823281cb 0x24343cd803701ca 0x23ac1b0829100ba)) (q (w 0x14b400240238046 0x23240f286c30086 0x116c47e88b11236 0x1b408c81ff006a) (w 0x7e402980e704d6 0x8c217836d041e 0x1760588022800b 0x164430382610145))) (q (q (w 0x4fc57f40a38f32 0x23241a380a3125e 0x22c4011834f1322 0x1f6c02785231d42) (w 0x83c0fc822100ba 0x1401183ef11fa 0xfbc0ff897c809f 0x160118005009e)) (q (w 0x123c04082710d4d 0x1b401a404f8c16 0x28e2ea87aa806b 0x1746418061125d) (w 0x1cc402783b480bb 0x26640e286550a02 0x88403989ef0332 0x148c0fc87db03ea)))) (q (q (q (w 0x82c0ed859f041e 0x8140918312809f 0x179c01c87ab0ed6 0x167c10780990f5a) (w 0x23f402e80eb009e 0x544864005800a 0x8c00288b10073 0x24341f58d5c809f)) (q (w 0x16011800511fa 0x192439489d902a1 0x83c39c8119035e 0x1f3c259405d849e) (w 0x7e40808a0700ba 0x7ca02ec26b041e 0x5448681a10cca 0x18624a822b1162))) (q (q (w 0x1a8c0d08613091d 0x8ec3e783050f16 0x83c367883d03f2 0x18603080998d32) (w 0x8c00a890d009e 0x5448680ab1162 0x13e02788b10046 0x2322055cb311219)) (q (w 0x5405580e5951e 0x2ae458804f00a6 0x375c091c46d035d 0xc1408c822f0e3e) (w 0x83c0fc810104d6 0x11b445a413f8f36 0x38e0078d3b01c6 0x3d609080f51169)))))) (q (q (q (q (q (w 0x4640ff845b0019 0x1b0c02181f904d6 0x324062400d841e 0x1454071811f1bda) (w 0x2dec00640c986d2 0x246c02780751192 0x54055834501ce 0x13c03a80e50046)) (q (w 0x8c00a890d0046 0xdb401a400d9162 0x8c00a800d121a 0x2b844018dd6801b) (w 0x48c24740ab8232 0x1e6c107822b0232 0x243403a80e481c7 0x8c027800d002a))) (q (q (w 0x2ac0fa400d9162 0x8ac10781f9023a 0x39c11580988157 0x8c1b68035001a) (w 0xd60118015121a 0x186011800d00c1 0x13c03a836d0155 0x1cac04a84c50262)) (q (w 0x13c00680b70836 0x243401a802300c2 0x364588023002a 0x3200ac0050036) (w 0x56002801504a6 0x2ec0738053027d 0x540028625001a 0x18ec31c874e8037)))) (q (q (q (w 0x8bc2af8331030a 0x9ac08d85150092 0x1e6c0fc80bb01ce 0x1400d800d0b3e) (w 0x3405f80928037 0x91c1398222806b 0x331c2e48221098a 0x46c28a855f0366)) (q (w 0x40401a879b001a 0x2432024c1f9041e 0x6c011803507e2 0x2ca002c005002a) (w 0x174002806d00a6 0x22c2474015800a 0x7e401886a3017e 0x1a64006820f107a))) (q (q (w 0x49437b401b800a 0x150c3098221098a 0x7a41b580df16ce 0x165428a8bd703ee) (w 0x1a8c35287cf091e 0x83c41e81f90202 0x232405f8699001a 0xdb448684811e06)) (q (w 0x14006801b0046 0xb41234015802a 0xa2c071800e8037 0x2b8435187cf047a) (w 0x7e408080e704d6 0x1434c820f107a 0x1654024402d802a 0x6c0654031801a))))) (q (q (q (q (w 0x1a8c018848f0416 0x83c41e81f915c2 0xdb401a8699001a 0x1400a802d0046) (w 0x14a446e814e800b 0xbb2006c1d10a82 0x157a00ac18109c6 0xde200dc6150336)) (q (w 0x2324069834f041a 0x8e49288b111fa 0x3fa016c0b111f9 0x6f4743403188b6) (w 0xd60c589cb001e 0x3b2024c0050135 0x243409d81f9099e 0xa24209881c809f))) (q (q (w 0x354c4f98beb0406 0xd3c3bf80d30a5a 0x1449240538afe 0x59c1a5834c80bb) (w 0x18641e86cf0ba6 0x3a045c0d101fd 0x60c0c58365030e 0x262049c3c502ee)) (q (w 0x266023809580c2 0x2d2055c0051359 0x7e435240b38f0a 0x2cc34c820f107a) (w 0x23f404c890d008e 0x24bc6be88b0808f 0xf9403981990b2e 0xd3c36687db09f6)))) (q (q (q (w 0x3c0a981d68133 0x168c02b80b9009a 0x23f2026c1d50796 0x11c02688eb0132) (w 0x2661f5813a809b 0x2d647580b3921a 0x184026c005009a 0x2dc0ec80aa816f)) (q (w 0x92026c047009a 0x237c450840d00ce 0x96002820f11ca 0x23f403683ef1715) (w 0x1401289251162 0x9602389ff0d9a 0x2d2033cd430275 0xa7a012c005004a))) (q (q (w 0x1a64107883d140e 0x281c11487ce80db 0x1b6036820f107a 0x11c366804d004a) (w 0x994073874e804b 0x162026c7db09f6 0x126202cc2090016 0x1f6c24b84fb043e)) (q (w 0x1403388e08157 0x1f6c04740b38166 0x11545ae8746811f 0x7e43ed826501ce) (w 0x118406a89d6816b 0x11c3d280b4816f 0x2d6023896f03aa 0x23241a7884f1321))))))) (q (q (q (q (q (q (w 0x9447580b511fa 0x1b2012c0050166 0x2d602381f900c2 0x2d205cc1f900d9) (w 0x65c3dc40b5804a 0x22c441e8a07037e 0x14492890d0006 0xc45881cf0172)) (q (w 0x9405a8925121a 0x162012c005008e 0x39c00a40598d96 0x140fc8265002b) (w 0x59c10f81ee816b 0x7e4503806d09f6 0x21c09d406d907a 0x9f4049890d0006))) (q (q (w 0x1449280d70d9a 0x13fc0f14003804a 0x5cc213807300e2 0x754002820f02ea) (w 0x31f449740718fb6 0x249401080590716 0x83c0aa845b000a 0xe040bd405983f2)) (q (w 0x1640e4802f09c6 0x83c0fa815500e6 0xbe0fc81d5000a 0x5b40d087cd0101) (w 0x3c038815d02b2 0xbc09c8145184e 0x13c01b81f90fb6 0x11c002820f0006)))) (q (q (q (w 0x3841254003804a 0xc036402586ca 0x103c5ad4003808e 0x24bc1bc81eb161e) (w 0xd443d283a71876 0x23ac45888c901a6 0x1dfc001879b041e 0x90c07f402f8d96)) (q (w 0xbc49240378266 0x1400180491662 0x11e0ff80b4805f 0x34c1a8897f06f2) (w 0xbc02e88eb1162 0x25fc026402f8092 0x23ac45880d30d96 0x2ab2017c02f00ba))) (q (q (w 0x1d44648a8f008e 0x23ac49288b106a2 0x24340028003005e 0x1b2017c0050482) (w 0x1404d802f012a 0xe9a017c02f00da 0x24943cd820f0f4a 0x242449780ab000a)) (q (w 0xf040e5807d00f6 0x1b2c01781cd0006 0x6541cf404780c2 0x1474062815d012e) (w 0x39c007836901b6 0x2a3c03483010382 0x5f45ce813d0b4a 0x72c464807d00f6))))) (q (q (q (q (w 0x9c0948005124a 0xbc0e680030782 0xc1fb88eb008e 0x9740ee4047805e) (w 0x106c1e0879b044e 0xc01781cd008e 0xbc00280b2805f 0x1261ee8b44808f)) (q (w 0x14017809b00d9 0x62c613402f808e 0x11e1b083b9070e 0xbc0018005135a) (w 0xe001802f1d1a 0x8742a281471d11 0x692002c161019e 0x146ec8d3b0342))) (q (q (w 0x22da002c1611bfa 0xbe00188df00f2 0x8f4141833f0989 0x15143ba85171d12) (w 0x16607784c4809f 0x176079822f0421 0x376407783990429 0x1740678dfd009e)) (q (w 0x1447588c9151e 0x17628c822c800b 0x376407781a10429 0x3dc02e85451a76) (w 0x22a002c005019e 0x18612780cd067e 0x12e2002c0051249 0x2634161816b061e)))) (q (q (q (w 0x3340f380e705ca 0x1b62618003049e 0x5ac04084ab0035 0xadc034892f0baa) (w 0x68c4ea8531131a 0x116c0b882e505da 0x93c0f380e7048a 0x15fc03680030016)) (q (w 0x5aa005c0d30672 0x3fc37a898d0972 0x2c39c84c505ca 0x93c03088b111d6) (w 0x2e00180cd0672 0x2c47e80791191 0x32e2005c003000a 0x6e45888eb109e))) (q (q (w 0x1532005c0050016 0x38041348b531b02 0xce412783bf0542 0x1bac6c0406d819a) (w 0x106c367874708aa 0x2ac412a8ce680e3 0x3fc61d845b03d6 0x39c132813700e2)) (q (w 0x1ae42bf8781092a 0xc101821303fe 0x23ac4648351155a 0x2c03680051162) (w 0x2c00d80048017 0x6ec01b800e8017 0x6e01280e7026e 0x5da012c0cd0125)))))) (q (q (q (q (q (w 0x23f2010c0cd0042 0x844648201008e 0x6e00188b10036 0x2a010c66504b5) (w 0xca002c0050036 0xf2c02b8a15068e 0x8d2005c003026e 0x168407581b9042e)) (q (w 0x249400dc137019e 0x113c0a18b528067 0x141e081cd04ca 0x13a467c86ce80db) (w 0x99409b87490e8e 0x634044871301ce 0x95c5be8e2502f2 0x232447e857d0d72))) (q (q (w 0x10bc11b806d11d6 0x14019857f0252 0x1b3c08840338006 0x106c1e08027013a) (w 0x734005406d8006 0xfbc5a8400b800a 0x23ac47e800b1192 0x9c072400b8066)) (q (w 0xcc475800b00e3 0xf1c01a400b800a 0x132002c0050016 0xc54502400b826e) (w 0x57c32b80850e5e 0xf9418880730342 0x75400184fb0fb6 0x2494106812c8067)))) (q (q (q (w 0xcc464827f0016 0x812005c00511d6 0xd62ce85e701ee 0x9602380251191) (w 0x298432b860b0341 0x1c4c3a2874d00e6 0x1f6c09b88fd0256 0x9400181d509f6)) (q (w 0x2e002800b0ece 0x15f2012c0050065 0x1cc3a28713014a 0x125c27d87db026e) (w 0x9400180050016 0x2e11781ec800b 0x1684067813704bd 0x263402d82a2804b))) (q (q (w 0xbb409082e500d2 0x1407381e7049e 0x20a019c003068e 0xb3c0a5878f0826) (w 0x7fc10c820705aa 0x13600189f306ee 0x23f406e80b10065 0x54c6eb407591d6)) (q (w 0x5340d0819d022a 0x1eac0ad8543003e 0x3ac4e785150b2a 0xf2c002849101ba) (w 0x1d603a8003039a 0xce412780dd0029 0x1d44924015800a 0x1edc409861680eb))))) (q (q (q (q (w 0x2df471282571616 0x23244988d530e32 0x246c47e88b10afa 0x1448c8b7b005e) (w 0x24203dc0750006 0x273c46485890146 0x4a4217891b11fa 0xc3c380051232)) (q (w 0x1ec03a802f124a 0x16c3978eda80eb 0x5bc073826d0242 0x16e001824f03ce) (w 0x47c262815d0189 0x2bdc0978cc7001e 0x9b4750851501ea 0x25fc1ba80c703fe))) (q (q (w 0x3f4497884f06a2 0xbbc02d891b1a36 0x23ac1df80dd068e 0xc03a8005004e) (w 0x1734062405b924a 0x32408f8ded00b2 0x22d4007812f198e 0x1e7428a849101ea)) (q (w 0x8bc082407b8006 0x33cc0d3407d81e6 0x17442e48b530102 0xbb43c88d8100d2) (w 0x8bc13c819f03fa 0x1ea041c0f306ce 0x20a03dc0051bfa 0x1e7428a80e704ca)))) (q (q (q (w 0x8f4064800e8107 0x34ec00f80590a76 0x1e74041807b0bd6 0x1407384910a2a) (w 0x10c3d4401f8006 0xc002891b125e 0x8bc081845b1162 0x39c07a893501e6)) (q (w 0x7202cc0050b56 0x2cb438c81ad09d6 0x36842ba83970db6 0x3a8402184850f52) (w 0x1e1c002891b125e 0x7645880030baa 0x16203dc19f0989 0x2dec464801f003a))) (q (q (w 0x1d402d80051232 0x16c072401d8006 0x239a00ec8eb003a 0x7e00188e31a36) (w 0x188448d8d1b0159 0x734132844f0832 0x12444d783c10252 0x23202cc003000a)) (q (w 0x12441e08d1b151e 0x246a02dc003000a 0x7c02d8083800a 0x141e08491135e) (w 0x1d400e80590006 0x14c464401d924a 0x148c00a88fd1162 0xd1c069804c803f))))))))) (q (q (q (q (q (q (q (w 0x23f4458869301ba 0x23ac00f80231236 0x742bf8523000a 0x2ebc1018c42803f) (w 0x17545568a0d0652 0x2a540d486e906a2 0x23240698c4f1572 0x148c00a80831162)) (q (w 0x7c1c7801d0afe 0xfcc458401f91d6 0x7e00e88eb003e 0x39c15084e31265) (w 0x3741a3824f03ce 0x8e00180050796 0x2324026c06b0005 0x3a011c5230046))) (q (q (w 0x19d40e0819f15a2 0x105c20c8069073e 0x9c0e6844f16a6 0x24bc00182650782) (w 0xf0448d80e71a36 0x7400f80050046 0xb4475401d8006 0x7c475801d00e2)) (q (w 0x560198014803b 0x7e01483cf01ba 0x33d43964023803a 0x6a46c086eb0e96) (w 0x1b3c073826508aa 0x8c20d800516f6 0x4246f44023803a 0x9b40b28ea1007e)))) (q (q (q (w 0x86410380c70fce 0x2d3c4b4881b03fe 0x145bd86b707de 0x9e00189251162) (w 0x9c464820d0d75 0x8c48d88b111fa 0x9e00188eb000a 0x9c458884f173d)) (q (w 0x9e01188eb0d26 0xd1c22b82ef1b01 0x39400283bf01ba 0x106c01188eb0d9e) (w 0x142011c01d004e 0xd1c22b809f0dc6 0x1b3c00283cb01ba 0x73401780278006))) (q (q (w 0xfd44c388c88053 0x1b3c013826508aa 0xc47e8693039a 0x73401380e4805b) (w 0x8c00e8029005a 0x7600e80230182 0x6dc08b8b530029 0x1f6c0f8850101ba)) (q (w 0x8e0a98220802b 0x195449a860701e6 0x164428a85e70a7e 0xa62f387aa804f) (w 0x5600e80151191 0x9c45883f31249 0x23240ea87db01ba 0x24bc00a801d11d6))))) (q (q (q (q (w 0x9e4ff88c8802b 0x22a200ac01d002a 0x2bfa016c1e50a6a 0x1adc242834f0bd2) (w 0x22c448d88fd020e 0x26743c08d0511d6 0xc00e80050a92 0x7401380151192)) (q (w 0x29c0e0805e802b 0x10645a9850100d2 0x9940ea8bcd011e 0x1004002827d0fb6) (w 0xbe00a8027803a 0x20dc5e68d4711f9 0x2a3c3ed82650006 0x7400a802f11d6))) (q (q (w 0x1d342e18486802b 0x141bf850104de 0xb2017c3470e56 0xc248899d0322) (w 0x74c05084c4805b 0x1c44a85a68067 0x864103892f0312 0x7ec4b5881b0066)) (q (w 0x3741a383ef005e 0x1cac01388c9003e 0xd4447e81d5005a 0x246c35b88eb002a) (w 0xc00e88b1000a 0x9c2de88c8800f 0x1e0038015003a 0xfd43af89810e59)))) (q (q (q (w 0xaa41ca839b07ae 0x1adc3c084850aee 0xbc59b401f8006 0x76c39580dd0796) (w 0x131407789aa804f 0x140427b80810f9e 0x21430880e71076 0xc09587130e5a)) (q (w 0x16640e1855a805f 0x7c4978a030c0a 0xc12b812b0e26 0x246c01388c911fa) (w 0xc39580050922 0x1c4c12b801e804f 0x246c2be88c9125e 0x54013401f8006))) (q (q (w 0x76c036801d000e 0x1e00e8015000e 0x6aa00ac0491a39 0x1e400388c9119a) (w 0x1a00ec8fd0006 0x502013c6cf02c6 0x40c161876f083a 0x6440e984e303da)) (q (w 0xc36780050922 0x39c13282e505da 0x4c429b80208067 0x4140aa8c230342) (w 0x24bc000827b0c0a 0x93404f8d570dd6 0x35c06e81ab068e 0x1b3c45888c900de)))))) (q (q (q (q (q (w 0x7400380050106 0x643a540018006 0x924073826505da 0x5ca00cc007000a) (w 0x1f7c1bf844700ca 0x1e2c39e8365133e 0x1c4f6838b071a 0x181400380f718ee)) (q (w 0x1b3c0418e0d125e 0x6410089250006 0xc367812b0e26 0x600e80011162) (w 0x6600e80271191 0x249410082490065 0x20c706892f0322 0xc00380050922))) (q (q (w 0x6400e80011162 0x12d4003400191fa 0x1c0238001003a 0x401c88ea8003) (w 0x448640059162 0x3dc06b8040800f 0x14003803d0033 0x343a00ec0011162)) (q (w 0xab400787ed04a2 0x7fc0a28407050e 0x99c2908cfd0592 0x1ae419080f718fe) (w 0x400188b11192 0x22c40038019003a 0x18c4584019800a 0x86003800501ae)))) (q (q (q (w 0xa32013c0010079 0x10c0138321024e 0x8448c891b1192 0x6413f80070582) (w 0x26b400180051162 0xf8400140198002 0x232438b84808043 0x14003843d15ea)) (q (w 0x1c0da800707da 0x22c400e800501ee 0x23f42408e54804f 0x10e41fa82928067) (w 0x4d201cc0030582 0x2c5418187e70756 0xb2443e86010362 0x232419080430072))) (q (q (w 0x121401986430e2e 0xfb448d892f0d6e 0x7401a89bf005a 0x1400c80f70bce) (w 0xc00380270f02 0x1600089ad1162 0x660908cab0479 0x161200ec1290009)) (q (w 0x127432e84e9198a 0x79c127845b020a 0x1adc07380dd067a 0x3a013c003090a) (w 0x1e7c0ad828f0046 0x181428a85950366 0xc002801b0922 0x11410c8a268047))))) (q (q (q (q (w 0x3a016c01d093e 0x22f403e82450f3e 0x15cc2c481691226 0x9424880e70ace) (w 0x39c00c8003000a 0x2f6c13140198ace 0x1410d82250792 0x1eac49740338006)) (q (w 0x93c0ef8dd9004e 0x6448d88c901ba 0x66002801b01d6 0x9e002801b1235) (w 0x24bc47b84850755 0x25a4675802307fe 0x1e046ae80c31186 0x14001858901d6))) (q (q (w 0x8641d58d9c8047 0x2342428a5f12fe 0x232406e802311fa 0x6c248878111d6) (w 0x9c2c480070032 0x23ac3ca80050006 0xdf200cc0010032 0x12742508017050a)) (q (w 0x6344004017803a 0x189c2ee855510ea 0x84c403401b965a 0x362c5d58a5f0756) (w 0xc7c00b84eb0036 0x20d469e8443087a 0x1e041f586b90b12 0x5e001801d090a)))) (q (q (q (w 0xdf2005c00b009d 0x18ac01d85710502 0x74242849d093e 0x3bc081401b8006) (w 0x2c1be8ea103fe 0x5c00d845b1a4e 0x8447e89af125e 0x246c1f58589106a)) (q (w 0x1e0429180eb11d6 0x7424880190d72 0x940738003000a 0xd6a005c005000e) (w 0xd5412a801301b2 0x3aec4a08287051a 0x23ac1f5820d0886 0x2c19086b90a46))) (q (q (w 0xc00e8019000e 0x4e01988c88017 0x1340028e8f0015 0x1400580f10026) (w 0x8840d78caa8017 0x2c4f7859f04da 0x32009c0dd000a 0xa43d685e70a32)) (q (w 0x5e002800b0b3e 0x167c4cc89bf0019 0xeb2006c0050016 0x127451f84e90bde) (w 0x151c2a0845b0a0a 0x12142bb800b0b3e 0x1a00cc0050006 0x1c8c13b401b9186))))))) (q (q (q (q (q (q (w 0x6c47e83d1066a 0x3a242a08543035e 0x7fc0a9814711d6 0x27bc2cf80dd0026) (w 0x5a009c0050016 0x2c13f838f079a 0x179c00c40178002 0x5c45c817f0016)) (q (w 0x12440098919117a 0x74005852304fe 0xf3400640138006 0x1cd432d400d8002) (w 0x8e415d81c70e66 0x57c005859f03fa 0x1ae43044017800a 0x23ac00680170006))) (q (q (w 0x33c450f800f035e 0x26640e88bbd0a8e 0x9f44f780070b3e 0x14005827f0026) (w 0x14075800b0bce 0x2c02e87ac801b 0x2e002800d01e2 0x2c04d400d924a)) (q (w 0x24cc15140138002 0xc127804b0056 0x15c12c4017800a 0x12fc261847d0e5e) (w 0x660058003000a 0x11f417384c1015d 0x6e005800309c6 0x6400d806100f5)))) (q (q (q (w 0xf7c0f88749140e 0x79c0098017001e 0x39c06e824f067a 0xd3c72640178016) (w 0x22ec4778901120a 0xc2cc85a311c2 0xda00cc0050002 0x23aa00dc0e7026e)) (q (w 0x281c01783f516fa 0x73c5c140218006 0x22ec47780191c4a 0xc00283cd11c2) (w 0x2c00980670002 0x232401088fc8033 0x5e00b80130032 0xf0c02a80bd001d))) (q (q (w 0x6600280dd067a 0x8600285990b69 0x3494011c18f0fd1 0x121441a8a3f168a) (w 0x246c49785830a0e 0x8447583eb1192 0x4400d849101f2 0x4c1c78781001e)) (q (w 0x7400380170032 0x1200cc003001a 0x2dc011401b8af2 0x28fc5a28d250047) (w 0x24bc2c18507090a 0x6c24880211236 0x78407c88eb07d6 0x1e0400980070032))))) (q (q (q (q (w 0x3400e8017071e 0x4cc25b40138006 0x5e002804b0b46 0xa543288a030925) (w 0xc50384fb0b46 0x5c0074019800a 0x74c24c8654802f 0x73c50385991406)) (q (w 0x68407f4025800a 0xb400a845b0b5e 0x944978485002b 0x349443c8b2b0fe6) (w 0x51c5a7820702ae 0x1adc2c1834f0022 0x5c48d88fd001e 0x9f404c87950f02))) (q (q (w 0x2c001800d01ba 0x1cc11f400f8002 0x281c03f801914d6 0x6840184011800a) (w 0x180c3f985af005a 0x42c59488791656 0x55c6928507090a 0x2d3c0128219125e)) (q (w 0x246c1a786b70b06 0x7840a9801111fa 0x1e5413e80dd001e 0x2c00680030132) (w 0x2d44464400f8002 0x1dc007801791fa 0x4c4758795000e 0x3c7a000c00b0002)))) (q (q (q (w 0x43c5a281c701f6 0x246c51f84850bde 0x15400885070ada 0x281c3c0810d0786) (w 0x1403b87b50276 0x3e0058003001a 0x1ed4007819311d5 0x10ac0098001000e)) (q (w 0xf7c0f84001800e 0x1e7a007c00b03ce 0x4e00285990c0a 0x3c009801f11f9) (w 0x3e4503801b0922 0x1c03b80010012 0x5200cc00b0006 0x2cac3f187f310ee))) (q (q (w 0xdd40ff82070432 0xd3c35b8583090a 0x4c47e891b125e 0x9f406e80110922) (w 0x3409d80a90f02 0x23ac00b800b0006 0x1dc00080190f6a 0x2d12008c00b000e)) (q (w 0x121451f88350046 0x246c49785830a0e 0x23ac01083eb1192 0x281c00d800f0922) (w 0x2a4004878101f2 0xe3c00380770002 0xc006801d0022 0x35b40a440098016)))))) (q (q (w 0xff41d881cf0846 0x190c58e83c3018e 0x23ac09d8193000a 0x44c1b480090f6a) (w 0x400380770022 0xa000c00b000a 0x3a4002400395ae 0x1674680048013)) (q (w 0x2600080090065 0x24464800311f9 0x8005000e 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h29 h56 h58 h60 h62 h64 h93 h94 h120 h122 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u78 := (R (R (R Z3978 u14 14) u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480832 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,(R u1 Z5 1),(R u1 Z5 1)⟩,Z865,Z1559,(R Z2404 u39 39)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3774,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z973,(R Z1763 u97 97),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z497,Z4067,Z497,Z497⟩,(R u7 Z1149 7),(R u120 Z2057 120),(R (R Z2777 u56 56) u62 62)⟩,⟨(R u7 Z710 7),Z1317,Z2236,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3472,(R u65 Z63 65),(R u65 Z63 65)⟩,Z885,Z1597,(R Z2433 u103 103)⟩,⟨⟨(R u71 Z368 71),Z3942,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1018,(R Z1843 u164 164),Z2636⟩,⟨⟨Z538,Z4133,Z538,Z538⟩,Z1193,(R Z2112 u97 97),(R u120 Z2834 120)⟩,⟨(R u71 Z748 71),(R (R Z1366 u28 28) u155 155),Z2264,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z160,Z3604,Z160,Z160⟩,Z908,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2472⟩,⟨⟨(R u65 Z430 65),Z3991,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1073 u69 69) u93 93),(R u101 Z1892 101),Z2663⟩,⟨⟨Z582,Z4161,Z582,Z582⟩,(R u120 Z1223 120),(R Z2166 u122 122),(R u120 Z2901 120)⟩,⟨(R u78 Z787 78),Z1426,(R u101 Z2304 101),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨Z247,Z3690,Z247,Z247⟩,(R Z943 u3 3),Z1727,(R u57 Z2493 57)⟩,⟨⟨(R u78 Z472 78),Z4019,(R u78 Z472 78),(R u78 Z472 78)⟩,Z1121,(R u101 Z1937 101),(R u37 Z2710 37)⟩,⟨(R u78 Z679 78),(R u121 Z1265 121),Z2220,(R u57 Z2927 57)⟩,⟨Z811,(R (R u29 Z1469 29) u157 157),(R u78 Z2359 78),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R u65 Z21 65),(R u65 Z21 65)⟩,Z871,(R u29 Z1564 29),Z2411⟩,⟨⟨(R u7 Z339 7),Z3816,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z994 u28 28) u148 148),(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2588 u122 122)⟩,⟨⟨Z509,Z4073,Z509,Z509⟩,(R u71 Z1163 71),(R u57 Z2070 57),(R u120 Z2791 120)⟩,⟨(R u7 Z719 7),(R Z1338 u122 122),(R u60 Z2240 60),(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R u65 Z67 65),(R u65 Z67 65)⟩,Z892,(R Z1602 u93 93),Z2439⟩,⟨⟨Z387,Z3951,Z387,Z387⟩,Z1022,Z1857,Z2644⟩,⟨⟨Z546,Z4140,Z546,Z546⟩,(R Z1205 u56 56),Z2135,(R u120 Z2841 120)⟩,⟨Z758,Z1385,(R Z2273 u124 124),(R u57 (R u29 Z3124 29) 57)⟩⟩,⟨⟨⟨Z179,Z3635,Z179,Z179⟩,Z913,Z1641,Z2477⟩,⟨⟨Z443,(R (R Z3997 u62 62) u126 126),Z443,Z443⟩,Z1078,(R u37 Z1906 37),Z2677⟩,⟨Z593,(R u120 Z1227 120),Z2170,(R u120 Z2908 120)⟩,⟨Z794,Z1434,(R u101 Z2313 101),Z3258⟩⟩,⟨⟨⟨(R u78 Z287 78),Z3703,(R u78 Z287 78),(R u78 Z287 78)⟩,Z948,(R Z1734 u33 33),(R Z2511 u33 33)⟩,⟨⟨(R u78 Z478 78),Z4027,(R u78 Z478 78),(R u78 Z478 78)⟩,(R Z1126 u94 94),Z2011,(R u37 Z2719 37)⟩,⟨(R u78 Z687 78),(R u121 Z1277 121),Z2224,(R u121 Z2936 121)⟩,⟨(R u1 Z825 1),(R (R u29 Z1473 29) u157 157),(R u78 Z2370 78),Z3323⟩⟩⟩,⟨⟨⟨⟨Z35,Z3427,Z35,Z35⟩,Z877,(R u29 Z1569 29),Z2418⟩,⟨⟨(R u7 Z343 7),Z3821,(R u7 Z343 7),(R u7 Z343 7)⟩,Z999,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2593 u122 122)⟩,⟨⟨(R Z519 u3 3),Z4105,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1172 71),(R u57 Z2083 57),(R Z2804 u126 126)⟩,⟨(R u7 Z725 7),Z1352,Z2250,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,Z1608,(R Z2457 u176 176)⟩,⟨⟨(R u1 Z398 1),(R (R Z3958 u62 62) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u29 Z1032 29),Z1867,(R u60 Z2649 60)⟩,⟨⟨Z557,Z4146,Z557,Z557⟩,(R u120 Z1212 120),(R (R Z2143 u58 58) u170 170),(R u120 Z2888 120)⟩,⟨Z775,Z1390,(R u37 Z2278 37),Z3211⟩⟩,⟨⟨⟨Z184,Z3651,Z184,Z184⟩,Z921,(R Z1654 u94 94),Z2482⟩,⟨⟨Z455,Z4005,Z455,Z455⟩,Z1089,(R u37 Z1911 37),(R u120 Z2685 120)⟩,⟨Z597,(R u57 (R u29 Z1242 29) 57),(R Z2193 u171 171),(R u57 Z2919 57)⟩,⟨(R u78 Z798 78),(R Z1445 u124 124),(R u101 Z2322 101),Z3262⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3743,(R Z296 u69 69),(R Z296 u69 69)⟩,Z956,Z1750,(R u121 Z2525 121)⟩,⟨⟨Z482,Z4038,Z482,Z482⟩,(R u7 Z1132 7),(R (R Z2034 u39 39) u56 56),(R u101 Z2734 101)⟩,⟨(R u78 Z696 78),Z1296,Z2228,(R u121 Z2940 121)⟩,⟨(R u65 Z843 65),Z1511,Z2383,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3446,(R u1 Z41 1),(R u1 Z41 1)⟩,Z881,Z1585,Z2427⟩,⟨⟨(R u71 Z364 71),Z3854,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1009,Z1822,(R Z2615 u179 179)⟩,⟨⟨Z526,Z4109,Z526,Z526⟩,Z1182,(R u121 Z2100 121),Z2824⟩,⟨(R u71 Z740 71),(R (R Z1362 u28 28) u155 155),Z2256,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z156,Z3547,Z156,Z156⟩,Z904,(R (R Z1627 u28 28) u160 160),Z2463⟩,⟨⟨(R u65 Z415 65),Z3982,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1053,(R u37 Z1876 37),(R u60 Z2656 60)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4152,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1219,Z2154,(R u120 Z2894 120)⟩,⟨(R Z779 u14 14),Z1421,(R u37 Z2287 37),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3666,(R Z188 u67 67),(R Z188 u67 67)⟩,Z932,(R Z1658 u94 94),Z2486⟩,⟨⟨(R Z462 u14 14),Z4011,(R Z462 u14 14),(R Z462 u14 14)⟩,(R Z1097 u150 150),(R u101 Z1933 101),(R Z2697 u124 124)⟩,⟨(R u78 Z626 78),(R u57 Z1250 57),Z2201,(R u57 Z2923 57)⟩,⟨Z802,(R u29 Z1456 29),Z2340,Z3300⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3753,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z966 u67 67),Z1755,Z2541⟩,⟨⟨Z486,Z4044,Z486,Z486⟩,(R u7 Z1141 7),(R u120 Z2053 120),Z2753⟩,⟨(R (R u78 Z703 78) u94 94),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2232,(R u121 Z2944 121)⟩,⟨(R u65 Z853 65),(R u29 Z1555 29),Z2389,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3388,(R u1 Z6 1),(R u1 Z6 1)⟩,Z866,Z1560,(R Z2406 u39 39)⟩,⟨⟨Z334,Z3810,Z334,Z334⟩,Z976,Z1765,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z499,Z4070,Z499,Z499⟩,(R Z1151 u151 151),(R Z2059 u103 103),(R u120 Z2780 120)⟩,⟨(R u7 Z713 7),Z1328,(R u60 Z2237 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R u65 Z64 65),(R u65 Z64 65)⟩,Z887,Z1598,(R Z2434 u103 103)⟩,⟨⟨(R u71 Z369 71),Z3943,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1019,(R Z1844 u164 164),Z2641⟩,⟨⟨(R Z540 u67 67),Z4135,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1194,Z2117,(R u120 Z2836 120)⟩,⟨(R u71 Z749 71),Z1378,Z2267,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,Z909,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2473⟩,⟨⟨(R u65 Z431 65),Z3992,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1075 u69 69) u93 93),(R u101 Z1901 101),(R u60 Z2667 60)⟩,⟨⟨Z588,(R (R Z4167 u62 62) u126 126),Z588,Z588⟩,(R u120 Z1224 120),(R Z2167 u122 122),(R u120 Z2902 120)⟩,⟨(R u78 Z788 78),Z1428,(R u101 Z2307 101),Z3246⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3691,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z944,Z1728,(R u57 Z2497 57)⟩,⟨⟨(R u78 Z473 78),Z4022,(R u78 Z473 78),(R u78 Z473 78)⟩,(R Z1123 u94 94),(R u101 Z1938 101),(R u37 Z2712 37)⟩,⟨(R u78 Z680 78),(R u121 Z1270 121),Z2221,(R u57 Z2928 57)⟩,⟨(R u1 Z814 1),(R (R u29 Z1470 29) u157 157),(R u78 Z2362 78),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,(R u29 Z1565 29),Z2412⟩,⟨⟨(R u7 Z340 7),Z3817,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z995 u28 28) u148 148),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2589 u122 122)⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,(R u71 Z1167 71),(R u57 Z2074 57),(R u120 Z2792 120)⟩,⟨(R u7 Z720 7),(R (R Z1339 u94 94) u122 122),Z2241,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R u65 Z68 65),(R u65 Z68 65)⟩,Z894,(R Z1603 u93 93),Z2444⟩,⟨⟨(R u1 Z389 1),Z3952,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1023,Z1859,Z2645⟩,⟨⟨Z547,Z4141,Z547,Z547⟩,(R Z1206 u56 56),(R (R Z2138 u58 58) u170 170),Z2843⟩,⟨Z764,Z1387,(R Z2274 u124 124),(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z181,Z3644,Z181,Z181⟩,Z914,Z1642,Z2478⟩,⟨⟨Z444,Z3999,Z444,Z444⟩,Z1080,(R u37 Z1907 37),(R u120 Z2679 120)⟩,⟨Z594,(R u120 Z1228 120),Z2183,(R u120 Z2909 120)⟩,⟨(R u78 Z795 78),Z1437,(R u101 Z2316 101),Z3259⟩⟩,⟨⟨⟨(R u78 Z288 78),Z3704,(R u78 Z288 78),(R u78 Z288 78)⟩,Z950,(R Z1735 u33 33),(R u121 Z2516 121)⟩,⟨⟨(R u78 Z479 78),(R (R Z4032 u62 62) u126 126),(R u78 Z479 78),(R u78 Z479 78)⟩,(R Z1127 u94 94),Z2022,(R Z2722 u181 181)⟩,⟨(R u78 Z689 78),(R Z1282 u93 93),Z2225,(R u121 Z2937 121)⟩,⟨(R u1 Z827 1),(R u29 Z1501 29),(R u78 Z2373 78),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3430,(R u1 Z37 1),(R u1 Z37 1)⟩,Z878,Z1571,Z2420⟩,⟨⟨(R u7 Z344 7),Z3823,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1000,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2594⟩,⟨⟨Z522,Z4106,Z522,Z522⟩,(R u71 Z1174 71),(R Z2086 u33 33),Z2806⟩,⟨(R Z728 u143 143),Z1353,Z2251,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z87,Z3524,Z87,Z87⟩,Z901,Z1609,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u1 Z401 1),Z3959,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u29 Z1041 29),Z1868,Z2650⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4147,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1213,Z2145,(R u120 Z2890 120)⟩,⟨Z776,Z1391,(R u37 Z2281 37),Z3225⟩⟩,⟨⟨⟨Z185,Z3661,Z185,Z185⟩,Z922,(R Z1655 u94 94),Z2483⟩,⟨⟨Z456,Z4008,Z456,Z456⟩,Z1091,(R u37 Z1913 37),(R u120 Z2686 120)⟩,⟨Z598,(R u57 Z1244 57),(R Z2194 u171 171),(R u57 Z2920 57)⟩,⟨(R u78 Z799 78),(R u29 Z1448 29),Z2325,Z3263⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3745,(R u7 Z304 7),(R u7 Z304 7)⟩,Z958,Z1752,(R u121 Z2529 121)⟩,⟨⟨(R u78 Z483 78),Z4041,(R u78 Z483 78),(R u78 Z483 78)⟩,(R u7 Z1135 7),(R (R Z2035 u39 39) u56 56),(R u101 Z2736 101)⟩,⟨(R (R u78 Z699 78) u94 94),Z1305,(R u60 Z2229 60),(R u121 Z2941 121)⟩,⟨(R u65 Z845 65),(R (R Z1526 u14 14) u62 62),Z2385,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3449,(R u1 Z43 1),(R u1 Z43 1)⟩,Z882,Z1586,(R Z2429 u103 103)⟩,⟨⟨(R u71 Z365 71),Z3866,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1011,Z1831,(R Z2616 u179 179)⟩,⟨⟨Z529,(R (R Z4112 u62 62) u126 126),Z529,Z529⟩,Z1183,(R u121 Z2102 121),(R (R Z2829 u39 39) u56 56)⟩,⟨(R u71 Z742 71),(R (R Z1363 u28 28) u155 155),Z2258,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z157,Z3550,Z157,Z157⟩,Z905,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2464⟩,⟨⟨(R u65 Z418 65),Z3984,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1056,(R u37 Z1885 37),Z2657⟩,⟨⟨Z577,(R (R Z4156 u62 62) u126 126),Z577,Z577⟩,Z1220,Z2156,(R u120 Z2895 120)⟩,⟨(R Z780 u14 14),Z1422,(R u37 Z2290 37),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3668,(R Z189 u67 67),(R Z189 u67 67)⟩,Z935,Z1712,Z2487⟩,⟨⟨(R u78 Z467 78),(R (R Z4015 u62 62) u126 126),(R u78 Z467 78),(R u78 Z467 78)⟩,(R Z1098 u150 150),(R u101 Z1934 101),Z2700⟩,⟨(R u78 Z629 78),(R u57 Z1251 57),Z2217,(R u57 Z2924 57)⟩,⟨Z803,(R u29 Z1457 29),(R (R Z2353 u14 14) u62 62),(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3754,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z969 u67 67),Z1758,Z2551⟩,⟨⟨Z493,Z4045,Z493,Z493⟩,(R u7 Z1145 7),(R u120 Z2054 120),Z2760⟩,⟨(R (R u78 Z704 78) u94 94),(R (R Z1313 u58 58) u154 154),(R u60 Z2233 60),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z856 65),(R u29 Z1556 29),Z2392,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R u1 Z15 1),(R u1 Z15 1)⟩,Z868,Z1562,(R Z2408 u39 39)⟩,⟨⟨(R u7 Z336 7),Z3811,(R u7 Z336 7),(R u7 Z336 7)⟩,Z982,Z1773,Z2583⟩,⟨⟨Z500,Z4071,Z500,Z500⟩,(R u71 Z1158 71),Z2064,(R u120 Z2783 120)⟩,⟨(R u7 Z714 7),(R (R Z1336 u94 94) u122 122),Z2238,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,Z889,(R Z1600 u93 93),Z2435⟩,⟨⟨(R u71 Z370 71),Z3945,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1020,Z1846,Z2642⟩,⟨⟨(R Z541 u67 67),(R (R Z4138 u62 62) u126 126),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1196,Z2124,(R u120 Z2837 120)⟩,⟨(R u71 Z751 71),Z1381,(R Z2270 u124 124),(R u57 (R u29 Z3118 29) 57)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3632,(R Z162 u3 3),(R Z162 u3 3)⟩,Z910,Z1637,Z2475⟩,⟨⟨Z436,Z3993,Z436,Z436⟩,Z1076,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2674 120)⟩,⟨Z591,Z1225,(R Z2168 u122 122),(R u120 Z2906 120)⟩,⟨Z790,Z1431,(R u101 Z2310 101),Z3251⟩⟩,⟨⟨⟨(R u78 Z284 78),Z3696,(R u78 Z284 78),(R u78 Z284 78)⟩,Z945,Z1729,(R u57 Z2499 57)⟩,⟨⟨Z476,Z4025,Z476,Z476⟩,(R Z1124 u94 94),(R u101 Z1939 101),(R u37 Z2714 37)⟩,⟨(R u78 Z683 78),(R u121 Z1271 121),Z2222,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u1 Z817 1),(R (R u29 Z1471 29) u157 157),Z2366,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3424,(R u65 Z31 65),(R u65 Z31 65)⟩,Z875,(R u29 Z1566 29),Z2414⟩,⟨⟨(R u7 Z341 7),Z3818,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z996 u28 28) u148 148),Z1799,(R Z2591 u122 122)⟩,⟨⟨(R Z514 u3 3),(R (R Z4077 u62 62) u126 126),(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1169 71),(R u57 Z2076 57),(R u120 Z2795 120)⟩,⟨(R u7 Z722 7),(R (R Z1340 u94 94) u122 122),(R u60 Z2242 60),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R u65 Z69 65),(R u65 Z69 65)⟩,Z895,(R Z1605 u93 93),Z2450⟩,⟨⟨(R u1 Z392 1),Z3953,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u29 Z1025 29),Z1865,Z2646⟩,⟨⟨Z548,Z4142,Z548,Z548⟩,Z1209,(R (R Z2140 u58 58) u170 170),Z2850⟩,⟨Z765,Z1388,(R Z2275 u124 124),(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z182,Z3645,Z182,Z182⟩,Z917,Z1650,Z2479⟩,⟨⟨Z450,Z4000,Z450,Z450⟩,Z1081,(R u37 Z1908 37),(R u120 Z2680 120)⟩,⟨Z595,Z1235,Z2188,(R u120 Z2910 120)⟩,⟨(R u78 Z796 78),(R Z1442 u124 124),(R u101 Z2317 101),Z3260⟩⟩,⟨⟨⟨(R u78 Z290 78),Z3706,(R u78 Z290 78),(R u78 Z290 78)⟩,Z952,(R Z1737 u33 33),(R u121 Z2519 121)⟩,⟨⟨Z480,Z4033,Z480,Z480⟩,(R Z1128 u94 94),Z2026,(R u101 Z2729 101)⟩,⟨(R u78 Z691 78),Z1288,(R u60 Z2226 60),(R u121 Z2938 121)⟩,⟨(R Z833 u145 145),(R u29 Z1502 29),(R Z2376 u126 126),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3443,(R u1 Z38 1),(R u1 Z38 1)⟩,Z879,Z1572,Z2421⟩,⟨⟨(R Z360 u136 136),Z3824,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1002,Z1818,Z2607⟩,⟨⟨Z523,Z4107,Z523,Z523⟩,(R u71 Z1175 71),(R u121 Z2093 121),Z2817⟩,⟨(R u71 Z736 71),Z1355,Z2253,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z141,Z3545,Z141,Z141⟩,Z902,Z1614,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u1 Z402 1),Z3980,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1046 u5 5),Z1869,Z2651⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4148,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R u120 Z1215 120),Z2150,(R u120 Z2891 120)⟩,⟨Z777,Z1392,(R u37 Z2284 37),Z3226⟩⟩,⟨⟨⟨Z186,Z3663,Z186,Z186⟩,Z924,(R Z1656 u94 94),Z2484⟩,⟨⟨Z460,Z4009,Z460,Z460⟩,Z1093,(R u37 Z1915 37),Z2689⟩,⟨Z599,(R u57 Z1245 57),(R Z2195 u171 171),(R u57 Z2921 57)⟩,⟨(R u78 Z800 78),(R u29 Z1449 29),Z2329,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3746,(R u7 Z305 7),(R u7 Z305 7)⟩,Z961,Z1753,(R u121 Z2532 121)⟩,⟨⟨(R u78 Z484 78),Z4042,(R u78 Z484 78),(R u78 Z484 78)⟩,(R u7 Z1137 7),(R u120 Z2049 120),(R u101 Z2742 101)⟩,⟨(R (R u78 Z701 78) u94 94),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2230,(R u121 Z2942 121)⟩,⟨(R u65 Z849 65),Z1553,Z2386,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3469,(R u1 Z44 1),(R u1 Z44 1)⟩,Z883,Z1588,(R Z2430 u103 103)⟩,⟨⟨(R u71 Z366 71),Z3868,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1016,(R Z1839 u164 164),(R Z2618 u179 179)⟩,⟨⟨Z531,Z4113,Z531,Z531⟩,Z1184,(R u121 Z2106 121),(R (R Z2830 u39 39) u56 56)⟩,⟨(R u71 Z745 71),(R (R Z1364 u28 28) u155 155),Z2260,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z158,Z3599,Z158,Z158⟩,Z906,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2466⟩,⟨⟨(R u65 Z422 65),Z3987,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1070 u69 69) u93 93),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 Z2661 60)⟩,⟨⟨Z579,Z4157,Z579,Z579⟩,(R u120 Z1221 120),Z2158,(R u120 Z2896 120)⟩,⟨(R Z782 u14 14),Z1423,(R u37 Z2291 37),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3670,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z938 u3 3),Z1724,Z2488⟩,⟨⟨Z469,Z4016,Z469,Z469⟩,(R Z1100 u150 150),(R u101 Z1935 101),(R u37 Z2703 37)⟩,⟨(R u78 Z632 78),(R u57 (R u29 Z1253 29) 57),Z2218,(R u57 Z2925 57)⟩,⟨Z804,(R u29 Z1462 29),(R (R Z2354 u14 14) u62 62),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3756,(R u71 Z321 71),(R u71 Z321 71)⟩,Z970,(R Z1760 u97 97),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z494,(R (R Z4048 u62 62) u126 126),Z494,Z494⟩,(R u7 Z1146 7),Z2055,Z2772⟩,⟨Z705,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2234,Z2999⟩,⟨Z859,(R u29 Z1557 29),Z2394,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3412,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z869,Z1563,Z2409⟩,⟨⟨(R u7 Z338 7),Z3813,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z992 u28 28) u148 148),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2586⟩,⟨⟨Z503,Z4072,Z503,Z503⟩,(R u71 Z1161 71),(R u57 Z2067 57),Z2786⟩,⟨(R u7 Z716 7),(R (R Z1337 u94 94) u122 122),(R u60 Z2239 60),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,Z891,(R Z1601 u93 93),Z2437⟩,⟨⟨Z386,Z3948,Z386,Z386⟩,Z1021,Z1852,Z2643⟩,⟨⟨(R Z545 u67 67),Z4139,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1199,Z2126,(R u120 Z2839 120)⟩,⟨Z754,Z1384,(R Z2272 u124 124),(R u57 (R u29 Z3123 29) 57)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3633,(R Z163 u3 3),(R Z163 u3 3)⟩,Z911,Z1638,Z2476⟩,⟨⟨Z440,Z3994,Z440,Z440⟩,Z1077,Z1905,Z2676⟩,⟨Z592,(R u120 Z1226 120),(R Z2169 u122 122),(R u120 Z2907 120)⟩,⟨Z791,Z1432,(R u101 Z2311 101),Z3257⟩⟩,⟨⟨⟨Z286,Z3701,Z286,Z286⟩,Z947,Z1732,(R u57 Z2503 57)⟩,⟨⟨(R u78 Z477 78),Z4026,(R u78 Z477 78),(R u78 Z477 78)⟩,Z1125,Z1957,(R u37 Z2716 37)⟩,⟨(R u78 Z685 78),(R u121 Z1276 121),Z2223,(R u121 Z2935 121)⟩,⟨(R u1 Z823 1),(R (R u29 Z1472 29) u157 157),(R u78 Z2368 78),Z3322⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3425,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z876,(R u29 Z1568 29),Z2415⟩,⟨⟨(R u7 Z342 7),Z3820,(R u7 Z342 7),(R u7 Z342 7)⟩,Z997,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2592 u122 122)⟩,⟨⟨(R Z515 u3 3),Z4078,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1171 71),(R u57 Z2080 57),Z2798⟩,⟨(R u7 Z723 7),Z1341,(R u60 Z2243 60),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,Z1606,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u1 Z396 1),Z3954,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u29 Z1028 29),Z1866,Z2647⟩,⟨⟨Z551,(R (R Z4145 u62 62) u126 126),Z551,Z551⟩,Z1210,(R (R Z2141 u58 58) u170 170),(R Z2858 u103 103)⟩,⟨Z768,Z1389,Z2276,(R (R Z3155 u93 93) u126 126)⟩⟩,⟨⟨⟨Z183,Z3647,Z183,Z183⟩,Z919,(R Z1653 u94 94),Z2480⟩,⟨⟨Z454,Z4002,Z454,Z454⟩,Z1087,(R u37 Z1910 37),Z2683⟩,⟨Z596,(R u57 Z1239 57),(R Z2191 u171 171),(R u120 Z2911 120)⟩,⟨(R u78 Z797 78),(R Z1444 u124 124),(R u101 Z2320 101),Z3261⟩⟩,⟨⟨⟨(R u78 Z293 78),Z3742,(R u78 Z293 78),(R u78 Z293 78)⟩,Z954,Z1749,(R u121 Z2523 121)⟩,⟨⟨Z481,Z4035,Z481,Z481⟩,Z1129,Z2029,(R u101 Z2732 101)⟩,⟨(R u78 Z693 78),Z1294,Z2227,(R u121 Z2939 121)⟩,⟨(R u65 Z840 65),(R u29 Z1505 29),Z2382,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3445,(R u1 Z39 1),(R u1 Z39 1)⟩,Z880,Z1584,Z2424⟩,⟨⟨(R u71 Z361 71),Z3825,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1008,Z1819,Z2613⟩,⟨⟨Z525,Z4108,Z525,Z525⟩,Z1177,(R u121 Z2096 121),Z2821⟩,⟨(R u71 Z739 71),Z1358,Z2254,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z155,Z3546,Z155,Z155⟩,Z903,Z1620,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z410 u137 137),Z3981,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1050,Z1870,(R u60 Z2655 60)⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R (R Z4151 u62 62) u126 126),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u120 Z1217 120),Z2152,(R u120 Z2893 120)⟩,⟨Z778,Z1393,(R u37 Z2285 37),Z3231⟩⟩,⟨⟨⟨Z187,Z3665,Z187,Z187⟩,Z926,Z1657,Z2485⟩,⟨⟨(R Z461 u14 14),Z4010,(R Z461 u14 14),(R Z461 u14 14)⟩,Z1094,(R u101 Z1932 101),(R u120 Z2692 120)⟩,⟨(R (R Z621 u5 5) u14 14),(R u57 (R u29 Z1248 29) 57),Z2198,(R u57 Z2922 57)⟩,⟨Z801,(R u29 Z1451 29),Z2330,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3752,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z964 u67 67),Z1754,(R Z2537 u97 97)⟩,⟨⟨(R u78 Z485 78),Z4043,(R u78 Z485 78),(R u78 Z485 78)⟩,(R u7 Z1139 7),(R u120 Z2051 120),Z2748⟩,⟨(R (R u78 Z702 78) u94 94),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u60 Z2231 60),(R u121 Z2943 121)⟩,⟨(R u65 Z851 65),(R u29 Z1554 29),Z2388,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3471,(R u1 Z45 1),(R u1 Z45 1)⟩,Z884,Z1589,(R Z2432 u103 103)⟩,⟨⟨(R u71 Z367 71),Z3940,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1017,(R Z1842 u164 164),(R Z2619 u179 179)⟩,⟨⟨Z535,Z4132,Z535,Z535⟩,Z1187,(R u121 Z2109 121),(R u120 Z2833 120)⟩,⟨(R u71 Z746 71),(R (R Z1365 u28 28) u155 155),Z2262,Z3105⟩⟩,⟨⟨⟨Z159,Z3601,Z159,Z159⟩,Z907,(R (R Z1630 u64 64) u160 160),Z2468⟩,⟨⟨(R u65 Z424 65),Z3990,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1072 u69 69),(R u101 Z1891 101),(R u60 Z2662 60)⟩,⟨⟨Z581,(R (R Z4160 u62 62) u126 126),Z581,Z581⟩,Z1222,(R Z2164 u122 122),(R u120 Z2900 120)⟩,⟨(R u78 Z785 78),Z1425,(R Z2299 u173 173),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3689,(R Z191 u67 67),(R Z191 u67 67)⟩,(R Z940 u3 3),Z1726,(R u57 Z2490 57)⟩,⟨⟨Z470,Z4017,Z470,Z470⟩,Z1108,(R u101 Z1936 101),(R u37 Z2706 37)⟩,⟨(R (R Z651 u69 69) u93 93),(R u57 (R u29 Z1254 29) 57),Z2219,(R u57 Z2926 57)⟩,⟨Z809,(R (R u29 Z1468 29) u157 157),Z2356,Z3317⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3757,(R u71 Z330 71),(R u71 Z330 71)⟩,Z971,(R Z1761 u97 97),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z496,Z4049,Z496,Z496⟩,(R u7 Z1148 7),(R u120 Z2056 120),(R Z2776 u56 56)⟩,⟨(R u7 Z707 7),Z1316,(R u60 Z2235 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z864,Z1558,Z2401,Z3385⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
