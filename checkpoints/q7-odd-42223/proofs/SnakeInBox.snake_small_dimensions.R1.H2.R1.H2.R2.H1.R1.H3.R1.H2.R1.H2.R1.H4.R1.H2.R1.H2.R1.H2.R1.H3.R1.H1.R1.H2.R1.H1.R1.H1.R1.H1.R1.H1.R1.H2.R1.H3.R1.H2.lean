import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1857798 : Store4 := (node (node (node (node (node (lf 155653) (lf 12752224443) (lf 598057) (lf 85772107743256)) (node (lf 46731190542357) (lf 565315) (lf 8389615723) (lf 12080144436)) (node (lf 12819095707) (lf 62128917192721) (lf 3178761) (lf 16913129596)) (node (lf 62126769446957) (lf 53332555767837) (lf 3375445) (lf 62126769446957))) (node (node (lf 40133852209157) (lf 106115557138589) (lf 62129722466349) (lf 139648178307096)) (node (lf 47830433718291) (lf 14362984647) (lf 141304224522429) (lf 116560715481146)) (node (lf 29140078370853) (lf 1531274456545771540) (lf 3277079) (lf 138553498501216)) (node (lf 132504104607913) (lf 121510330736797) (lf 3440993) (lf 132504104607913))) (node (node (lf 112710479126669) (lf 69823350956079) (lf 69826438291503) (lf 139648446742556)) (node (lf 119307280507017) (lf 5436448837) (lf 140203706269886) (lf 138551351017536)) (node (lf 11812544648) (lf 122060287959190) (lf 3457325) (lf 11812544648)) (node (lf 12349513876) (lf 140202833862871) (lf 3449251) (lf 12349513876))) (node (node (lf 10035389090457605734408) (lf 140200551866527) (lf 974899) (lf 98967589650476)) (node (lf 1279072873654419468) (lf 15906480269) (lf 17248821441) (lf 123158724870216)) (node (lf 1062952877965025420) (lf 1794139) (lf 3473729) (lf 1062952877965025420)) (node (lf 1515673) (lf 123710025179297) (lf 10469212167) (lf 1515673)))) (node (node (node (lf 2483101701) (lf 12752216218) (lf 7449960491) (lf 102264782405656)) (node (lf 29139004465157) (lf 46734412161093) (lf 8523833435) (lf 116560312827956)) (node (lf 106113677910173) (lf 132505178579089) (lf 3195149) (lf 123159530176596)) (node (lf 91882494582086001678942224) (lf 68725718556749) (lf 3539285) (lf 91882494582086001678942224))) (node (node (lf 79791760605864921497911300) (lf 139101174472861) (lf 139104396091565) (lf 102265050841116)) (node (lf 14429659287) (lf 44535120453641) (lf 139104060407996) (lf 131953878499386)) (node (lf 3557105701) (lf 120960776315076) (lf 3424537) (lf 17046683750)) (node (lf 3557187603) (lf 9298167940976811344028) (lf 3424613) (lf 3557187603))) (node (node (lf 647215) (lf 11732696719070832476190) (lf 1974385) (lf 105564391079976)) (node (lf 32437673631771) (lf 6241755205) (lf 141304359002305) (lf 1695811)) (node (lf 58827831877675) (lf 119311441764553) (lf 3424565) (lf 58827831877675)) (node (lf 12752191638) (lf 140202699579551) (lf 3391869) (lf 12752191638))) (node (node (lf 11879587985) (lf 175926223028272) (lf 1666398940255895602) (lf 109962706092076)) (node (lf 8117414157133615939732) (lf 647239) (lf 3227907) (lf 139651399532616)) (node (lf 7449485359) (lf 14832853147) (lf 3342663) (lf 7449485359)) (node (lf 12416622745) (lf 565285) (lf 12482723847) (lf 12416622745)))) (node (node (node (lf 4630814725) (lf 139101174472891) (lf 68727060930667) (lf 10201194520)) (node (lf 117108525703317) (lf 117111747322053) (lf 2072701) (lf 131953475846196)) (node (lf 88521223381137) (lf 5839167571) (lf 3211535) (lf 139652204838996)) (node (lf 106114751783081) (lf 139103053766869) (lf 3490135) (lf 106114751783081))) (node (node (lf 110512261243017) (lf 139100905906333) (lf 131957301805228) (lf 10469629980)) (node (lf 1261021641035644936) (lf 972888033719779464) (lf 14093884496544902529086) (lf 109964048269376)) (node (lf 10773132750418941878276) (lf 990910679573102740) (lf 3277083) (lf 10773132750418941878276)) (node (lf 169328347856932) (lf 69825498701915) (lf 3285391) (lf 169328347856932))) (node (node (lf 113261375897744) (lf 140200686117051) (lf 13577312605488510795824) (lf 13892911144)) (node (lf 10404369013426501148690) (lf 7315496973) (lf 141304358904033) (lf 835651)) (node (lf 11068532859376786292772) (lf 14564384921) (lf 3359035) (lf 11068532859376786292772)) (node (lf 12953526453) (lf 53332690051153) (lf 3539325) (lf 12953526453))) (node (node (lf 1812127763) (lf 175926223028272) (lf 17248755897) (lf 117659287601196)) (node (lf 4228112411) (lf 1695943) (lf 3293443) (lf 14362992726)) (node (lf 12819243183) (lf 53332555817045) (lf 3260747) (lf 12819243183)) (node (lf 12416524441) (lf 925799) (lf 1695751) (lf 12416524441)))) (node (node (node (lf 581639) (lf 103916399599773) (lf 7584194637) (lf 123155503644696)) (node (lf 116558702772373) (lf 56630687899719) (lf 1711436586065690716) (lf 12482797626)) (node (lf 123708011454609) (lf 5839151123) (lf 3326223) (lf 138552827412566)) (node (lf 132503030833321) (lf 139103322218701) (lf 3318163) (lf 132503030833321))) (node (node (lf 9887797112474236461060) (lf 1564735) (lf 69826572574823) (lf 123155772080156)) (node (lf 153933305790472) (lf 1695949) (lf 141304358756543) (lf 117660629778496)) (node (lf 26940786647049) (lf 12618104419007622332438) (lf 3522845) (lf 26940786647049)) (node (lf 169328347742228) (lf 69825364451415) (lf 3359091) (lf 169328347742228))) (node (node (lf 5435957261) (lf 12819325103) (lf 1153054011731607728) (lf 11275124776)) (node (lf 1286173) (lf 14832738501) (lf 141304224686305) (lf 13422420040)) (node (lf 129754989985965) (lf 15101272265) (lf 3350935) (lf 129754989985965)) (node (lf 12953526441) (lf 193520556818512) (lf 3441023) (lf 12953526441))) (node (node (lf 29139004465171) (lf 9445602264933595545776) (lf 1769656) (lf 138550008840236)) (node (lf 6375858207) (lf 53331750395977) (lf 3416479) (lf 1695846)) (node (lf 62126769446959) (lf 51133398294557) (lf 3211601) (lf 62126769446959)) (node (lf 67624193450011) (lf 7584145449) (lf 835591) (lf 67624193450011))))) (node (node (node (node (lf 1161964988953313284) (lf 104466222637210) (lf 7583899689) (lf 92369177608216)) (node (lf 29138736029701) (lf 581699) (lf 8389615707) (lf 109963242962996)) (node (lf 14966579355) (lf 101553901283135817486237712) (lf 3227913) (lf 17046683727)) (node (lf 35737416572945) (lf 68725987057741) (lf 3391829) (lf 35737416572945))) (node (node (lf 22541666230281) (lf 139101174472885) (lf 8389501005) (lf 92369446043676)) (node (lf 47830836387863) (lf 1646665) (lf 140754468831452) (lf 117660227125306)) (node (lf 24741763391493) (lf 1531270608053633044) (lf 3293463) (lf 139653010145376)) (node (lf 132503030800529) (lf 139103053717661) (lf 3490145) (lf 132503030800529))) (node (node (lf 112711552966797) (lf 69823350956063) (lf 110620845065368920025317422) (lf 94569274638376)) (node (lf 119309428007061) (lf 6241787981) (lf 17249067261) (lf 139650862661696)) (node (lf 12349415560) (lf 118761685827734) (lf 3178801) (lf 12349415560)) (node (lf 12819308695) (lf 140202833862815) (lf 3187075) (lf 12819308695))) (node (node (lf 10805715085) (lf 17114325167) (lf 1007699) (lf 102266124582956)) (node (lf 121506840682651) (lf 8707854109071898083468) (lf 3162371) (lf 13422608456)) (node (lf 1433647) (lf 6241869851) (lf 3506497) (lf 1433647)) (node (lf 12953526453) (lf 9445746397716005191840) (lf 11274616839) (lf 12953526453)))) (node (node (node (lf 4630585349) (lf 106115557187765) (lf 13355992209000642732074) (lf 105563317338136)) (node (lf 46732801187861) (lf 5704851525) (lf 8523833403) (lf 117659824472116)) (node (lf 123705863954589) (lf 132506252353737) (lf 3244301) (lf 14227914836)) (node (lf 97318524526761) (lf 51132995575837) (lf 3359063) (lf 97318524526761))) (node (node (lf 92919001391241) (lf 103915996946589) (lf 132507057627309) (lf 105563585773596)) (node (lf 14429708439) (lf 44535120437257) (lf 2089087) (lf 138550948364346)) (node (lf 29140078338053) (lf 120960776315028) (lf 3490073) (lf 138554572243056)) (node (lf 1482805) (lf 9298167940976408625308) (lf 3359079) (lf 1482805))) (node (node (lf 9961593105864873607174) (lf 12953575611) (lf 7584210993) (lf 11274838056)) (node (lf 32437539397651) (lf 7315497029) (lf 17249067249) (lf 14227767363)) (node (lf 1342130966160048171) (lf 14564384981) (lf 3473717) (lf 1342130966160048171)) (node (lf 1507478) (lf 8265145767599913156766) (lf 3416479) (lf 1507478))) (node (node (lf 7674638256168252833928) (lf 175926223028272) (lf 8523800679) (lf 11543371820)) (node (lf 8117414155484147122316) (lf 778319) (lf 3252619) (lf 14227767375)) (node (lf 4228243499) (lf 14967070875) (lf 3162443) (lf 4228243499)) (node (lf 106115288604825) (lf 7315431461) (lf 12885426183) (lf 106115288604825)))) (node (node (node (lf 73735) (lf 103916399665325) (lf 8389501035) (lf 13892780056)) (node (lf 117110136316053) (lf 13691846853) (lf 1711436586065690716) (lf 138550545711156)) (node (lf 106113677893777) (lf 6107603027) (lf 3244303) (lf 123159664394326)) (node (lf 132503030849705) (lf 121510733455517) (lf 3539287) (lf 132503030849705))) (node (node (lf 92369178460297) (lf 7084401006900703232156) (lf 138554371571884) (lf 13892812828)) (node (lf 1261021641035644936) (lf 972891882211819656) (lf 14093884496544902398014) (lf 12885549120)) (node (lf 1324083581899038726) (lf 1761367) (lf 3326235) (lf 1324083581899038726)) (node (lf 169328347856916) (lf 69825498701911) (lf 3309935) (lf 169328347856916))) (node (node (lf 1187857) (lf 12953575599) (lf 132507192107217) (lf 116559507521576)) (node (lf 102815008792731) (lf 14027432133) (lf 17249050865) (lf 16107044931)) (node (lf 11068532857727317475340) (lf 15101272277) (lf 3244351) (lf 11068532857727317475340)) (node (lf 12416622761) (lf 1585320401457348688) (lf 3359103) (lf 12416622761))) (node (node (lf 1220629) (lf 21475369008) (lf 2097368) (lf 123156845821996)) (node (lf 6375596059) (lf 1827023) (lf 3318163) (lf 15033172047)) (node (lf 1450033) (lf 68725987057755) (lf 3293515) (lf 1450033)) (node (lf 1531963) (lf 843849) (lf 14227767303) (lf 1531963)))) (node (node (node (lf 1122313) (lf 139100906021037) (lf 7584194605) (lf 10201382936)) (node (lf 116560313385109) (lf 98531217785703672605851654) (lf 1711436586065690716) (lf 109963645616186)) (node (lf 8265006124671624773784) (lf 102157552558725185994768402) (lf 3457297) (lf 139652339056726)) (node (lf 106114751766673) (lf 123709890863261) (lf 3342687) (lf 106114751766673))) (node (node (lf 9887797121270329483268) (lf 35738356244527) (lf 69826572574767) (lf 10469818396)) (node (lf 153933305774088) (lf 1794253) (lf 140754603065566) (lf 123158187999296)) (node (lf 3288670217) (lf 12618104422856248573974) (lf 3309861) (lf 3288670217)) (node (lf 103916265447573) (lf 69825364418591) (lf 3391859) (lf 103916265447573))) (node (node (lf 3288473609) (lf 12819325087) (lf 1153054011597390000) (lf 131952670539816)) (node (lf 1279038238836817932) (lf 15906480325) (lf 141304224686273) (lf 13893173320)) (node (lf 129754184654988) (lf 15101272217) (lf 3375425) (lf 129754184654988)) (node (lf 1581241) (lf 193520556802128) (lf 3506559) (lf 1581241))) (node (node (lf 46732801122323) (lf 9445602264933595545760) (lf 17181638840) (lf 139649520484396)) (node (lf 10805829783) (lf 62128917192781) (lf 3449251) (lf 16107044943)) (node (lf 35737416605737) (lf 68725718605853) (lf 3260753) (lf 35737416605737)) (node (lf 11585104751532957909034) (lf 6912811049) (lf 16107044871) (lf 11585104751532957909034))))) (node (node (node (node (lf 872488965) (lf 104466222637210) (lf 7449976939) (lf 94568200896536)) (node (lf 46730922074117) (lf 680003) (lf 8389615675) (lf 12080242740)) (node (lf 12819095703) (lf 132505178579145) (lf 3326217) (lf 17047347326)) (node (lf 62126769446953) (lf 53332555702301) (lf 3424597) (lf 62126769446953))) (node (node (lf 40133852274697) (lf 106115557073053) (lf 8389500973) (lf 94568469331996)) (node (lf 10256777031044682629126) (lf 44535120453701) (lf 140754468831420) (lf 123157785346106)) (node (lf 3020234789) (lf 12544200348022960848916) (lf 3375385) (lf 16107044966)) (node (lf 7084346957107568115856) (lf 139103053652125) (lf 3514795) (lf 7084346957107568115856))) (node (node (lf 253969) (lf 69823216705583) (lf 140203907735727) (lf 98967321215016)) (node (lf 7969822190145161560200) (lf 7315529805) (lf 141304359002353) (lf 13422362691)) (node (lf 101166882300040) (lf 122060220711062) (lf 3375413) (lf 101166882300040)) (node (lf 12752191638) (lf 140202699612375) (lf 3219847) (lf 12752191638))) (node (node (lf 10805715081) (lf 17114325151) (lf 1007667) (lf 105564659515436)) (node (lf 121508719730843) (lf 1695823) (lf 3187075) (lf 131954818023496)) (node (lf 3288719403) (lf 6376087579) (lf 3522881) (lf 3288719403)) (node (lf 101716973658265) (lf 9445746397715736690848) (lf 11543085063) (lf 101716973658265)))) (node (node (node (lf 2483134469) (lf 106115557187757) (lf 1941613) (lf 10201096216)) (node (lf 46732801122309) (lf 5704884293) (lf 8255266875) (lf 123157382692916)) (node (lf 106113677910169) (lf 132505178546321) (lf 3326221) (lf 131955623329876)) (node (lf 106114751783085) (lf 68725718556701) (lf 3408215) (lf 106114751783085))) (node (node (lf 110511187435657) (lf 139100905971885) (lf 139104127393965) (lf 10469531676)) (node (lf 117658348617879) (lf 7969930299079227113608) (lf 69826975096895) (lf 139650460008506)) (node (lf 3557138469) (lf 118761551593620) (lf 3522841) (lf 139654083887216)) (node (lf 29140480991253) (lf 1826911) (lf 3441003) (lf 29140480991253))) (node (node (lf 1302673) (lf 106115691405487) (lf 62129856716849) (lf 109962437656616)) (node (lf 50031738724379) (lf 5167947789) (lf 17249067233) (lf 14362001475)) (node (lf 1417261) (lf 15101272279) (lf 3506485) (lf 1417261)) (node (lf 12752191638) (lf 9371954918371161129118) (lf 3441021) (lf 12752191638))) (node (node (lf 1812111379) (lf 21475369022) (lf 8523800663) (lf 13892943916)) (node (lf 8117414157133615890572) (lf 909391) (lf 3260675) (lf 14228774996)) (node (lf 7449468971) (lf 122060556427418) (lf 3195211) (lf 7449468971)) (node (lf 12953526441) (lf 195720318058532) (lf 13422362631) (lf 12953526441)))) (node (node (node (lf 188423) (lf 103916399665309) (lf 68726792478765) (lf 116558433779736)) (node (lf 117110136348821) (lf 14228717765) (lf 208915598884972) (lf 139650057355316)) (node (lf 123705863938193) (lf 5704933395) (lf 3260687) (lf 14362132566)) (node (lf 106114751766697) (lf 139103053766813) (lf 3211615) (lf 106114751766697))) (node (node (lf 109961364504713) (lf 9298023808194401697964) (lf 1957999) (lf 116558702215196)) (node (lf 153933305790484) (lf 972891882211803272) (lf 14093884496544365527102) (lf 13893107776)) (node (lf 1384489) (lf 12618104422856248672326) (lf 3391773) (lf 1384489)) (node (lf 1387137825643986964) (lf 53332690001951) (lf 3457393) (lf 1387137825643986964))) (node (node (lf 1140957193) (lf 12953575583) (lf 1153054011731837136) (lf 117659019165736)) (node (lf 120409073885339) (lf 14832771277) (lf 17249050849) (lf 16912449603)) (node (lf 11068532859376786243596) (lf 14564368585) (lf 3277119) (lf 11068532859376786243596)) (node (lf 12416622745) (lf 1585320401457348688) (lf 3383707) (lf 12416622745))) (node (node (lf 29138736029715) (lf 106115691421873) (lf 2097336) (lf 11543560236)) (node (lf 4228112407) (lf 1958095) (lf 3326211) (lf 15034081376)) (node (lf 35737416622125) (lf 53332555816989) (lf 3342667) (lf 35737416622125)) (node (lf 34638576115739) (lf 843817) (lf 14362001415) (lf 34638576115739)))) (node (node (node (lf 13745036271621) (lf 139100906021021) (lf 68727060930637) (lf 131951596797976)) (node (lf 116560313417877) (lf 117661570236615) (lf 208915598770268) (lf 12482895930)) (node (lf 8265006124671624741008) (lf 1744981) (lf 3211543) (lf 15033221216)) (node (lf 132503030833297) (lf 139103322218653) (lf 3375457) (lf 132503030833297))) (node (node (lf 9887797121271134789636) (lf 35738356244511) (lf 69826438324327) (lf 131951865233436)) (node (lf 119307280507029) (lf 14631420108) (lf 140754603065534) (lf 12885737536)) (node (lf 101166882300040) (lf 122060287959238) (lf 3211559) (lf 101166882300040)) (node (lf 12617973941) (lf 105785658223678075989245982) (lf 3424627) (lf 12617973941))) (node (node (lf 5435957257) (lf 17114325179) (lf 1007735) (lf 138549740404776)) (node (lf 1279072873654468628) (lf 13758931085) (lf 17248952545) (lf 116561655005256)) (node (lf 1062952877965025420) (lf 14564270233) (lf 3408193) (lf 1062952877965025420)) (node (lf 12416524441) (lf 141302345490653) (lf 3539327) (lf 12416524441))) (node (node (lf 15944596496389) (lf 9445602264933327044768) (lf 17181638840) (lf 102266661453876)) (node (lf 12819112095) (lf 62128917192777) (lf 3514795) (lf 16107823216)) (node (lf 62125695672361) (lf 53332555767885) (lf 3342673) (lf 62125695672361)) (node (lf 11585104751532957909018) (lf 925769) (lf 16912449543) (lf 11585104751532957909018))))) (node (node (node (node (lf 1409359877) (lf 12617998490) (lf 7315742763) (lf 98966247473176)) (node (lf 46732801155093) (lf 1613893) (lf 8523833451) (lf 13893009460)) (node (lf 88521357631641) (lf 132506252353741) (lf 3178765) (lf 117661971955796)) (node (lf 62126769446929) (lf 68725987057693) (lf 3490133) (lf 62126769446929))) (node (node (lf 40134926082057) (lf 139101174472877) (lf 139104396091597) (lf 98966515908636)) (node (lf 10671562903) (lf 40136939708425) (lf 140754468700348) (lf 12483084346)) (node (lf 29139809902597) (lf 1531274456545656852) (lf 3408153) (lf 16912449638)) (node (lf 3959857203) (lf 8265136760400524181660) (lf 3539297) (lf 3959857203))) (node (node (lf 385055) (lf 69823216705567) (lf 131957436039342) (lf 102265856147496)) (node (lf 1269787) (lf 5436448781) (lf 141304359002337) (lf 647235)) (node (lf 101166882300040) (lf 123709622509781) (lf 3391797) (lf 101166882300040)) (node (lf 1556664) (lf 140202699612319) (lf 3375485) (lf 1556664))) (node (node (lf 11879456905) (lf 1581121) (lf 679987) (lf 11543273516)) (node (lf 103914654638229) (lf 663631) (lf 3195139) (lf 138551887888456)) (node (lf 4228259887) (lf 14967087323) (lf 3227975) (lf 4228259887)) (node (lf 12416622761) (lf 9445746396616225063072) (lf 12080021511) (lf 12416622761)))) (node (node (node (lf 4630618117) (lf 106115557187741) (lf 7584194667) (lf 109961363914776)) (node (lf 99516339658901) (lf 5704818693) (lf 8255135803) (lf 12080431156)) (node (lf 123708011454623) (lf 132506252353681) (lf 3162383) (lf 138552693194836)) (node (lf 132503030849709) (lf 68725718491165) (lf 3424599) (lf 132503030849709))) (node (node (lf 110512261177481) (lf 139100905971869) (lf 138554573168844) (lf 109961632350236)) (node (lf 1253401) (lf 936859236700815496) (lf 14093884496544902529118) (lf 12885450816)) (node (lf 3557072901) (lf 120960574849172) (lf 3244315) (lf 139654889193596)) (node (lf 1387137825643986964) (lf 53332690034775) (lf 3539307) (lf 1387137825643986964))) (node (node (lf 1433745) (lf 106115691405471) (lf 7583965233) (lf 11274936360)) (node (lf 10404368998033204142098) (lf 7315628109) (lf 17249067201) (lf 15033172035)) (node (lf 26941055082509) (lf 14564384969) (lf 3522869) (lf 26941055082509)) (node (lf 1556630) (lf 1843297) (lf 3506557) (lf 1556630))) (node (node (lf 3422724115) (lf 175926223028272) (lf 7986798679) (lf 116559775957036)) (node (lf 1302559) (lf 1712335) (lf 3285391) (lf 14362001487)) (node (lf 7449600047) (lf 1810525) (lf 3244363) (lf 7449600047)) (node (lf 12953526425) (lf 13208400242012120989734) (lf 647175) (lf 12953526425)))) (node (node (node (lf 319495) (lf 139100906021045) (lf 8389533805) (lf 117657945423896)) (node (lf 98966516727957) (lf 14228750533) (lf 208915598884956) (lf 105565599039546)) (node (lf 106113677861009) (lf 6107619411) (lf 3293455) (lf 131955757547606)) (node (lf 97318390276241) (lf 139103322218709) (lf 3277151) (lf 97318390276241))) (node (node (lf 109962438312073) (lf 9298023808194401632412) (lf 69826572574827) (lf 117658213859356)) (node (lf 1261021641035644936) (lf 12175328519692063703106) (lf 14093884494345342271550) (lf 116561118134336)) (node (lf 2751782949) (lf 12618104422856248672278) (lf 3490077) (lf 2751782949)) (node (lf 1387137825643986964) (lf 69825498701855) (lf 3482023) (lf 1387137825643986964))) (node (node (lf 3288473613) (lf 17114341567) (lf 1085498367919390896) (lf 123156577386536)) (node (lf 119857371906203) (lf 15906513101) (lf 17249050817) (lf 17046683715)) (node (lf 103365905588364) (lf 14564368537) (lf 3309887) (lf 103365905588364)) (node (lf 1515701) (lf 193520556818524) (lf 3408255) (lf 1515701))) (node (node (lf 46730922074131) (lf 141300197744817) (lf 17181638840) (lf 131952938975276)) (node (lf 6375596055) (lf 1712209) (lf 3350935) (lf 835663)) (node (lf 35737416622121) (lf 68725718605909) (lf 3178833) (lf 35737416622121)) (node (lf 34638576050203) (lf 7584145481) (lf 15033171975) (lf 34638576050203)))) (node (node (node (lf 22541666164741) (lf 106115557138605) (lf 68727060930605) (lf 138548666662936)) (node (lf 1237015) (lf 13826064583) (lf 141304224653501) (lf 13893058618)) (node (lf 8265006124671490523280) (lf 1531274456545771588) (lf 3227927) (lf 131956428636256)) (node (lf 106114751733905) (lf 139103053717709) (lf 3408225) (lf 106114751733905))) (node (node (lf 95118293082253) (lf 69823350956091) (lf 69826438324271) (lf 138548935098396)) (node (lf 88520954929289) (lf 1679437) (lf 140754602934462) (lf 131954281152576)) (node (lf 12349472937) (lf 999917878962077846) (lf 3309867) (lf 12349472937)) (node (lf 103366442524820) (lf 140202833862875) (lf 3252619) (lf 103366442524820))) (node (node (lf 5436219409) (lf 140200551866543) (lf 974931) (lf 139649252048936)) (node (lf 1279072873654468620) (lf 15906611405) (lf 17248952513) (lf 117661166649416)) (node (lf 129754989961356) (lf 8265118743802991411352) (lf 3440961) (lf 129754989961356)) (node (lf 1515689) (lf 123710025179345) (lf 10200743943) (lf 1515689))) (node (node (lf 29139004497941) (lf 9445602263833815416992) (lf 8523849851) (lf 105565196386356)) (node (lf 10671579287) (lf 53331750363153) (lf 3547567) (lf 16912449615)) (node (lf 35737416605713) (lf 68725987057749) (lf 3277139) (lf 35737416605713)) (node (lf 11585104749883086422042) (lf 925737) (lf 17046683655) (lf 11585104749883086422042))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5a398c18104d5 0xf6a1bac375075e 0xaf21c2c2fb070a 0xc7a399c395074a) (w 0x1a6c35087358516 0x1ce622284bc8e6f 0x42e08a810b00a1 0x1cee28785c30a85)) (q (w 0x125239ec5cb0a8d 0x13ec2a4473f890a 0x13a42df856e8e83 0x160a3a1c003056e) (w 0x1d1e2ae87458b96 0x6c22b2c4ff0ac9 0x13ac2744749834e 0x142c275c00309d3))) (q (q (w 0x38406e803b0196 0x1d2e2ae82688197 0x12c27385c50a21 0x17042af474d8006) (w 0x16ae2ea85aa8e9f 0x51a3a8c1e708e9 0x75c23a47538056 0x1d5e04981c08eab)) (q (w 0x7843acc35708ed 0x1d762e585c88eb7 0x9b424b875f8aba 0x1d8e2e5855c8ec3) (w 0x6ca3b2c75f04d9 0x13f42c34767834e 0x1dae3a085cc8ed3 0x6c23b6c3510dbd)))) (q (q (q (w 0x1dc60d3876f8252 0x43e087811900a1 0x6c208cc12d0361 0xe1c1eb47738242) (w 0x12c27b85188eeb 0x143c2e1850089ef 0x11a228cc04b0052 0xfd437147778b72)) (q (w 0x1dee1c684968ef3 0x171a3bec7690a99 0x11a424b85b90baa 0x1e0612b84be8eff) (w 0x151c3c1c5cb0a4d 0x153e27f854e8f0b 0x163a3c3c5d50ab5 0xcdc3c4c5d90b82))) (q (q (w 0x1e361d983d68f17 0x8e43c7c09f0391 0x1e4e11c81c68f23 0x174a3cac09f0395) (w 0xe041eb47978baa 0x174e3c385d28f33 0x157413947878962 0x1e762e5859e8f37)) (q (w 0x1e7e1eb85c98b92 0x7a43d0c35708f1 0x168e2d285a28f47 0x1d7c13947a58ac6) (w 0x1ea61d184a68f4f 0x71c0e581050159 0x1eb60eb81c08f57 0xadc28885c50ad9))))) (q (q (q (q (w 0xd2c3d547af8096 0x1ece19987aa8f63 0x35a3dac34b08ed 0x1e5c2ce47b78206) (w 0x11da3ddc4af0f73 0x1e1c13547bd83ae 0x1c2426687108f0f 0x16a62e085a88f7f)) (q (w 0x11f23e0c6ed00a1 0x135423e47c389ae 0x1f1e18884688f8b 0x14d223ec35d08f9) (w 0x87c0de47638ec6 0x1f2e39e855c8f93 0x68633281a10ced 0x6840ca81990d7d))) (q (q (w 0x1e763ce85828343 0x3823e6c3110645 0x13ec2d047cf870e 0xac4169829689f7) (w 0xd7423c42b18566 0x13ce279852285a7 0xb4a291c4290949 0x64402847d183ca)) (q (w 0x15062db85408fa7 0x1f0a29cc4ff0a71 0x94c0e247c386ba 0x5c407e80508fab) (w 0x1f5e2d285ce81fb 0x51a127c24f00a1 0x7740e547d98036 0x1f761aa84788fb7)))) (q (q (q (w 0x125a3efc59f07b1 0x121424b47e188c6 0x1f9621284948fc7 0x7740a147e788fe) (w 0x7960f287568fd3 0x1e6a3f5c4290945 0x6e427cc54709f2 0x1f161ad87c48a8f)) (q (w 0x11e23f6c4d508e5 0x1fc61aa87ef83be 0x6f23f9c1e708f1 0x1fde30287f5845a) (w 0x1fe616d82d90945 0x6640a34297852e 0x664214845a8ff7 0x1ffe3e581b88ffb))) (q (q (w 0x72229ac5cb0a69 0x130c239480184ba 0x20163be83229007 0xf6a403c4d708e9) (w 0x1e5c2e3480986fe 0x9c411c81c49017 0x203611484a6838b 0x2540e0480f8746)) (q (w 0x204e1ac87f29023 0x129a40ac1e70379 0xe742534817845e 0x20660f8847c873b) (w 0x14240dc21d094d 0xecc259481d8316 0x936126824e903f 0x131c127c3c1097d)))))) (q (q (q (q (q (w 0x97c1308050898f 0x98611781be84bf 0x81a410c4c3094d 0x209615e882381aa) (w 0x128a27ec4fd0a6d 0x209e0aa8537881a 0x144414c2590401 0xada415c20701a6)) (q (w 0x96c101456d8ada 0x119424b425b81a6 0x16162e08584905b 0x1194259482f8b9a) (w 0x122c0fd483188c2 0x12dc22e84b49067 0x6cc2338322896b 0xc4419b44b7810e))) (q (q (w 0x46c026811e906b 0x47e2e085cc8237 0x139a41bc47f0929 0xecc25a48398b8a) (w 0x15ac15b483b8872 0x109c15e44e589ca 0x20f601881448ad7 0x15520c9c19300a1)) (q (w 0x12c12485150b62 0x20fe12582028aab 0x6e22c5c5d50b15 0xd4c1984841810e) (w 0x1e9c24a4331872e 0x11942308786872f 0x210e05481ca8f0f 0x14a2422c1a70ee5)))) (q (q (q (w 0x211e134874f8e9e 0x71c04f8239016a 0x169429548498396 0x58602181609097) (w 0x13be15b84ef0ae1 0xc8a05fc0bf0279 0xd6c23b4571810e 0x2ea427c1e1109b)) (q (w 0xd4423b4851804e 0x21560c0827290a7 0x1f3242bc28b064d 0xe0442b48598516) (w 0x21760ef81c890b7 0x1f1c2c085d50b71 0x16e6188846f0646 0x160a3e3c22f0c81))) (q (q (w 0x15bc15b45838f06 0x1e0e17e83da8adf 0x1d4242fc4d50e45 0x1e941ed486189a6) (w 0x2196040885090c7 0x1d62433c095037d 0x1e1405d486983e2 0x69c09481af10d7)) (q (w 0x1446288804a835f 0x14b2436c55d04d9 0x170429444ff89fe 0x14b620b84948a53) (w 0x12a295c7d70a55 0x634028473b8e76 0x137c23a418d8336 0x21be1a684768337))))) (q (q (q (q (w 0x20bc190487189c2 0xc8243ac49b10e7 0x21e60da887788ce 0xc8243dc22b0379) (w 0xd6423d487d88c6 0x22061bf832090ff 0x2204441c82f092d 0x221e1178814910b)) (q (w 0x6ca444c40d0951 0x9ca445c0bb0f0a 0x722446c0b90e9e 0xd64239488f83ae) (w 0x224e043888a9123 0x22560d987850161 0x125a2bac575056d 0x22662428897870e))) (q (q (w 0x6cc44dc77d0641 0x227e1a68340913b 0x163a3eac1d90fa9 0xc415a44fb89f6) (w 0x16fc28142b586ba 0x170c27180028a07 0xfc08880ec89c7 0x163e23f84b2807f)) (q (w 0xd02450c5cd0925 0x12fa451c09f075a 0x47c24b48a584ba 0x71a08fc1b30a92) (w 0x229e0f5854984ae 0xea61d582bb0751 0xce20e6c0a70399 0x117c19043ab8622)))) (q (q (q (w 0x125c231831e9153 0x161c3eb849c9157 0xbd417784588b0f 0x98c13280508faf) (w 0x22be0cf87d2915b 0x142458c3c10679 0xcda129c25504a6 0xb7c15e48b3813e)) (q (w 0xc4419048b588b6 0x1ab41d986a2916f 0xda410148b98d4a 0x14562d885149177) (w 0x47a45ec47f092d 0x10e4353411f8116 0xf4c1528334917f 0xeec1dc87ae854b))) (q (q (w 0xeee12e82008773 0xcfa415c2191055 0x173424b40a98152 0x23060ee81c6867f) (w 0x6e2439c873092d 0x21dc0d948c38ed6 0x23161b384be90ef 0x142463c0ab0391)) (q (w 0x67c0c8827b0212 0xc274852e9193 0x812274c08d019e 0x864100452f81aa) (w 0x6740c780509197 0x1dde2ea8776831f 0x1512466c259038d 0x23463b388cf8eee))))))) (q (q (q (q (q (q (w 0x3f21dfc3bf097d 0x17542a8406980d2 0x139e273800281fb 0x13aa2a8c0870ecd) (w 0x234e0d485d5824e 0x147208fc38d023d 0x12a28ec0031072 0x21f424b45158a2a)) (q (w 0xf2e17983ca9073 0x111a1e6c2f30799 0x137443f444785ea 0x29600a80a490ff) (w 0xa214dc0190535 0xbac1de40298026 0x110e1768442877b 0xc6a181c2e70605))) (q (q (w 0x5c099431b850a 0x4ce0f787c2802f 0x22d228cc0130a31 0x13d400147c38fae) (w 0x13b6276800289eb 0x12a001c4f10005 0x143c02544f18a26 0x12e28b804a8a1f)) (q (w 0xada030c51b00c1 0x15fc18d42b78ae6 0x144e2d7840a8637 0x11a2205c5ad0815) (w 0x16f423445178b76 0x146e2db85b488d3 0x1642030c5b700c1 0x172c28b45738b4a)))) (q (q (q (w 0x11a62e084688a2f 0x1422287c5c30a1d 0x171427345098b8a 0x15b62e2856c89cf) (w 0x147a2b3c5bf0acd 0x16c42bd451f8b7e 0x13b62d884ec8af7 0x12a001c5990005)) (q (w 0x166415b404b8b32 0x14162ac8504856f 0x14ca286c5590a19 0x156427a45338ab2) (w 0xba4141829a89eb 0xa7e178829e8537 0xa8214ec2f10539 0x108c2b742a185e2))) (q (q (w 0x4a431142f189d6 0xda61b482068ab3 0x13aa2bfc4170cb5 0x97410445918352) (w 0xac0cb813c8b33 0x71c053825900a2 0x65c40e45a58396 0x166e27b859a8b5b)) (q (w 0x16be18784d108b5 0x16c60bc84110f5d 0x2ea2dac38701b9 0x135435d45b78e9e) (w 0xeb425f45bb89ae 0x5ec13545bd8472 0x17060c282708b7f 0x170e001853f0295))))) (q (q (q (q (w 0x11ca2e2c2fb0f5d 0x21c0d945cb869e 0x157439e87728faf 0x135c26186c2903b) (w 0x235618a8320916b 0x15ae336856b0ced 0x1eba46bc0230175 0xa6a46cc3b1076e)) (q (w 0x12c246dc4f10ace 0x207a46ec46b0872 0x237430d481f88da 0x13c2470c79711bf) (w 0x4943fb48e38876 0x9ac2e988dc8fef 0x15d2472c48b047e 0xcd2473c37106fa))) (q (q (w 0x186a3c4c4af0f12 0x75c0de48e987ea 0x23b6472868e91d7 0x23be0c284c30d2a) (w 0x18ea478c48b11b9 0x1cc04081bf045e 0x1f1c0df48f3816a 0x23c405a80730102)) (q (w 0x14a40e5809f11e6 0x9c42ad855f0f2e 0x23bc0eb81850986 0x1f1e47781d70f26) (w 0x23a2477c1d708f1 0x9c35847c78f8e 0x2041c0832091e7 0x2ac1e6833c91eb)))) (q (q (q (w 0x135c1fc86bc8157 0xfe435343cd8f8e 0x14962c585248f8f 0xc4447bc0b5066e) (w 0x15743a288f491f3 0xf361e687c691f7 0x21223e3c8eb0d21 0x19dc31e817b0102)) (q (w 0x75c3e3822d045e 0x134c1e686bf0d22 0x1a0a1e6c8e909ae 0xd3423947c78b96) (w 0x1cc04f80b691fb 0xaf247fc1c10396 0x8fc40f49018d0e 0x13fc47f49038916))) (q (q (w 0x24160ed847491ff 0xe04293874510ad 0x1a0a483c8650102 0x2426239834f0802) (w 0x1d54485c3f50d1d 0x90c27843cd879a 0x4842a3490d8482 0x2ae0558342921f)) (q (w 0x1d9c488c7cb04d9 0x1aa435f8913847e 0x130c26983ff0e5a 0x1d9a48ac08709ae) (w 0x4a42a3491789f2 0x246e1fe869a9233 0x247600a8013016d 0x247e11884290c79)))))) (q (q (q (q (q (w 0x2462490c4010dc1 0x247c2534919810e 0xc4447a49238946 0xd3c38f8717124b) (w 0x11cc21486e506b2 0x212c3b488510946 0x249e04387670a9a 0x248c49387eb0d51)) (q (w 0x28c050874c9247 0x224c05a801f124f 0x1004334834f0ce2 0x1d9c2a684731096) (w 0x199c33585e5034e 0x5ec0bb89230cc6 0x245404389190306 0x21043c288508cc7))) (q (q (w 0x198e1ff86628f0b 0xd3c35d89250d71 0x1da420086b106b2 0x69c23987d70a9a) (w 0x8c411386970c56 0x1ad415e4919894e 0x24a648286b09247 0x73a495c9050cc9)) (q (w 0x249438a492d813e 0x9540c649258e3a 0x24be0ed827f04f6 0xe40a484e50a0d) (w 0x6ba0a8c15502a2 0xdc429b81510276 0x15c4190828f051a 0x1ae446b831111ea)))) (q (q (q (w 0x24a41ac834f0d76 0x1acc34b840108e6 0x1da442580870d5e 0x21042a585410a9a) (w 0x246449589050242 0x23a41e689150cc6 0x1e5c478870a82a3 0x8fc0c282710ab6)) (q (w 0x134c35b87110e1a 0x11d4146c4d70986 0x1c2a1e6c6a103ae 0x8fc136453791ca) (w 0x24560bd82728cc7 0x6c23f5c7eb0cde 0x1fac09489198f96 0x1a240d383ff0e1a))) (q (q (w 0x241435b47eb8d42 0x1a841e6828d0fd6 0x7440de415182a2 0x12ca146c22303a3) (w 0xdc419043cd848e 0x27c05a43138626 0xf6422684b48fd7 0x24a60c28916889b)) (q (w 0x702498c21f11d5 0x137c482493380e6 0x132c489872e926b 0x5dc00f874c926f) (w 0x245c05d80a30142 0xd3c38c80b511ae 0x212c37f86d50bfa 0x24e604387670a9a))))) (q (q (q (q (w 0x11ca49dc30307b1 0x1cac04389371272 0x24e620086e6926f 0x1cac49a86c1126e) (w 0x240c2e9826c926f 0x1c6449fc23f127b 0x1c84265834f0e5e 0x21fe43f847508f2)) (q (w 0x157c294893310a1 0x132c397823f04da 0x11d40eb887f0dce 0x1a4c0eb89350d82) (w 0x1aac1ff872b126e 0x5460a8870f0c3e 0x197a43fc4d71209 0x190a499c4c31226))) (q (q (w 0x188c25381810462 0x195c18888f5122e 0x1da41a783590caa 0x21c49987670a9a) (w 0xf642de865e926f 0x168c17e891304da 0x1d9c39e855d0a9a 0x216432a45bd810e)) (q (w 0x195c4a1c34d1283 0x251e11f88f0928b 0x1924499893708e5 0x193249bc08710fe) (w 0x21c48949439286 0x197c1e089409293 0x195c4a183e31292 0x1da449b864d0b7a)))) (q (q (q (w 0x192449987670a9a 0x14621f1c08710fe 0x28c005805b0476 0xc8c48b889304da) (w 0xd3c32a8311016a 0x69c32782a308e6 0x15742a687691096 0x16f604387670e7a)) (q (w 0x12fc21383c50579 0x9b432f82390946 0x19441e7835f1226 0x21c3b3873d0aba) (w 0x1da44a286030ca6 0x16f432687670a9a 0x194c30180871266 0x24cc1f1865b08e6))) (q (q (w 0x180c043887f0c92 0xfc432c435f8ca6 0x16f6269847487c7 0x19140eb83e30cb6) (w 0x17621afc64706be 0x194415e45d988d2 0x5441af865c9267 0xd7e18a877682a3)) (q (w 0xf3624583b70799 0x12ba49bc2850eed 0x2924a0c2ed05d6 0x4a40da451d8a3a) (w 0x136c3964943834e 0x131435f44c98992 0x9aa264c4c90d86 0x9b24a2c1770476)))))))) (q (q (q (q (q (q (q (w 0xb24191494b847a 0xdf41e942c98642 0xbac1ec494d85f6 0x158c136494f85ce) (w 0xb0419349519096 0x4c05c49538586 0x29405c4955802a 0x25661b883d692af)) (q (w 0x186a4adc23f0b7d 0x13ac486495d91e2 0x258609481b892bf 0x258e0d4812712bd) (w 0xaf24b2c5910add 0x259e214842d0dfa 0x25a649184270d7d 0x17024b5c6ed0579))) (q (q (w 0xeb425945c1847e 0x25be38082bc92db 0x13d418a80770645 0x106420783eb0aea) (w 0xb8e02182e287d7 0x123424782c90ae9 0x162c19c441988c6 0xa14140831e891f)) (q (w 0xb9c17583d292e3 0x18e4115867292e7 0x25de0c1827292eb 0x25e62fb86cf0f5d) (w 0x25ee2fd86d30f5d 0x1cfa21fc43f0961 0x104c24a497d8eba 0x1d404184e692ff)))) (q (q (q (w 0x9aa4c0c7670a22 0x9b24c1c1770482 0x260c3d789858486 0x2626242877a930f) (w 0x1f924c5c0f707ad 0x25dc4c347e5890a 0x26360bd8396930f 0xc7a4bcc6f312f1)) (q (w 0x125a4c7c5cd0b0a 0x12140c289918f4e 0x1d861bf87609327 0x26560ed825304f5) (w 0x264a4cbc37f0f19 0xbf4404499386fe 0x32606480dc9333 0x26624cdc3011011))) (q (q (w 0x9ca4ccc9890b92 0x8ac475499d830a 0x1c744388714933f 0x265c043869490e3) (w 0x173c2c285a30642 0xc441bf84930b9a 0x1eee3dd83d2932f 0x101c06785330ae9)) (q (w 0xf9a4d0c1fb03fa 0x268e26e830b06b2 0x26962a8876b0fc5 0x269e0eb87950171) (w 0x4a424a876b0361 0xecc25749a9882e 0x105c24e49ab88da 0x1e9e3d3849c935b))))) (q (q (q (q (w 0xc6618b83190e85 0x2ea0eac1d50395 0xca24d7c01f00fa 0x76c23b49b18526) (w 0x2d445183d69367 0x1442451c84b0b46 0x384078803b0a12 0x20140da450981ba)) (q (w 0x26de093874c936b 0x2194294855f1339 0x1cf43a284b69373 0x26ee10981bc896f) (w 0x11ca458c34d1161 0x68c0c949bd89ba 0x2400589b48327 0x26d600885708347))) (q (q (w 0x149c39e8745036a 0x68e04181a30176 0x151c13980090b6d 0x133443745b78106) (w 0x27061a5833c937f 0x270e13687cb0aa1 0x15824e2c75f0929 0x11a42e649c78a36)) (q (w 0x2726261847688d3 0x21324e5c55f04d1 0x130c25e484d83d2 0xd540338034939b) (w 0x273e23c813f0286 0x23f24e8c1d30f55 0xd4c23b49d389aa 0xc4418e873693ab)))) (q (q (q (w 0x275e0ef86468e6f 0x276619085830169 0x1a6a4edc73d0fad 0x1a9c3f6835907e6) (w 0x27761a984728fdb 0x1a9a4efc3531365 0x1d142c649e187e6 0xc844f2c33513c7)) (q (w 0x67c13f49e78622 0x1f4c13c419f8226 0x67c4ca82530212 0x135c4d947d383da) (w 0x27a63c780b4932b 0x9ca4f5c1e108f9 0x1d1419049ed8aca 0x27c63e581b293df))) (q (q (w 0x9c24f9c1df08e9 0xffc4eb49f58f4a 0x27e61fa864693ef 0x1a9a3c2c0870f09) (w 0x27e623a81df13f2 0xcaa2e2c3010b89 0x5cc09e49fb8722 0x27fe24487ae93fb)) (q (w 0x2806120817904e1 0xcd24fec01b13f9 0x1a842368a038622 0x28161a783550d46) (w 0x13dc486843b0969 0x27fa2b4c5690ace 0x26ac12089ff890e 0x15a414d84391076)))))) (q (q (q (q (q (w 0x1e5c50288350146 0x17a434c869d0b16 0xd7430482fb0602 0x1a8c23683550d42) (w 0x15a617e869b069e 0xa244a6879d063d 0x271c228479d86fa 0xff4354494d84e2)) (q (w 0x13c24e3c9f909a6 0x159c50083d90602 0x176c14d85650b46 0x10dc4d587890bba) (w 0xf62503c46d090e 0x15942ce8a010b8a 0xa6c50285930b16 0x1a74503856f0ace))) (q (q (w 0x1a8c18885e90d32 0x1a6c1aa86a1069e 0x17142ad8a008537 0x17a434c869d0ad2) (w 0x17160c382728acf 0x169c2b28a010a22 0x1a742b6856707b2 0x7122b3c5e90d32)) (q (w 0x20d41ec809f089e 0x176c2b285730b46 0x159c24389ab0bba 0x1a84236829b0872) (w 0xd3c1aa86a31172 0x1aa435289c70d36 0x27e426984c30d5a 0x11e43f6887f0d2e)))) (q (q (q (w 0xd544ac86a0838b 0xbf42b4869b0b3a 0x22fc4d5429b8762 0x246a2b3c4890f2e) (w 0x159c3518573869e 0xec414d83d90b3a 0x130c35686a90d4a 0x1fb443f869709a6)) (q (w 0x19f214dc9f908f2 0x23d4043862904c2 0x1a6c039835d0c12 0x1a8c188879d0592) (w 0x134c35486a50ae6 0x1d144fc84790fda 0xd5448d42618b3e 0x134c35482610d42))) (q (q (w 0xbec1ec89f908f2 0x1a944fc84d30d52 0x15cc45c42618fda 0x134c26186a904c2) (w 0x9864fc84790fda 0x159425a844b04e1 0x112e2ce85a70f2e 0x113c2b4855b04e1)) (q (w 0x90c1db844b07b2 0x11e414d8261038a 0x21fc34b87ed0d4a 0x130c35684d30d52) (w 0x141c01c41c593f2 0xd3c14f40398a1e 0x1e2c25a42618542 0x71c0e58239013e))))) (q (q (q (q (w 0x134c1ff86a88537 0x7160e289d713f2 0x9b2225c9ed0b4d 0xbf41ec444f93e2) (w 0x6360c682788acf 0x15522b4c4cf08ed 0x72a2b9c3b3076a 0x7a4169478b83ae)) (q (w 0xcac1b784968f3b 0x151c2ae80730eba 0xcaa3f6c18312ee 0x12e40e348bf80e6) (w 0x13ee27d83348973 0xc7a48dc1e108f1 0x162c2c285a3054a 0x125c2e385cd0b9e))) (q (q (w 0x1ab445c847f08da 0x1a8c18886a506fe 0xdfc2c28736854b 0x1cdc2e689ac8e6f) (w 0x1a6c15284cb0d52 0xdfc1a886a306ba 0x1a9448d83570d42 0x11e2152c1c50d56)) (q (w 0x784152873786b6 0x105c4058836854b 0x27dc23c480b91ba 0x119439e81b09357) (w 0x4a413983970aba 0x77c33e8647030a 0x1aac20b847911de 0x172424e49ad838a)))) (q (q (q (w 0x275e1f886a6938f 0x167a4fbc34f08f1 0xd2c23c49ef93de 0x125c45185ce940b) (w 0x28261bf8087140f 0x17344c38413106d 0x4a40dc87410abe 0x1a74503838306e6)) (q (w 0x281e23f85e90d32 0x6c413685911219 0x4a42b2854f0fda 0xcac1b784970ba2) (w 0x1a8450380730106 0x19f40ef86471412 0x1a741a788ef08f2 0x1a9435185e90d32))) (q (q (w 0x1a5c152860909ba 0x132c356847f09be 0x71435589d70d52 0xb641c982bc8fdb) (w 0x1fc195832d0c52 0x2824350869f00e6 0xb6635286ad08fe 0x6e4136897712c5)) (q (w 0x149c294873d0abe 0x9c16c888b0176 0x75c23886470cfa 0x17a434c869d03be) (w 0x1aac26586ad0d46 0xa9430484dd038a 0x275c35484df0d2e 0x11e416cc7ed0d36))))))) (q (q (q (q (q (q (w 0x2e403b80a4865b 0x1a7e01388510c53 0x1f64314c6290175 0x243428f869f0c8e) (w 0x9cc1ed817300be 0x173c2b284ff0b46 0x1d8424b82430ba2 0xcb41a586a106fe)) (q (w 0x1a8c2f4869d05b2 0xa9430484dd0d4a 0x1ab423f84df0d2e 0x1aac4eb86a90996) (w 0xb663f6869b038a 0xb62196c0730f59 0x77c152c2a50f66 0x17262e484968d3f))) (q (q (w 0x6c23d9c1df0f55 0x1e5c2c747d98a9e 0x258e3cf84968fdb 0x132c35688b908fe) (w 0xb6419981c50d56 0x21c44049d7879e 0x11c44d64a078622 0x26b615281db0d2e)) (q (w 0x12bc41b8405130d 0x1d043cb855f0b9a 0x1a8445f89610a8a 0xdcc1bf847f08da) (w 0x1ab445c836f0706 0x26b435484cb13ae 0x75c23886970cfa 0x1a7c32382a503b6)))) (q (q (q (w 0x1aac2f486990d3a 0xf3c16c8333038a 0xb661bf8884854b 0x234c0d948858622) (w 0x10dc3d748b98372 0x28c2aa443b8876 0x125245fc18702f2 0x16c43d788d38902)) (q (w 0x1044469498782f2 0x90412187ae91a7 0x137420186a8935b 0x71a4ebc2a50d4a) (w 0x1a7c3234a0983ae 0x20140dc469f93ae 0x13744d586a8900b 0x1a9434f869b06b2))) (q (q (w 0x224435242a5854a 0x1a7e0e286ab06fe 0x1a92354c2a508e5 0xc9c351837f069a) (w 0x1a8e0e286ab0f9a 0x164424a84130add 0x6e40d9812f08ca 0x16242c2854f0b9a)) (q (w 0x1a7c34d828b0d46 0x1a6434e83770712 0x21c0e286ab0bd2 0x1f5c231889a8bd3) (w 0x1a66043882d092e 0x17342a7858510ed 0x1a6604386990ba2 0xa940e286ab0bd2))))) (q (q (q (q (w 0x278434d41c58d52 0x1aa40e2860906ba 0x424129818c838b 0xd5423941098226) (w 0x164403a81b2831b 0x144427884e70bd3 0x1a7e04185908d37 0xcaa351c1b90362)) (q (w 0x6e2354c07306de 0x226e03f886b90d6 0xf4a152c2a513f1 0xdcc2b744fb89f6) (w 0x26ae24b8495059e 0x21324ebc483092d 0x132c3a849e1899a 0x282e265847493f3))) (q (q (w 0xf5a506c4dd11f9 0x1f0a3dcc4b30f72 0x19c4d183e506ce 0xc2c159803300ca) (w 0xf5a019c35909ba 0x78c2b442b386fe 0x6cc35484968617 0xdcc1c1856c87cb)) (q (w 0x7b4270847a8ad3 0x16c620e85b08d53 0x1f8444047c3830e 0x1f863ae874506fe) (w 0x11ca2cbc5970779 0x28461a68a0f899a 0x105624084150929 0x1462509c34b0655)))) (q (q (q (w 0x14f400b4a1585fa 0x1741ec401789ce 0x5860cc81608a7b 0x285e1d284270951) (w 0x139c03cc0790365 0x13c250cc12f0b22 0xf6c1eb805f01f2 0xdec4eb4a1b82ce)) (q (w 0xc6c243877693af 0x12044bf431b8ade 0x6a403a81b492ff 0x25b41b64a1d8252) (w 0x18cc15e436d88c6 0x25b623f88968c67 0x185250fc38712c5 0x50a510c08b00fe))) (q (q (w 0x22da033c13f00ce 0x173441c4a23871a 0x28962a687410ed2 0x2ea513c79311b9) (w 0x2b2010c0830042 0x3342d840ff81fe 0x3360c380dd0932 0x1c7a24cc52b0165)) (q (w 0x1cb22d8c6bb09be 0xf5a514c4cf09be 0xeb445949ef93de 0x28ae26184749167) (w 0x6da516c5bb0e41 0x137c35e4a25944a 0x138435f4a2f8e4a 0x132c35f4a3189ba)))))) (q (q (q (q (q (w 0x1b02519ca290d86 0x1caa51ac6bf09a6 0x28d651a84df09ae 0x28de35b81810cdd) (w 0x11bc1d984390535 0x134c386429b8622 0x130c3964a398e1e 0x27dc4e84a3b8e56)) (q (w 0x1c84269871e947b 0x290612e81c6947f 0x290e040838d10e5 0x19ba522c215037d) (w 0xd643544a47933e 0x292624282a48d53 0x12c24f7c38113dd 0x292e23582410882))) (q (q (w 0x71a526c4d313e5 0x133423d4a4f8496 0x722529c35914a3 0xd2c4e84a5581fe) (w 0x98e13181c694af 0xf6a52cc0ff0b31 0x12524e3c387138e 0x1ec423c4a499492)) (q (w 0x1d143ae88aa94b7 0x271e17e89c69157 0x1ae1f083df00d5 0xc441c6808110e9) (w 0xf8610a8a4887bf 0x71a524c4df13e5 0x50a082c1cb020a 0x25fc4d54035806a)))) (q (q (q (w 0x1884235861a94bb 0x298617f83da94bf 0x6f201ac0670069 0x232413c4067842e) (w 0xaec1b389b084f3 0xa7c055c9c10156 0x8a43e942bb8696 0x295441f422989ae)) (q (w 0x2bc3d543678422 0xd9e12583668fa7 0x272a41fc4390d1d 0x2d40a2852902e6) (w 0x27c3618239005e 0x72c52781c700a2 0x77c4668705020a 0xdfc34c4105810e))) (q (q (w 0x77c403872f1193 0x1b0c3c989c29363 0x77c08281c51362 0x7161fb8682820b) (w 0x11ea4d8c7050579 0x134c29149cb89ba 0x27661c689d894ab 0x16c2531c66d0579)) (q (w 0x259c2b545b19462 0x224626e88908ad7 0x58241ec1f11079 0x7742d241618856) (w 0x259e09a81508b4b 0xc624bdc6fb12f5 0x7645274319850a 0x236617588d894cb))))) (q (q (q (q (w 0xee23c4c46d0f11 0x5449343b985d6 0x10ee176843a924f 0x15ca084c2250211) (w 0x117c1b6457385d6 0x286e4a78a1a86db 0x1e7a4c3c187130d 0xdfc23f84970766)) (q (w 0x276604089d88f3f 0x128a066c4850199 0x7c44e54a678722 0xc4444e4a6986b6) (w 0x1972535c3810116 0x10ac4b74a6d83be 0x196032814094df 0x29720a0c4e113bd))) (q (q (w 0x1d740dc81b10d3e 0xdcc3d7469f8e7a 0x20dc24b89df8846 0x18d2538c47f12fe) (w 0x28843508a739196 0x8e405781b90e92 0x232c3504a758252 0xdcc31a87af047a)) (q (w 0x125424b8423070e 0x29d43a085cd12fe 0x25dc0bb817b0cde 0x17cc34f855d04e6) (w 0x4a411c86cb0dd6 0xe1c51080dc94eb 0x29ce11c80f114e6 0x29de21183830939)))) (q (q (q (w 0x5ec3378a730f5e 0x1734139897702ee 0x15343a084fd0abe 0x120424181b10d42) (w 0x1bac2f98465090a 0x29d409480af0d96 0x9b43f6855a8d43 0x145429080a48fdb)) (q (w 0x29d63a2887894e7 0x23524d2c37f1349 0x21c1904a7980ee 0x208e10c882294f7) (w 0x6ca53ec0890b21 0x20b639e875d105a 0x188253fc3f70cb5 0x1aea540c619099a))) (q (q (w 0x1252541c6c3099a 0x133433d4a8588ba 0x129416f84a6950f 0x2d2545c4c31513) (w 0x1fc2a34a8d924e 0xa441d08328951f 0xf8e1f1865a8523 0x2a461fa83ff0e49)) (q (w 0x23743474a9387c6 0x29fc32c4a958d22 0x10b415e4a7f8c9a 0x2a661f88714952f) (w 0x10e41180430579 0x1ba432f88510c41 0x195c0c2871e9537 0x1a440c28644953b))))))))) (q (q (q (q (q (q (q (q (w 0xab615082ac953f 0x2a8632d81290d21 0x96c0abc5ad02ad 0x10c0af45ad8cba) (w 0x2a5c5374aa38432 0x1ec273415f82be 0x7844214a6f92e2 0x2a9e11c8200954b)) (q (w 0x16b4554c3ff0e55 0x208c0218aa3152e 0x76c52745ad8432 0x8640af85ac949f) (w 0x1a2a0afc0431046 0x161443c45ad88da 0x124c2e885cd0a9e 0x1a3a43cc08706fe))) (q (q (w 0x208c15e4a978252 0x6e404685909047 0x96c0ab8a929547 0x5720abc2190086) (w 0x1c7a0aec18f0856 0x1c34348861d1192 0x96c0ae81569557 0x10e10c80431046)) (q (w 0x1f9a0abc0f50169 0x208e135815d8ebe 0xa761ac834d0539 0x83c0cf824d04f1) (w 0x9e610a8814833f 0x71a556c3f10e4d 0x10c42524aaf83be 0xfc439484c31516)))) (q (q (q (w 0x2ac6556821d0892 0xbcc38284c30975 0x10c55842f385ea 0x2092179caad05e6) (w 0xff437144bb843a 0x2ac61f98682904b 0x192559c3f11049 0x26c076811d00d2)) (q (w 0x1961338ab3056a 0xca42388357139d 0x80410380d300ca 0x12a417082db05ae) (w 0x9e454483a509aa 0xe72032c4bb043a 0x27dc01a406989aa 0x1bb201ac1df154a))) (q (q (w 0xfdc14d86db0fba 0x1bd40ef80350de2 0x19437c821d00d2 0x67a01acaad05e6) (w 0x1af2032c1ed09ae 0x196032806987e2 0x65410380e304fd 0x135c25284a70862)) (q (w 0x19415c86b503da 0x1124556821d006a 0x19646b8a8c806b 0x1bf2071c1df027d) (w 0x9e615c8433149a 0x194214dc17f0f5d 0x664071427984f2 0x1bf4328827901c7))))) (q (q (q (q (w 0xad61fa86f884f3 0x17544d5427984f2 0x56610681588573 0x802106c3470679) (w 0x84c47542e1842e 0xad615a865085e7 0x1c0438287931045 0x66426984cb0cda)) (q (w 0xad422b845502e6 0x9e437e82ef05ea 0x1ad426f8454856b 0xbd41778279056a) (w 0xcf60ed82b58dfa 0x1bf417782f508a9 0x1a7c3cd434784f2 0x1b242f882e50252))) (q (q (w 0x1c14269870108fe 0xbd422b81730996 0x137437a827905de 0xcf435a86fd068e) (w 0x9e40eb868684f3 0xb960ef82b484f3 0xad417282790ca1 0x9e40f0861284f3)) (q (w 0x20741354279856a 0x1d42ea42b58f0e 0x20bc24942e59356 0xbbe1458417063e) (w 0xf6a04ac0950f59 0x27ba17ac2fd0896 0x2a219ec3110766 0xfc437c40a986a2)))) (q (q (q (w 0x1ec0d9427984f2 0x6e21a3c5d50b22 0x107424e439d94fa 0x10ce0bc869a8863) (w 0x4c2225c2990669 0x289a098c0030a76 0xc4417744558f2e 0x12ee004851888af)) (q (w 0x1fd229dc21b0401 0x7b440345f183a6 0x194626a886e8c27 0x9c2336c28b0ae1) (w 0x27c11c80b913fa 0x13fc2b281cb038e 0xe441cf86328d0f 0x1d44ab46338746))) (q (q (w 0x15dc1818851004e 0x243428783d90a3e 0x253c1368243095a 0x212c2d1855f12aa) (w 0x11840d8854d0e82 0x60c0c2817708da 0xf5c16183d88d6b 0x157c13684ad0587)) (q (w 0x6c42a687410b46 0x1c2a35ac6b508c2 0x26a2364c7151426 0x9ca36dc45d08c2) (w 0x9c2376c4611232 0x1bb2378c3d7095a 0x168437846b58d6a 0x29ec2c485850aca)))))) (q (q (q (q (q (w 0x6ac54b46f188be 0x267235ac6b508d6 0x1bd6230807f13e2 0x1ad438e89d30e29) (w 0x11ac393846b08da 0x224436d87248df3 0x1ad4235871d0dc6 0x1b7a35ac4010df2)) (q (w 0x1da444046f98802 0x6d437386e10a9a 0x117c23080870802 0xd3c23d46fd8252) (w 0x76c20086e30e03 0x11b42358a2f0e2a 0x1df43eb47058d6a 0x11ac38286bc8f37))) (q (q (w 0x11ac35e46b58d6a 0x1fd61a789948e0b 0x2a4a35ac3ff0d69 0x1fbc32c481d8892) (w 0x246635a846b105f 0xf6c4c581871429 0x2d437881a30176 0x21c35a84611402)) (q (w 0x16842c484ff0aca 0x1bc622f8a7b0b0a 0x60427cc4f90fad 0x262e3b4866c92af) (w 0x19d41c080430c75 0x25244ab86f1054a 0x11d435e84d30e4a 0x77c37b8461100e)))) (q (q (q (w 0xd2c38586b50cb2 0x11b438a834d0e3a 0x1ad613c846b1232 0x1bc622f845d05b1) (w 0x21c37886b50e4d 0xd2c1a6870b0e3a 0x2464236846b0e2a 0x1bc610e87a88d6b)) (q (w 0x2d2336c77d0cd9 0xe544d8477d810e 0x11741bf82ee9233 0xffc39642ef88be) (w 0x26c6252842912af 0x273e0c281290dd9 0x27c635a84d30e5a 0x1cb24fec5cb1535))) (q (q (w 0x212c4fe4a158dea 0x190403f81b30a9a 0x1c6c4f889b10462 0x2bc230872908de) (w 0x26c635a86c30cbe 0x125424b897f13bd 0x5dc0c185cd1296 0x1a7c37687410aba)) (q (w 0x17fc22e81290e92 0x277e35a87030dae 0x42a021c2790085 0x9e4028410b84f2) (w 0x93613c824c80a3 0x43a415c2791055 0x9e40c7410f84f2 0x97e13c825e831f))))) (q (q (q (q (w 0x94a456c2791159 0x9e415e425384f2 0x169613c85a4857b 0x24ba0c9c2790325) (w 0x9e4084492f84f2 0x8a613c82288213 0x22ba0afc27902bd 0x9e40cf48af84f2)) (q (w 0x9e613c8732833f 0x1c8c02189df0549 0x1ad439786c30e67 0x137436d872c93bf) (w 0x197c35a872f13be 0x1c8a4efc6b51362 0x1d0426e85cd112e 0x1fc37a81b30e5a))) (q (q (w 0x117423089df0c82 0x26c439786c30cbe 0x1ad439946f58d6a 0x11bc47e871a8e67) (w 0x1ad436187330e52 0x225e22e88968e67 0x26f435a8a150d85 0x1ca4237871b069a)) (q (w 0x1d042e688970e46 0x1ccc320807f0366 0x11844d8872f0dea 0x77c0ed86b50cbe) (w 0x1b0c0bd86ec8deb 0x19ec32f81db0242 0x1bd60ef86b50dea 0x1cce38d846f0e51)))) (q (q (q (w 0x225e1b783ad12c5 0x24ea4d8c9cf0e55 0x15b44bd857901f2 0xdcc37d86d312fe) (w 0x125c0bb81850706 0x17344bb827304da 0x15343a085a30abe 0x130c26589b108ba)) (q (w 0x11843b7493b8dea 0x25ee4bf87ae8edf 0xe0c1b980f50da6 0x253c05c8177030a) (w 0x9cc136849712aa 0x157c2e6802712ee 0x1d0449d884b0b46 0x11744d8876f0a9a))) (q (q (w 0x1dbe37a84cb0986 0x1dbc39086db0e3d 0x1bd426684cb0986 0x24ee02182a48edf) (w 0x1fc2ac869b1296 0x153c0d981b10106 0x5e42e886430aca 0xe5c54281870302)) (q (w 0x178c32d865d0afe 0x11843b7864f0c96 0x1bd426584c308ba 0x28cc4d486c08ab3) (w 0x117423085590c92 0x1bd426784c30d6a 0x1c3c0c284f88ab3 0xb940d944f98e56))))))) (q (q (q (q (q (q (w 0x10442ae873d0eba 0x1b2c1cb82730dda 0x23240c286eb0be6 0x117423084f91556) (w 0x194a172c0af0356 0xb96172865d1192 0x13e638f86db0cad 0x284a376c2e50e42)) (q (w 0x77c2ac476f86de 0x4b409486428ab3 0x1ea611887a89363 0xaf24e7c46f0e4d) (w 0x156423949df873e 0x19c4237867493fb 0x19341f98658942b 0x273e4e78718944f))) (q (q (w 0x28be389846f0e39 0x195253ec46f0e25 0x1c5a542c65908de 0x1de2546c72508de) (w 0x2ab65138a9b8802 0x118439e875d07c9 0x1b6c54243e588ba 0x1b8c23786de9567)) (q (w 0x1dbe039876e956b 0x77c4fe83551559 0x2ae60ed86b0956f 0x2aee35c846f0d79) (w 0xf3c1724abd83b6 0xfd43924abf8892 0x1a842af826c9583 0x100455a4ac38e82)))) (q (q (q (w 0xd3c1ac8a2e958b 0x1c2c2378706958f 0x2b2e1fa870a9593 0x114c4e64acd956e) (w 0x1c9c13484a30472 0x98415783f50276 0x224c42887790036 0x22741b785590dea)) (q (w 0x1d042af884b010e 0x15343b48571050e 0x117c56684610fae 0x114e4fe881d1582) (w 0x23f40d88ac30e11 0x15642308ac90252 0x23f437e46f5956e 0x1bd44648ac7158a))) (q (q (w 0x27f42ac84530922 0x172c2008ab888a7 0x114e2ac8453157a 0x172c2a6898b0c99) (w 0x114c3298a850fae 0x2adc2ac845f08c2 0x130c387445383be 0x1ad43ee85598e22)) (q (w 0x132c17286b68deb 0x1ad43ee87110a92 0x1bd424883cf08a6 0x27c445a46f588a6) (w 0x1bf635a865f0e5e 0x1b023bcc0ff0405 0x132c51d84cf157e 0xc7435a86fd0986))))) (q (q (q (q (w 0x1bd404382d90dea 0x1c8216cc45f08ba 0x1efa37ac4c3099a 0x1cba40ec6b50fba) (w 0x255a37ac6f510be 0x217e32f872309ba 0x132c26686ed1505 0x1bd4248885f099e)) (q (w 0x1ad416c881d063a 0x281439942d988a6 0x1b9c2018a3a8ddb 0x1bf426184cb0cba) (w 0x1bb216cc2d90d6a 0x1cb2376c6b508a6 0x232438846fd9352 0x207616c86b50dda))) (q (q (w 0xb9450286db1519 0x2a142298491079e 0xf3c24882e5140a 0x114c16c881d0996) (w 0x28cc4d4864885cb 0x1ad422e846105ca 0xb9640e84cf05b2 0x2a344e088971425)) (q (w 0x1bf240ec45d053e 0x118432f872309ba 0xb9416c86b508ba 0x132c26684f88dfb) (w 0xb6616c82e50dfa 0xb9627084cf0e45 0x1bd41e782bb0e65 0x12e44e044f98fba)))) (q (q (q (w 0x1c6425cc7dd053e 0x13e4261872708de 0x1ca227cc6b508a6 0x41437ec6e907e6) (w 0x166a082c6b50dea 0x9cc07b83bd02f2 0x168c2af877d0ace 0x15343a083711096)) (q (w 0x224c0d9889d004a 0x21c35a845f08c2 0x11bc38c89f70dce 0x17f436086ff0e4e) (w 0x282c26184cf1476 0x156416c8453020a 0x3de35a86f509f2 0x13742e6852d0e59))) (q (q (w 0x23243eb87230e82 0x117423086ed0e22 0x2ad2082c0f70d6a 0x114c3ee8a0507fa) (w 0x149c03980b485b3 0xfdc38e44f9813e 0xf9427c45598dc2 0x2a341a58343103a)) (q (w 0x1f7414f82d90e3e 0x41426684531416 0xfc438542d981ee 0xb6455588c90687) (w 0x282c07b84cd0356 0xf96057810508a6 0x13e63a085cd0a59 0x2aac1f287bf0fae)))))) (q (q (q (q (q (w 0x6ac22e846105b2 0x282c05780f70d6a 0x3de08284cd08a6 0x2a0a082c0f50171) (w 0xe544b542d985ca 0x114c07b847485cb 0xf96200865e81ef 0x1ba2084c109125d)) (q (w 0x2acc54643e587ca 0x11140284453939e 0x12fc25e83c90b37 0x77c4e543c9915a) (w 0x1bb6265847a8d6b 0xae2106c3c10419 0xd2414842b991a6 0x3ec031811c8523))) (q (q (w 0x73a031c0e901d6 0xe9425440e984ba 0x78452f40eb885a 0x11b438a40fb81ee) (w 0x20aa08ec73308d6 0x210c08e403f807e 0x3ee07d80f714be 0x1fba1a4c98f1179)) (q (w 0xd6c3f7473386a2 0x217e22f8734903b 0x180c30f86db0c39 0x44406246db81ee) (w 0x22d60168050912f 0x183a016c02d112d 0x11bc30d48978802 0x784515492f8c2e)))) (q (q (q (w 0x262e07b892f12af 0x2b243a0837f067d 0x132c094875b0362 0x24bc4c589cf08a6) (w 0x11742308a85145e 0x23a4301433f81ee 0x3ec19f8aa501ee 0x3dc427892e867f)) (q (w 0x114e07d833f099a 0x11864e98a0d0db5 0x118426681e110dd 0xcfe07d833f08a6) (w 0xbbc55a80310561 0x28bc15087a11592 0x3dc49781df151a 0x114e26189cf0996))) (q (q (w 0x2b22230c8ad1181 0xd741ab8ab505de 0x130c54689cf08a6 0x28bc07b892f0996) (w 0xdfc441885e88a7 0xe5415e46db88ba 0x1b6c51589ce9107 0x21a440c8ac9156a)) (q (w 0x24bc0ef8a2f08a6 0xd6c528445381ee 0x77c07b892f08a6 0xbbc4fb860e88a7) (w 0x3dc0ef8a050c2a 0x3dc30f8a810c3a 0x130c26584530956 0x183a177c4530e66))))) (q (q (q (q (w 0xd341a786190db6 0x1854515847b0c3e 0x77c17787b501ee 0x114c177885308a6) (w 0x3de07d833f03be 0x129201fc219007d 0x133438f40fb8436 0x44402842ef8996)) (q (w 0xcfe0f888528223 0x114e397846d0e31 0x1b6e391846d0e25 0x24be397846b0e4d) (w 0x262e396846d0e2d 0x1424e7c1ef08ed 0x27ba086c117021a 0x4b433941178116))) (q (q (w 0x3dc2d6869493a7 0x1c4423687068b5b 0x1d84256896288db 0x256a256c45d06fe) (w 0x198a4adc7490f96 0xedc2c749ef8aca 0x139c2758511121a 0x6c40dc806f011a)) (q (w 0x17442a785c70f2e 0x27c623f837f092e 0x256a4fec2190549 0x119c439495b8242) (w 0x47e045847f023e 0x257a487c17b121d 0x6e4135806f011a 0x5ec2a2855b0ee6)))) (q (q (q (w 0xc4408b406f8242 0x28be23f8a1e92bf 0x20c42c882ff1219 0x1cf42d1877307b2) (w 0x15742b180890f2e 0x48413985470ab6 0x10dc4734a5182f6 0x1f2e3e587489503)) (q (w 0x1e7c32945c18b82 0xecc4af4a838caa 0x2a1636f862f12bf 0x2016094828b1009) (w 0x1952552c79f0dcd 0x100437446f98df2 0x1c6448186aa9567 0xe761ce81b0956f))) (q (q (w 0x5400c83ab0be9 0x48455187729573 0x2a8e377867109e2 0x2a8a46dc2e911b5) (w 0xdc42b64aa38d9a 0xe72161c3d70586 0x60c4864abd8baa 0xe0404588b6957f)) (q (w 0x2a0e541865c9587 0xcea562c9150ce1 0x19ca563c0150032 0x10c3374ac98086) (w 0x10c1fd8668959b 0x2b460218674959f 0x2a8a566c3571599 0x1194418881f076e)))))))) (q (q (q (q (q (q (q (w 0x11043cb873d0ee6 0x9ac15a855b0aba 0x8e4567814d02f6 0x80412c805100a6) (w 0x1dca220c21d04b6 0x15743cb873d1062 0xecc48a806f1547 0x1b4437b871515a2)) (q (w 0x14402982390882 0x87412d820104b2 0x17e41fd85ec80df 0xfec36f406f80de) (w 0x240c18885d884b3 0x96612c81a70916 0xa9412c893f0e29 0x2a8c2ad406f80de))) (q (q (w 0x966553817b04d6 0x1ba220c93f0549 0x1c1a037c35106ba 0x96456645d986ae) (w 0x11042ec83b3043a 0x1be1a8806f0bb2 0x96639e874510ed 0x9b456282390a75)) (q (w 0xe0404582590aba 0xfec31d453b8c6e 0x21de1d98311022e 0x14ec04589130549) (w 0xd7454288770c6e 0xd5c31a453b86a2 0x29461d98a5090ef 0x19bc21480fb0881)))) (q (q (q (w 0xfdc3868a3914a2 0x1bac2f986cb0dba 0xd441ab85d90e16 0x1bc29d835d10ee) (w 0x16f453f406f8922 0x1be03781e106ba 0x162c29dc7950755 0x2a2448c45d98ab6)) (q (w 0x16fa43bc4a70f2b 0x8e4021867b0bb2 0x1ca414c821d0402 0x163429d4a518cbe) (w 0x19041c0808b04b2 0x14ee394829914a2 0x8c452a83f70e59 0x69c53586410cf6))) (q (q (w 0xeac3c885be94a3 0x15143a0858b0abe 0xa9414c8a51108a 0x1c6c37487110a76) (w 0x7841a8835d06ae 0x1be037865f0e52 0x175453783151101 0x27c428884f1024e)) (q (w 0x168c525898514c2 0x173c3cb85650b0a 0x22f42e385d10b9a 0x1c6438a847f06fe) (w 0x17d437786cd0dbe 0x14ee3cf87268757 0xeac29d83fb1549 0xd44541835d06a2))))) (q (q (q (q (w 0xfec36e43ab863a 0xd5c329853b8e16 0x16fa1d5c3ab06ba 0x2aca2ecc5d90f26) (w 0x1bc1d5865f06ba 0x1a3c1ae8ab080df 0x57c339406f80de 0xeae24886570bb2)) (q (w 0x1e462538a891105 0xeac31c808b1009 0xd5c384831103c2 0x1b841a887130532) (w 0xeae32b871d06ba 0x1d22440c23114a9 0x69c09488cf919e 0xeac152848b130b))) (q (q (w 0xd4438983110cae 0x47a1d5c3570e12 0x1764564411f871a 0x47e32b811f0c72) (w 0x11fc08f89850549 0xc4414c83ab0e42 0xd5c38986e10e12 0x195c0f0835106ba)) (q (w 0x1bc34687230e3a 0xd741fd86b080df 0x1be03786490d7a 0x2f63d680bd03a9) (w 0x1ba08fc3f30d61 0x10f446c406f817a 0x51205ec4b11496 0x41c08841458326)))) (q (q (q (w 0x4460e28690820f 0x7743ed80c10285 0x50e1c086408183 0x198a037c0c100dd) (w 0xec44ac40c18f96 0x7563198634838b 0x190a1d5c05f07b1 0xe1c41645d98086)) (q (w 0x9b455f82728c67 0x2af40d4807891b3 0x1b4437b807991b2 0x25662a785650bf2) (w 0x1a2a4c2c5d112d9 0x2612525c67d1206 0x2566347872712b2 0x261609087ff0b7d))) (q (q (w 0x17442b2854f00f1 0x3d419b407992da 0x19a41fb867694a3 0x1c5c09485c094df) (w 0x29fe10b88ea8b83 0x19d2467c1a7119d 0x4443474a6f94de 0x2a0e3c9826c8223)) (q (w 0x1a4a053c0a70289 0x1c7a0a2c627145e 0x77423c4a8587e2 0x29e05387da9547) (w 0x1b823edc1dd0f41 0x47c35e4aa587e6 0xac615082b0823f 0x1ca24a2c945136d)))))) (q (q (q (q (q (w 0x233a4dbc65f07ea 0x1bc48d48cf890a 0x15a62b4851080df 0x22f2247c09f091d) (w 0xe444ef491b8eca 0x2af602e83da93bf 0x22723ccc3b30f31 0x7a45224315862a)) (q (w 0xd1c4f84a45811e 0x15944c1854f09e2 0x11fc1bf84970ba2 0x129c1ca8900868f) (w 0x198255fc4d3142e 0xb92562c22f0462 0x11da172c4a71512 0x40406b4acd83d2))) (q (q (w 0x40603d88d481af 0x12d425984890875 0x10ec4ff84b091ab 0x9b42e988f093ff) (w 0x12941ca89688ba7 0x80406b8206872b 0xbb417584b481af 0x6044fa8782840f)) (q (w 0x9c402f83da896b 0xc5603d831492d3 0x18da4fac3b707ad 0x1a0a567c62f13ee) (w 0xfb2568c68b13ee 0x16a62e683ed8b52 0xea273c12b09cd 0x37c04482c7029e)))) (q (q (q (w 0x14c428380d101ba 0x17c1ce85150a1e 0xe72044c3db1436 0x37e28884f11432) (w 0x177a1cec21d0f21 0x145600a85f30efa 0x18320afc49102bd 0xa1414086cb0ae2)) (q (w 0x1e460d48314850b 0x1cf453a4a19814a 0x1644471878694eb 0x1cc42ae873d0362) (w 0x220c25347878302 0x2a02441c4d3142e 0x119446f48e389ea 0x1cf42ad87970362))) (q (q (w 0x187409687310aba 0x157246fc6051106 0x28841c0826d04b2 0xd246fc8df0c02) (w 0x1bc46f4a178922 0x187425a860e91bf 0x180c0ef85bd13ee 0x257c1c089850c2e)) (q (w 0x239430d44b59442 0x293430e4a818302 0x18244ad86031502 0x12d430088df043a) (w 0x57c25ac06f0c0a 0x10dc166857482bf 0x12c419284f50762 0x119423381a91062))))) (q (q (q (q (w 0x3840dc81b3001a 0x1e5c29a873d0e8a 0xe04136855b0aba 0x18740af86011442) (w 0x177c306861114aa 0x25720afc4b500de 0x244a192c9ef0bba 0x295430e44379442)) (q (w 0x1bc0af8609064a 0x10dc304415f896a 0x57c118821b0c02 0xa920afc4b500de) (w 0x8e411f83258402 0x18260ef89f6896b 0x183c3c182590b3d 0x77c2de89f70c3a))) (q (q (w 0xe0448786170c06 0x18143008a2112be 0xa9425a821b043a 0x57e037815f047e) (w 0x113246fc3b70875 0x280413889ff076e 0x5e41e8894c889b 0x235621d89ff11aa)) (q (w 0x256e1be82fb07b5 0x147239dc73b0311 0x145405a83b70022 0x12cc2b88841050a) (w 0x1cf43a28529103e 0x119423381a90f2e 0x113c2ad855d0abe 0x1bc2b8c08704da)))) (q (q (q (w 0x2524192481f82be 0xc960af881f0472 0x235c04f885d0c45 0xffc28c495d816a) (w 0x22ec1d349ef87fa 0x257c1c08a18874f 0x1a6c294895c9177 0x189442a812b0abe)) (q (w 0xa141c085e10c62 0x1cf43a282591082 0x147c45d412b810e 0x253c48686250bc3) (w 0x171442a8515016a 0x4ac2ae85270b3e 0x9041218239010e 0xe0409686248257))) (q (q (w 0x21c39e82591082 0x243c4f9862292bb 0x22ec31e862509a6 0x253c02d890d0a3e) (w 0x9cc28a80b50176 0x25742ae85270b3e 0xc9410d821d0256 0x2524152881f0486)) (q (w 0x4ae037815f010e 0x1f5c23288dd0e39 0x156c2ae87970e7a 0x4ac30c815f84da) (w 0x27c42e432580de 0xc9625a83248a2b 0xe762488a3f0739 0x27cc32b80871309))))))) (q (q (q (q (q (q (w 0x1a9411f8619103f 0xe762488a3f073a 0xe9a42ec9f30cad 0x8fc15284a71512) (w 0x18641ce881f0472 0x19ca1d3c491147e 0xc9438f83a714aa 0x1cc2192c06f0256)) (q (w 0x154411f87410abe 0x1cc60968a8e874f 0xe9c152821d0c72 0x57a1d3c6730302) (w 0xe9c10d86a5047e 0x1c4c4d7806482bf 0x1b842a685cb1096 0x195c09087850372))) (q (q (w 0x18e440f824113e6 0x1b3c3798673073a 0x18640af8a3f010e 0x26bc49340658922) (w 0x1b842e58713016a 0x1b3c379818310a2 0x15442a6884b010e 0x9a442e81650c32)) (q (w 0x1d0407e855f1066 0x154411f81a70a8a 0x220410d86390d4a 0x57c38f8a3f00ca) (w 0x1bc0958619064a 0x10e438540658922 0x4ae3378a37056a 0xc6c21082fb1299)))) (q (q (q (w 0x10e446e883b0912 0x17cc27584ed0e16 0x19bc51b86eb0d96 0xedc3c3415f8f2e) (w 0x1d40af81ad1062 0x1e5c37586cb0be6 0x57e33788550ab6 0x59623288dd0e15)) (q (w 0x28dc2db815f1091 0x23343e0805303be 0x96c095865303be 0x1bc03286150e12) (w 0x4ac29b82a48257 0x10c25a8065146e 0x1e5c4a3870a8257 0x57e15286630ab6))) (q (q (w 0x6ca095c0650256 0x1cf42ad879702ca 0x18d403f826d0aba 0xa920b2c615154e) (w 0x4ac31a8165086e 0x18d2095c06500de 0x8743378a370e62 0x1854095815f0436)) (q (w 0xb92095c06500de 0x27cc329415f843a 0x6b6337890f02cb 0x57c31a807f14aa) (w 0xad410d81ac856b 0x57e0af863500fe 0x4bc03a812d0b85 0x1b2c2f987670e92))))) (q (q (q (q (w 0x20cc258816d0812 0x157407e87970e7a 0x8fc0d386630ab6 0x1c340af82a50916) (w 0x19430a812b1472 0x171a032c06f0922 0x11fc1bf88bd11c2 0x1c72095c6190c3e)) (q (w 0x15c4390847f1016 0x4ae032806f0256 0x57e4f88127068d 0x159455786030b8a) (w 0x187c1bf88bd0ba2 0x184430685df0c32 0x235c34d41ad80de 0x15742af873d0a52))) (q (q (w 0xad60c282730b6e 0xad4172caaf0cb9 0x232436a85fd0dfe 0x90c12081ad010e) (w 0xad6032812b0472 0x259217dc0870a8d 0x1cf441681b306ee 0xddc2e688bc8637)) (q (w 0x25dc34d87af0e82 0x1074208831b0aba 0x25dc34d4325810e 0x20dc2e885650a9e) (w 0x2a7417d8127064a 0x1b3c37984490cae 0x6b43908aaf0bee 0x8e41218241056a)))) (q (q (q (w 0x57a095c0650256 0x1844301898312d2 0x17442b285df0c1a 0x163c1db85cf0b46) (w 0xdfc45e85c70f2e 0x150c2738188835b 0x5a44f885110a1e 0x4d4135810112d2)) (q (w 0x163c25883b7035a 0x11fc2ef860d0c22 0x17442b285c70f2e 0x173c2d185cd0b0a) (w 0x57a080c37f117a 0x1834308860312ee 0x22f42e885650bbe 0x90c1208aaf06fe))) (q (q (w 0x186430f81010472 0x7c05d410180de 0x19e44a4893a803f 0x57e4648087121e) (w 0x149c46c85e10ef9 0x18fc1c082590aba 0x1bfc2fe808702be 0x8e417282431192)) (q (w 0x40403788c90ae2 0x246a0afc0650256 0xc6a0b4c639071a 0x12c41c4843d025e) (w 0x156c2ae8797105a 0x210438e826d08fe 0x1b3c37980871222 0x25fc4bc41898bee)))))) (q (q (q (q (q (w 0x20dc16782410486 0x1d042e688bd06ee 0x77c3c780b0835b 0x25dc2a3865700b6) (w 0x1d04425855f035a 0x8e404388410a9a 0xad629782bc835b 0x149a172c21902c2)) (q (w 0xe3405882fb905a 0x1fec00d82e50c72 0x77c0e4809f010e 0x6b4094865713a6) (w 0x62411c823f054a 0x4040af87210e3e 0x113a080c0650256 0x4ae178859100ea))) (q (q (w 0x15bc351856f025e 0x20dc45e8405059e 0x1e5c39e875d0962 0x1fb42ad855d0762) (w 0x1bac36585f304da 0x1a8c4d5415f88fe 0x1574208873d0eba 0x29c20c4c273072e)) (q (w 0x1a8c0d6c7410b9a 0x17cc0c48187121a 0x90c23f86eb0d96 0x17a42ea41898482) (w 0x104439e875d1356 0x49c13983970aba 0x2abc3294127830a 0x1b2c2f98189024e)))) (q (q (q (w 0x57c11c847f0dd6 0x1bc30a87090e1e 0x1820c4c10100ca 0x101401e84af07a2) (w 0x22f44d58383082a 0x15841cb87970eba 0x60c011855b0aba 0x142c486808312ee)) (q (w 0xf623f86a30372 0x2e2030c6a10e1d 0x162c27f859d0a7a 0x1c1c1d983370b26) (w 0x119c0298051118e 0x17cc35181b1121a 0x185438486eb0d96 0x34c02842e58472))) (q (q (w 0x1cec10c805300c6 0x18e37585f30cde 0x18a069c4150535 0xe0c1b980d30136) (w 0x25b445e863506de 0x1d042af85cd04e6 0x23340e4809f05ca 0x17cc030865303be)) (q (w 0x90c11c86eb0d96 0x57c11f82a50482 0x185438481ab0e1e 0x584297896a80c7) (w 0x12644b640d38432 0x6c069863500fe 0x77c0e4809f0ff6 0x34c096866e81a7))))) (q (q (q (q (w 0x1c3403180610ca6 0x8e411f82a50312 0x1854384870f02be 0x18603780650202) (w 0x118c031c8dd0d79 0x23c435e40658642 0x12ca069c5450f2e 0x1a5a080c4b111be)) (q (w 0x1244031848b006a 0x1941c0862b0f2e 0x15142a687970ed2 0x58651a89f282bf) (w 0x182c043815f1081 0xffc32486bb00de 0x18e232806282bf 0x19220c4c3f50d79))) (q (q (w 0x28d40c4829b93e6 0x18435b849102be 0xe0450b862a82bf 0x153c03187d685cb) (w 0x9642eb80650b12 0x18e32482e5010e 0x18c34b80d30aa1 0x57c30586b70252)) (q (w 0x18e03780610d76 0xc0c01485050af9 0x2ec02e89530556 0xa6a032c32707b6) (w 0x34e2488a350252 0x18e030815f00c6 0xecc35886090d71 0x57e1ed83d705fa)))) (q (q (q (w 0x206a034c06100d1 0x18410e8a35072a 0x22da172c0690922 0x210435c854d0ed2) (w 0x21443588a350b96 0x21c1c08a750a4e 0x172c47943258922 0x22dc05286b9016e)) (q (w 0x1ae205bc087062a 0xc0c2e583d90766 0x182c46b88510d62 0x147c05b837d146a) (w 0x13dc2788a350afa 0x212c3b485a311ae 0x91412381b50a9a 0x18ac1728697034e))) (w 0x21c2f586b3064a 0x1bc35d86b70c16 0x18403480630922 0x16f))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(11,19948973304261589440970756),(15,1261030437329993733),(16,1261048031395127301),(20,9740205152083120300036),(22,65289410679056260041703569),(25,8892344063958369763480),(26,842266049587937393),(28,1582216129874555527191914881269764),(30,1888129550448538295785748846166393662984109738498493456390),(31,8117409660680814141588),(33,12550774941),(37,14942214005766452543494),(40,11678236816),(48,628941247625155847090751414325),(49,5152358504695070872769142779789365),(50,479174070493854232392143212343079601340420),(51,139100771778741),(52,628941247625155847090751807541),(53,68010305578557651431817352),(55,1144037463540572278),(60,21104029974469940051260169932947824646),(68,144819869563929651336643578873489064720818433103015304341189967878),(74,14295670941),(82,1252047977422446610),(83,1085468676608696456),(84,122060220711065),(85,76775054659769705780805830),(91,42208120870462020589724817651430400036),(94,34894767854672817126366638836999545505940800405510),(95,6789194545579070529687),(96,571992890763812900),(100,10478164997470417035284),(101,386576056485764176822923853649611845582852),(102,284375701607113493118223389893878351553215545406029830),(105,9334917254002434809893),(107,119859385426076),(111,6247175296520074595593909734342662),(113,16174653609),(116,17114292374),(117,1139523418284466333),(123,974901),(125,1153060608666984621),(126,3383611),(127,117658147291287),(128,4259615216634865396629728193647335842953428998),(130,1261042532360593416),(131,95668317429913),(132,9445602263833815392413),(133,123706736386205),(134,106114550341785),(135,123708011561121),(136,131954818580532),(139,3579091735399373381661),(140,169328347856941),(141,1008911880453062808),(142,17047404663),(143,13423345728),(147,1393962651480534391648239238504754077455556614),(149,36264903321228662895958599023965354333022741118980),(152,163423802844818829279664062468),(153,139101711376537),(160,15101239489),(161,9371648620262064889941),(162,76168968166219540813561908),(168,66498742336053757865033852),(171,1261042532360593428),(172,1062955627482316973),(174,176480140107821),(175,871567822331820731924791132224),(176,92917054963776),(178,140751716122664),(180,554644290392851331150531534910),(196,12885426217),(198,17181614281),(199,132503030833310),(201,132503030800542),(205,16174817464),(207,9445602263284059545757),(208,797230050293841964),(209,3136315816840481939461),(214,51344007512726368503513450851386654726),(215,2176954514019643981832),(226,1585336894333083733),(230,104465953972377),(232,12953551029),(234,1139532212229275676),(242,117110136447129),(259,210015244378174),(262,1148541614467752134),(276,139101174309021),(294,106115691405456),(295,1153061707440644286),(297,12953575568),(300,1878051627853062164),(301,103366643671197),(303,140200551866512),(304,1777863),(305,17114267823),(316,16980353181),(322,1531340431739609141),(326,16980123829),(328,968391031631978653),(331,140754468634821),(333,140750373781544),(334,15101272263),(335,1638599),(336,1753287),(338,1523770),(342,7969957324525483360392),(344,972895181484925064),(345,1585335794821480533),(346,918838790206218397),(347,14942340130748496445506),(348,4237311749177297954312641969703057930632445958),(349,1144037465084567752),(350,1786060),(353,973127260261581627911117062210),(356,1531270608053706772),(361,13490389145),(364,141295700672576),(368,139100973129909),(369,71334740861516989100040349),(375,141304357847136),(376,2535571103424878000931331295461380),(377,12550840493),(378,4169401060404647960624),(381,1265580220942295060),(385,12396716465226405969936),(389,140202229637301),(393,1531277205727518740),(396,32039744327098153717252100),(397,567611759361705387738036231617834309959684),(406,1482773),(408,1139534415078654100),(414,4685909891720541347860),(415,140751918145689),(417,14228004948),(420,4686035995258887225412),(431,15237560108915519537171),(435,9335016377732713349272),(436,121510733250747),(438,115460533326962507700133950),(442,1585320401255981085),(450,1585329197751574557),(459,563017030878896176),(468,1135030266232471708),(469,1585320401456996369),(476,2576128491667288936085706539925510),(477,17114300603),(478,12913288357382577635358),(479,1153061707440677054),(484,1153061708514386064),(485,1008928926708973726),(486,14093884494344469569567),(495,37783433354947741056475161),(496,14020376775865171681388),(497,16107503656),(498,139651399876734),(501,462802796568922273944549333185950161879044),(502,231454445961252),(517,15495814521550950719530),(522,208915598762029),(524,1010261835289819438783794733076),(536,1711436585461579853),(537,3434468581164875986866982012495876718248116228),(541,2576145827663652890332513010057222),(543,115457101795695841316945967),(544,837739356189548609),(545,13503521126143666995246),(547,16108085422),(549,103367511472574634396368969),(550,2341916613345613504789304156764149093955006826230176677894),(553,1144052858179518583),(554,15237839337042702377063),(555,37783433377468488107073609),(560,140199075192976),(564,1715938536156971058),(566,1144031967324332116),(574,140750978744473),(583,15237690713304847761478),(598,4686036010103099531329),(603,1878047778421514265),(604,1157565306396909752),(605,193140408490553005318760169481),(611,1148557008301646014),(612,1157564200911765568),(625,1751936540138848260),(626,14352044320389790793794),(628,14955539120820718521864715124718321670),(629,1787965337157812228),(631,14794766178158820032578),(632,14610172612439680614406),(633,3318039),(634,1842008532686258180),(635,15089787958356128956422),(636,169882936098929),(637,292183169190877664491053121606),(638,3514653),(639,3547417),(641,3252489),(644,3166831055063889969479783024663517798005260292),(646,3350797),(647,14351918195407746891782),(648,14462598659850004201478),(649,15938536379319979958314),(650,12752068631),(651,1878068122742308914),(652,193140408490553001469529890820),(653,3481969),(654,25994340227052891329839108),(657,1153060609002537133),(658,2810137),(660,3449113),(661,3121433),(662,208915598884977),(663,986392784616775837),(665,3350811),(666,3416349),(668,3547421),(669,116561655005225),(672,3481901),(675,292763116058738708),(676,17114341560),(679,3547445),(680,1387155418434150425),(682,311984466277949301900057903110),(684,123158725009504),(690,3547457),(691,1585329197751713865),(692,20771337609745775615846075549136060422),(693,1139541012483276844),(694,14499618272979467206722),(695,14610298737421724516418),(697,240189082819596848264240037894),(698,15053020595190753755202),(701,3285329),(703,1080956277935153192),(705,2793753),(706,3449173),(707,187475122028636),(709,3383639),(711,14093884498194169839678),(712,14647012061241271173124),(715,14757962764753532796958),(716,17114292378),(717,1148550412170936464),(721,3514721),(722,102815948415129),(724,209464213405732),(725,3383655),(726,139652339499127),(727,9408924974859540627601),(728,141294761148480),(730,10478313637148706947092),(731,292763116058648581),(732,36876037919385275385397268),(733,141304223498304),(734,16980517048),(735,1441187619047579689),(736,594275901074192254640694140969),(738,175929444278289),(740,194072191909980),(741,17181630665),(745,4685981958109330391099),(746,119988322805682997972582406),(748,842265499831468072),(760,139100369035433),(772,14430052521),(777,16980123817),(788,84635064150085323951644680),(793,15385147560757058314260),(808,139103322169528),(817,175930383802427),(822,11400470688605705510937),(835,1950159805063110681),(844,563000536660877337),(845,51176860029092451087105306344711831556),(847,69288544883575885248661720469967413254),(849,119997251088368065554096134),(852,123708548587689),(858,132506252411049),(868,990873288727773268),(877,1144037465016688736),(886,140203907547320),(888,1153060607123480733),(890,141295700901984),(892,117661167321174),(894,17047289982),(896,140751918407864),(898,105561640067136),(921,14429790361),(922,1531274456545771593),(923,15101001881),(924,1153061708514181295),(925,2271823009066154195719340926566406),(926,3416373),(927,208915598770235),(928,3449141),(929,262470492037476332790507159556),(930,3416405),(931,2793793),(932,169328750534692),(933,228702781161520),(934,193138595101778536932424335364),(935,2629913),(936,17181352105),(937,828759099802067089),(938,2097333),(939,117110337872025),(940,140751784050841),(941,17181614233),(942,3416445),(943,3121473),(944,4612235510913945837630),(945,2629917),(946,25569009726),(947,169328750534676),(948,3514709),(949,3121461),(950,977391080570536008),(951,118211794935829),(952,169328750534697),(953,1387137825644060713),(954,1585335794821480477),(955,1860053724232826930),(956,7896062250843532099735),(957,1711436586065502237),(958,1261054628464893974),(959,4612235522459287830578),(960,140754602934465),(961,1585329197751697481),(962,3136275284443231715353),(964,38387896273766103323918406),(965,1482902),(966,1585336894333091927),(967,12752191511),(968,50583239565331),(969,1507391),(970,77380624540857926010773630),(971,3383679),(972,12987079838376353505309),(973,1535774205734699033),(974,13490364569),(975,572025878663061589),(976,14295695513),(977,14295670937),(978,2892097),(979,563009333223759920),(980,1153060607123366045),(981,14362804376),(982,1482900),(983,2150158270771006118235229424582662),(984,119311307309208),(985,14362681496),(986,140751918506168),(987,122610177507483),(988,38387896309796550080167998),(989,314473646569911886701293961296),(990,17181638837),(991,1157541660923265108),(993,20771479616322655426023469252228661254),(994,139103321915545),(995,1153039714187018292),(996,106115221594285),(997,176475576115236),(998,1531271707766587412),(999,10478313637148706897932),(1000,110513066680473),(1001,14362804249),(1002,106114617516182),(1003,1387155418031472665),(1004,238047824592932),(1005,14295572633),(1006,14295834808),(1007,228704928907344),(1008,1878069770600488980),(1009,208915598639163),(1010,208915598368813),(1011,208915733127213),(1012,11342651528),(1013,153941761531924),(1014,4686036009553142227006),(1015,1769641),(1016,14295834793),(1017,14496997545),(1018,139102650966209),(1019,76471347307679518604697624),(1020,140754468577477),(1021,1085468676877262984),(1022,9445872508950126370985),(1023,176475173322772),(1024,140200283406486),(1025,17114833112),(1026,3136315827835799674900),(1027,16980123832),(1028,1585335794821406800),(1030,1153060607593291933),(1031,1153060607123529885),(1032,117110337872029),(1033,123708548489385),(1034,12617949353),(1035,1153060607593193629),(1036,140750978621593),(1037,1153060607593242781),(1038,15100879001),(1040,140204712886460),(1041,4686035980413936468013),(1042,13422698598),(1043,742841404158726820813009616908),(1044,12617998511),(1045,102815948316816),(1046,1878069770264682516),(1047,14496350248),(1050,12618104422856248696854),(1051,208915733127276),(1052,14021056788618216644628),(1054,110512731136153),(1055,810717759499264052),(1056,1387155418031357977),(1057,14429913241),(1058,1387141124380270633),(1059,154485746286640),(1061,3514649),(1062,140752589332633),(1063,17181712537),(1064,1261048030589820948),(1065,140751918268569),(1066,175929444278317),(1067,1531274456545697812),(1068,1531271707766628372),(1069,12544222866020493402132),(1071,1531289300422533193),(1072,139104395632809),(1073,176478126571600),(1074,10330559527380601511961),(1075,959370087072440477),(1076,140751783927961),(1077,238710573137821704),(1078,27917819966),(1079,140752589611192),(1080,869295889998151766),(1081,4612235508165166907412),(1082,37783433354950489835978772),(1083,9445877019145481199742),(1084,309521886043776930732528926745),(1085,101167217877149),(1086,1531291499445788692),(1087,2072769),(1089,139104395690141),(1090,4612235510914080219156),(1091,139100369002653),(1092,139102986403949),(1093,238718269719216136),(1094,292760365736050696),(1095,12752167062),(1096,16175079625),(1097,382835108740276232),(1098,1955580065539952902152),(1099,109961363660824),(1100,1711436584387567645),(1101,238710573406298120),(1102,3394583760614417907732),(1103,123709958054038),(1104,1891580571160510556),(1105,129665264115436073886359572),(1106,140754602934459),(1107,140200685936793),(1108,1531289300422533140),(1109,1878069770264944708),(1110,17114325136),(1111,106114751733918),(1112,140202833797318),(1113,12618577332155284381778),(1114,905319193217540233),(1116,119997251088368065889599494),(1118,208915733127260),(1119,171521090038356221333438534353362356461574),(1120,12752068761),(1121,209460522156052),(1122,1153061707172241598),(1124,563003285439946777),(1125,104466155413661),(1126,12550865071),(1127,4612217488267354218532),(1128,36876591299175193877299220),(1129,208915598811243),(1130,19183601499384862266491984458786092074538493492709305941622790),(1131,1261030437329993745),(1133,30830265051100522454581254),(1137,172882219992864855859717451531254996451332),(1138,4685981958109330366512),(1139,123314344747336099095494722),(1140,10200883224),(1141,1540277),(1142,54406347864595531068506160),(1143,1769653),(1146,12544222866021097381913),(1147,35666780058375667285409812),(1148,35666780058377316552851476),(1149,11843246591220134420505),(1150,17181712599),(1151,1950159805868089352),(1152,119860459110452),(1153,14093884482798926438459),(1154,2097345),(1155,3579051196402905620505),(1156,1153039714186854441),(1157,12080021545),(1158,119688341966159519812812806),(1159,292763115857453076),(1161,571992890763812884),(1162,175926222889001),(1163,292766414929264660),(1164,9372085521659903320190),(1166,153933305774087),(1167,9335119958324179501084),(1168,123158724870185),(1169,119860459208768),(1170,102766959772414902783942681),(1171,215425143324316050159313223684),(1172,4169256927073287872532),(1173,140749031604268),(1174,1556503),(1175,139654889177207),(1176,12953493677),(1177,119860459012136),(1178,1974465),(1179,1860053724232704050),(1180,138551887888425),(1181,11611119674),(1182,4685909891719199440955),(1183,572010484829003835),(1184,1720444884832141391),(1185,1387141124380237844),(1186,3568225410830828503389053222119651370225238022),(1189,175926223003679),(1191,23623114831),(1192,18858123326),(1193,1531270607986597908),(1194,18790686727),(1195,17114833049),(1196,623976186147646732076914647069),(1197,1585329197751640141),(1200,169328347783188),(1201,563017030140936284),(1203,66498742336049359281422377),(1206,1711437685778554909),(1207,138553096503420),(1208,186923151433795),(1209,193520556802127),(1210,8264992624863697272860),(1211,175926222856209),(1213,63140865323836744350787125590515384326),(1214,229256563884091),(1215,25502392427),(1216,51176860029094264734161205663828672518),(1217,1441221704109383721),(1218,2398355981899217051668),(1219,517249969199395741771411336494911381028870),(1220,1711436583582261277),(1221,1144046261109710960),(1222,4612235516959917449257),(1223,1715922041267961924),(1224,563017029805154352),(1225,37783101264013717529911337),(1226,16980312257),(1227,5152177735525100379534804260659225),(1228,37783101264013718066782237),(1229,12987070839973862875153),(1230,175929444278313),(1231,12148121757),(1232,28683330126454147512456834814838538996538088325138),(1233,1085491220020011168),(1234,4612122914324446879769),(1235,153943774797832),(1236,4612235519707891253289),(1237,980563363679120083354257047618),(1238,21103644591356310488466182758950109190),(1240,94569274712101),(1241,17181638849),(1242,102761830983060319459549189),(1243,17047027838),(1244,34155290679404314486874137),(1245,102816686710957),(1246,16175079640),(1247,140202833797304),(1248,122060220833990),(1249,3136239260595223175193),(1250,176480005865580),(1251,4612194984565418827805),(1252,140204712853688),(1253,132506252411064),(1254,140204713033918),(1255,140751985451161),(1256,117659892261016),(1258,140752589594808),(1259,208915598630941),(1260,4612068869477637496854),(1261,1878047777414856729),(1262,17181712597),(1263,16980353237),(1264,140202833518745),(1265,2810197),(1266,12581210934708829569094),(1267,35666780080896418228256788),(1268,1261112361616613396),(1269,17181515929),(1270,29058670640),(1271,34155032303370849482776580),(1273,2097321),(1274,1585336894333091871),(1275,14430052536),(1276,140203907260585),(1277,1139531116745236628),(1278,103915459944506),(1280,1441221707330756655),(1281,12618104422856248696902),(1282,14430150840),(1283,102763306790158905553362969),(1284,1556661),(1285,17114734776),(1286,16175079639),(1287,17114603736),(1288,17114603735),(1289,120960709206164),(1290,117659287871532),(1293,119696643086575925438324742),(1294,1387137825039917075),(1295,563017030140936221),(1296,954846687443263509),(1297,12544348967910376710164),(1298,37782326446701833007431700),(1299,13423149096),(1300,141300197212272),(1301,17114833080),(1302,1157548257858814016),(1303,572025878663118877),(1304,141302344581184),(1305,141295700803648),(1306,141295566585920),(1309,1157557054086283376),(1310,905324692319314072),(1311,1157548257858945120),(1312,17114292408),(1313,4612235504316674449433),(1314,102816485187737),(1315,954862637341638700),(1316,16174817449),(1317,945850874408379425862156034100),(1318,16980517033),(1319,1581243),(1320,103367511432038389123637279),(1321,140202833682616),(1323,977398229275844760),(1324,1148535565274251415),(1325,14295695512),(1326,119697676230361337695944770),(1327,139648178249752),(1328,1585320401322975249),(1329,119860459044908),(1330,12953542825),(1331,1153060608667246805),(1332,132506252026009),(1333,3579060210200035606557),(1334,138550881255464),(1335,131954818514988),(1336,63140905975317496875534738511374712838),(1337,212949262507803467967247810566),(1339,208915598680141),(1340,1531274456545304595),(1341,12544200348022960726041),(1342,1008923972261961824),(1343,16980074677),(1345,21476343873),(1346,131956428562528),(1347,1157548810836099116),(1348,140754468577468),(1349,140204712763580),(1350,131955757604976),(1351,2398315446753187569689),(1352,1966121),(1353,1966248),(1354,115461271021070226872057908),(1355,98962891939877),(1356,14362222678),(1357,1638441),(1358,8855446054062535483441),(1359,8855247895676850700337),(1360,1080962877890625573),(1361,14496899225),(1362,123158724927584),(1364,138554572242985),(1365,72543814273084859612110960),(1366,1638568),(1367,1556649),(1368,109963243216948),(1369,139651399532585),(1370,117661166919752),(1371,945862360236710454566627057729),(1372,1540348728224423943),(1373,117660630048832),(1374,1585320401322516489),(1375,9335137972173403299892),(1376,16107044905),(1377,12544222867120810532893),(1378,1139514620110077996),(1379,1540295950055694343),(1380,1008909131405066284),(1381,14227767337),(1382,140751985352857),(1383,828748099115089948),(1384,828761293254623284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1857798,get4 s1857798 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1857798 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a405b81610c91 0x1922034c49100c2 0xd62488129006a 0x964324859f02bd) (w 0xd431583810252 0x1aec30586b7010e 0x21c29389e8806b 0x8e430586b713b6)) (q (w 0x4a432481df034e 0x1bc03080350d2e 0x192201ac06900c6 0xd406940638252) (w 0x1b0201ac06100d2 0x1bc35d860b1192 0xd603086b7006a 0xa92030c1d7037d))) (q (q (w 0x23ac10b861b0ba6 0x1a601a806f0c0e 0x1a405bc2391411 0x1a603780350c0e) (w 0x8b4135817b0c09 0xbe405e861a81a7 0xf6c2e5860f14c2 0x1e5c2d187b90c2e)) (q (w 0x156c2b1848b127a 0x18410b80d3054a 0x2dc30c85df0c1a 0x8bc44140d389a6) (w 0x185c2e5889682bf 0x34c03984d3067a 0x18640af86010702 0x34c430860281a7)))) (q (q (q (w 0xd430380690c3a 0x80433e406980de 0x1a3a069c239047e 0x2afc0afc69107f2) (w 0x1a2a0dac03502c3 0x134c19e89070f8e 0xd40af42478102 0x6d4313824705cb)) (q (w 0x6d603480350d1a 0x156c3cb89091495 0x2b14152823f0b7e 0x1422123c4d3043a) (w 0x25dc00782cd02f6 0xc9c139826d1306 0x14d43a2855f01c2 0xc5604085270a52))) (q (q (w 0x1a0c2e5833d0d15 0x2041c0831510ca 0x179c26982470c4e 0x8fc54a42478d0a) (w 0xb92192c2a50916 0xd434681b5048e 0x61c226406980d2 0x1c28c41b584e2)) (q (w 0x3e0078064800f 0xecc032c1df15a1 0x1a3a123c3d70f06 0xcf634882e587e2) (w 0xd40348645149a 0x1e643c1806480d3 0x60447643478702 0x2b141528a4d0d22))))) (q (q (q (q (w 0xc9a1cac645043a 0x14a42d180e1001e 0x157c2b185350e8a 0x204224826d0aba) (w 0x1e94136400f8702 0x3c3488347073b 0x3e32283950c4e 0x15b42878487087d)) (q (w 0xe5618185790aee 0xb0616082c507d9 0xaae15581010729 0xb16139876301b9) (w 0x6fa01cc0050071 0xa0415541bf83a6 0x2ec193887d12a6 0x1d142948955040e))) (q (q (w 0x156c2ae855f0f2e 0x21f2103c3db038a 0x1ee42cf82ab8e8a 0xa21cac3b713ea) (w 0x2c0c2843b0512 0x218c138400b8502 0x2ea140c1870602 0x158c29485a3157a)) (q (w 0x23ac03442898abe 0xf462ec8622874f 0xfb646b8183108d 0x158c2d18395040d) (w 0xa261368289040f 0x1eb2202c3810102 0x1bc1d3822f0132 0x205432b406980d2)))) (q (q (q (w 0x102601386e0874f 0x12440a884a10ea9 0xa920a8c8eb042e 0xb8611c823f05c2) (w 0x6044728a7f0549 0x2184339871d0e3e 0x11fc3b044218be2 0x108c16088a0886f)) (q (w 0xa2c2d484928583 0xb043d783030826 0xdfc23f81c507b6 0x71a160c4f70afa) (w 0x1a4a21cc23903a6 0x24b419b443b886e 0x25dc16043378622 0x112445e85d10aca))) (q (q (w 0x90c34286810bce 0x1a4c1bf86450482 0x1722160c64502be 0xb04349837f08fe) (w 0xb0621d8239155e 0xb0200fc085003d 0x10dc01a8069016e 0x10ee2558267063a)) (q (w 0x6f221fc01514e5 0x1e4c202444d842a 0xb0430f844d0c7e 0x1a421d806f006a) (w 0x11362558267063a 0x298417c80bd0e4d 0x12cc36a85fd07b6 0x156c3cb85630b46)))))) (q (q (q (q (q (w 0xbe611f848b04da 0x13bc01285210c51 0x17f4393843d017a 0x12c425986ff0daa) (w 0x27dc37382f906fa 0x2adc48183cd038a 0x158c3cb85290b46 0x8fc136855b0abe)) (q (w 0x187c22682a50916 0xc74034843b00de 0xb040eb84ab04ce 0x99c18e803500d2) (w 0xfa419340bd8956 0x22f403985cd0b0a 0x75c05e837f0382 0x4e421f80b88583))) (q (q (w 0x16144bb827314f2 0x17442e6856509fe 0x4e61bf879f117a 0x4e217cc793086d) (w 0x191434282410486 0x1bc30380bd03be 0x99c18e803505f2 0x4e621b82c10956)) (q (w 0x157c070814f04e5 0x2d429385290a6a 0x18fc4478381013e 0x84c10a861f0cf2) (w 0x7040de8073042e 0x8fc11c82a503ae 0xb062d1894e829f 0x12ac133806f029d)))) (q (q (q (w 0x18fa0a7c139017a 0x6f430f8215080a 0x99c255806f00ce 0x2f2033c14f0272) (w 0x1bc09c861f0fee 0x46a17cc2670956 0x81c1b7896701ce 0x1eb4039826d07da)) (q (w 0x12ac037831d11d6 0xbe40a7813904ce 0x1e0c30e40e780ce 0x168c4fb88610c1e) (w 0x24f41c085630c2e 0x180c443860104da 0x14a405a42f98c3e 0x9b40e5855f013e))) (q (q (w 0x1bc17c87ad00e6 0xa9407382670956 0x75c09c814f00ce 0x13fc25d80ba80cf) (w 0x1e0c4ad81b50bba 0x39e14082071402 0x12c405d800b064d 0x167c3cb84ff0e8a)) (q (w 0xec4073859d0b4e 0x143c28082710f72 0x2e14082071402 0x2d40388927087d) (w 0x48c0bd82c511ae 0x19840408381062a 0x34c10e821b0c4e 0x90434286810bce))))) (q (q (q (q (w 0x34e11f867d0486 0x1914073c1df0f25 0x81a069c60701a6 0x2041c0826d07da) (w 0x48c0b086268247 0x1bc30380bd01a6 0xc7401a81390d26 0x53e03384ab04ce)) (q (w 0x189c0a781251589 0x1a4c06986070246 0xd405e80670272 0x99c255806f063a) (w 0x167c155800a8247 0x2041c08347072a 0x191434286810bce 0x1dc0428130824b))) (q (q (w 0x181c09186810bce 0xc7401a80bd00de 0x4c603384ab04ce 0x1d141b683e90645) (w 0x9b42ad855d0f2e 0xa241b7890101aa 0x1a44092862701d6 0x48c322800f149a)) (q (w 0x181c09c869301a6 0xd433080bd00de 0x19c2558267063a 0xe5400540d58262) (w 0x28c2b380648017 0x2ec00489ef076e 0x176c27f85a3016a 0x28040c381010bba)))) (q (q (q (w 0x1a1434085e704e2 0xc92032c48b0c8a 0xdf4032855b0f2e 0xa94245800b06e2) (w 0x1a042f3813101aa 0x34c52686910d0a 0x181c0918645017a 0xd403781390d26)) (q (w 0x19c2558267063a 0x121c27a88e68017 0x1a1434085e70202 0x91c4ad81c50f2e) (w 0x9b42ad85630b46 0x48c3228a4d0d22 0x4e405e869301a6 0x19c303808500ee))) (q (q (w 0x12ac037831d006a 0x238c228406584ce 0x1a042f380650602 0x158428d81810d0a) (w 0x9b42b185a3048e 0x191452686910016 0x2f434980d30246 0x181c04280770272)) (q (w 0x1bc18e803500ce 0xa2032c2670956 0xedc27285670a02 0x35608088d5090e) (w 0x354180883f08a1 0x222403280bb0012 0x7144ad824706de 0x1e5c294851b0b46))))))) (q (q (q (q (q (q (w 0x156c2af85610ac6 0x1a44005826d0302 0x48c322800f149a 0x4e434980bd01a6) (w 0x181c34286810bce 0x1bc18e803500ce 0x2642005c2670956 0x19cc31c817b071a)) (q (w 0x11fc4758213042a 0x8fc35280690e42 0xc7401a800b0d1a 0x1a32007c4ab04ce) (w 0x99c18e803511d6 0x1c82032c00b0956 0x19e116822b02d2 0x19c339817b1045))) (q (q (w 0x2c346800f00ca 0x12ac133831d006a 0x8bc08d8150801f 0x19409a800f0e42) (w 0x1bc18e80350d1a 0x3e00582670956 0x84c033823f0d49 0x174427f89e880cf)) (q (w 0x11fc1c68081092e 0x8540e987210c72 0x8e411f86a5042e 0x79c09f40698cae) (w 0x195c034826b02e6 0x1940378619001e 0xc7401a800b0d1a 0x19cc0ae84ab04ce)))) (q (q (q (w 0xd4346806500ce 0x2c2558267063a 0x3c210865680cb 0xd434680650e42) (w 0x2c2558267063a 0x191c10a86228017 0x1961bb8496801f 0x29a033c3110895)) (q (w 0x263c3bd40698062 0x128a053c47f071a 0x123c0e540bd8732 0x34e14c88590b02) (w 0x1dea06ac2a1055d 0x234c18d40eb8ebe 0x14ac05a41018eba 0x15742db81008247))) (q (q (w 0x784303412584e6 0x17344bb897a8263 0x2a8442087410abe 0x1b4c37d85fb0cb6) (w 0x48c3bd41398d22 0xfcc31741238102 0xbac3c4413f8c76 0xc440a7c2e905da)) (q (w 0x224400541518dde 0x213a0aeca93155a 0x1d3c331416189ba 0x6d64488a9282d3) (w 0x71637283f30e49 0x2c1f888131049 0xd643f741cb82ba 0x2c1f986e5040f))))) (q (q (q (q (w 0x72c123c72502ba 0x2c40e861a8397 0x1a6a138c3f102ba 0x210409782818b8a) (w 0x90c2fc86d10d1e 0x153c4a0826d0482 0x171c2e887970aca 0xfc420b847f106e)) (q (w 0xfdc373427184e2 0x57400582070513 0x72e0e582710e4e 0x91a138c3f30dc9) (w 0x13744f941cb8396 0x72c005815d048f 0x13743aa868e8397 0x34e18880d28533))) (q (q (w 0x181a162c4d513e5 0x57217cc1f103ce 0x2e00581cb058a 0x1c92069c32d01a5) (w 0x10a407d415d87fa 0xc560f887c48397 0x2e218dc8430e31 0x1982192c0850052)) (q (w 0x74c43d43478086 0xdc604080b486db 0x6ca063c0c70405 0xede03d83958352) (w 0x26f21f4c2dd0525 0x6446d429d853a 0x19e23780668033 0xb0a01cc0550071)))) (q (q (q (w 0x59c04442c3929e 0xe600980388113 0x18921f6c0f7119d 0x2092202c21d0436) (w 0x11ac255811d13ee 0x11ac34781d70016 0x1a3a210c00b01ee 0x2c07b843788d6)) (q (w 0x10f621b800a8877 0x297c08e835111dd 0x11ac347800b0956 0x13744ea444b8016) (w 0x1f741fd860e889b 0x113e0d5844b0c2a 0x2a42228c3f10e19 0x11ac227806f02c2))) (q (q (w 0x2682227c4ab04ce 0x113c30d42cf859e 0x112c3ab870a890f 0x113e243844f0356) (w 0x180c243ca5711dd 0x113c0d5844b0c2a 0x114653484508913 0x194c385846b00de)) (q (w 0x113c3ab84ab04ce 0x75c0d5844b0912 0xe841c982bc889f 0x23a43d986028913) (w 0x3dc00586150696 0x1fbc301448b8c0e 0x122e227848b11d2 0xd441ad85ad00dd)))))) (q (q (q (q (q (w 0x113c2258688891f 0xffc0b0870c8897 0x12ac133806f0ca6 0x1c2c22880f70016) (w 0x2c13384ab00de 0x112e245844b01ee 0x10dc03781610679 0x1d6a0b0c4ab04ce)) (q (w 0x99c0378a9309ba 0x112c0b080f70956 0x1fba0b0c44f0916 0x12ac133844f091e) (w 0x24ca0b0c1610916 0x13544fd83310ff2 0xa4c16d815a8663 0x10844c5415b87d2))) (q (q (w 0x1c32149c4ab08da 0x2c36e86530806 0xfa61ff865285b7 0xb6c23587250842) (w 0xa940b480ba85b7 0x23ac3d6821300e6 0x2b2c329416982c2 0x21bc08e44378016)) (q (w 0x11ac34784dd03ae 0x47616d84ab086e 0x1b7416dc3fd0e19 0x1084348444b8016) (w 0xa4c1a687f30d12 0x1a22227c11d0896 0xa62228c4dd0ea2 0x113c228800b08d6)))) (q (q (q (w 0x9c0b4411d823a 0xa660b086dd0ca6 0x19ba227c4251319 0x19a214cc44f0532) (w 0x114622e8401089e 0x1cc1bf897500c1 0xc8e22f8323063e 0x29c19188ff0b11)) (q (w 0x75c22f80270516 0x12b437040a7829a 0xd22053c451014e 0x193432b828b06fe) (w 0x1c9c0b0845f014e 0xa6432940a788d6 0x29e22e80a70e1e 0x29c34184010c89))) (q (q (w 0x1742053c11d086e 0xa660f387e70d0e 0x19bc3fd801b02d1 0x58400581e70532) (w 0x29c005844b0e1e 0x11ac256871c814f 0x11ac385846b0e4e 0x1a22053c11d014e)) (q (w 0x29e053811d887a 0x5a607b800b0a75 0xa66183842b05c5 0x12ac13382470069) (w 0x194c1f8870d01ee 0x5a438580f70016 0x29e05380f70016 0x2aa0b4c3b30fd9))))) (q (q (q (q (w 0xecc50f40ab8696 0xb8e0eb87aa848f 0xc8e0b08307815e 0x23ba1a4c3f50d1e) (w 0xd24347843d8696 0x91a1a4c3f5014e 0x1ecc32c424788fe 0xd240b083f3015e)) (q (w 0x5cc0ad86768897 0x15943ae826f0fce 0x8e42c785dd0bae 0x11341ee8329038e) (w 0x12ac05581d70f6a 0xa7c4e083ad0696 0x56c506869082b7 0x11ac1f8829f0156))) (q (q (w 0xd2c41740ab8956 0xc8c34140ab8156 0x29c055815b8896 0x85443340ab8692) (w 0x1a4c21e815a8647 0x9b2055c0a70156 0xf20adc07f0ffe 0x1bbc36685f5035a)) (q (w 0x904121812901ee 0x25542928ac6807b 0x5a607b8168835b 0x108c22183b9095d) (w 0x1e5c2e6883712fe 0x1a8c2d985450e82 0x11fc07b890d0096 0x1962025c2410486)))) (q (q (q (w 0xfcc39284dd13e6 0x6a4178432987fa 0x6cc41b897f13ae 0x9b42ae873d0eba) (w 0x1b921a4c12f00fe 0x77c371844d07e2 0x29c194c3290c9a 0xfcc38a43b99536)) (q (w 0xecc17f87de87bb 0x6b4025847f0d3e 0xf741f9871d0766 0x1f62025c3fd01ee) (w 0x1bbc0a785dd08ce 0x192a0a7c0f71282 0x8e402582ff955e 0x12e0b0847f029e))) (q (q (w 0x17d4389869f10d9 0x1ecc32b43dd88fe 0x53c05783dd02d2 0x5a4367414f88fe) (w 0x584025814f0d9a 0x8e455786548097 0x9403a888a829f 0x15bc4d6859109d6)) (q (w 0x168c1d5869a804b 0x17442e783970a9e 0xdcc012897f0826 0xecc0d689630706) (w 0x11fc07b83f30e3a 0x176a012c2410486 0x11fc4a086f30582 0x53c17f8024835b)))))))) (q (q (q (q (q (q (q (w 0x58407b81ad0472 0x29744bf812a804b 0x15741d8875d106e 0x17d4389826d0fda) (w 0x4bc23f80f70d9a 0x1c7c07186728257 0x4ac0b483fd0cae 0x4b409781ad004a)) (q (w 0x960b080f70096 0x2e405a83ab000d 0x1574293859f04e6 0x164418c8516800f) (w 0x1a7c52e897f025e 0x72404f80070eba 0x8e412182410706 0x77c1d9816912c6))) (q (q (w 0x1b142f686df0dc2 0xee4012864d0db2 0x2ac23f816101ee 0x10ac22d40079536) (w 0x77c3e98160804b 0x13c42a786a28097 0x2ae3f3817f0ba2 0x2a6c25583290575)) (q (w 0x1a6a003c0a7000e 0x24e2071c2430482 0x77c52d412b800e 0x19740d6c0af029f) (w 0x58405380070256 0x1a242d6800a800f 0x175403a88b8814f 0x25dc486812b8d46)))) (q (q (q (w 0x1c92160c5650a9e 0xbfe210800b08d6 0x193218cc0f70069 0x1b8a194c3f707f2) (w 0xca619486590806 0x3cc1b28075059d 0x163c3b388370fc6 0x1e5c39e875d03fa)) (q (w 0x11fc2ad855d01fa 0xb3e0d3823f01ee 0xc8a1b2c07f1225 0x24dc167432383ae) (w 0x69c07b847f0ab6 0x2ac4f642cf86ca 0x90c3f3812d0ba2 0xd240ad40ab8482))) (q (q (w 0xd263b287e682b7 0x77c21085bd0d21 0x77c32843658d12 0x99c1b280f7006a) (w 0x77c50243658956 0xec603f890e8757 0x1c321a1c3430e19 0x1c22149c2930016)) (q (w 0x1a2a1dcc6db0016 0xd434444138b82 0x108437244238956 0x3dc21144438dba) (w 0x11ac32c444b8d12 0xbfc16d444d8016 0x2ab400388610886 0x2c162842285b7))))) (q (q (q (q (w 0x1c13384ab0b5a 0xb6c1b282db155a 0x1eca003caad000e 0x12c55642c5815e) (w 0x1e55680070756 0xb6e188866d0aa1 0xbfe10a82130c49 0xbfc31382190cc1)) (q (w 0x22441038a9286cb 0xfc431d4443800e 0x188c115864288a3 0x11ae1ff864488bf) (w 0x11460c28a8f08a1 0x12ac00584ad0db5 0x91c17f82a48917 0x194c383844f127e))) (q (q (w 0x110c23f848b0e12 0x1c3c229800a85ff 0xbfc34444538956 0x1c1a784530916) (w 0x12b400542ff8886 0x114e344868d0d26 0x110c22982ff11dd 0x110c25582670632)) (q (w 0x124e1aa88ee85ff 0x191217fc00705fe 0xbfe17f84999216 0x199a250c55d12ed) (w 0x1c72256c62d0432 0x12ce32b84af87ea 0x12d64b6807f1185 0x29c225dc3f50c75)))) (q (q (q (w 0xb042ae85d112ee 0x12ec10c85e50d3e 0x113c09484b5095a 0xb06120824308fe) (w 0x139633582190c61 0x157c34f852912a9 0x1394160826d0aba 0x30415284b5095a)) (q (w 0x58423f844f0252 0x9cc02b87ce8183 0x15942a785390d36 0x1fc25a85d1025e) (w 0x190c10c862312da 0x90c12080ab054a 0x178c3278161047e 0x27f432142418c96))) (q (q (w 0x56c1a482cf0c46 0x178c325824104da 0xbfc25980c10c9e 0x1c9a060c44302c2) (w 0x304120c65d07ea 0x85412386348183 0x1c24211893f054a 0x99c245846d0e0e)) (q (w 0x114a121c4430956 0x91e00580f711de 0x12ac387892f0015 0x1fcc123844a8583) (w 0x110c1338243069e 0x3043f880070182 0x1fc41604243800e 0x30600380c10486)))))) (q (q (q (q (q (w 0xee2121c44d0ca5 0x20445442478956 0x18dc1b787450016 0x24fc4b3855d0e0e) (w 0xb84152811b04da 0x12441338217045e 0x91c0b080af0182 0x12ac053411b8886)) (q (w 0x12ac13385ad006a 0x110c121811b014f 0x90e00384930237 0x28fc160c3f10e39) (w 0x304248844308e6 0x11cc269815e85c3 0xd5412180c10c8a 0x18f20afc0070236))) (q (q (w 0x26c422886770762 0x104a17fc21b043a 0x58417f82a5127e 0x57c23984d307c6) (w 0xd54060824305c2 0x1c1a08dc0070236 0x29c21082170882 0x16f41aa8293048e)) (q (w 0x30422187ef03be 0x36a08dc0070236 0xd3c477415f81a2 0x90e003811b042f) (w 0x91e54984d30319 0x99c221843b0896 0x1fbc00380c10486 0x306003811b069e)))) (q (q (q (w 0x6d4003411b91d6 0xa940218144836b 0x113c49f83b30cc2 0x51623f868b0d1a) (w 0x1e434f84a10079 0x1bbc36685f50e26 0x21aa01ec12908fe 0xcac03985470276)) (q (w 0x12bc1d9896306de 0x4a423f8161007a 0x1bbc36683dc807b 0x4a401e84af02d2) (w 0x29c1aa814502c2 0xf608d8007036a 0xa9451780ab07a1 0x191449f83b302d2))) (q (q (w 0x178c32586570caa 0x6d40b0803d0c9e 0x10da01ec2410236 0x1e608d811d01ee) (w 0x29e00382170079 0x2ae133843b0895 0x12ec25783f512b1 0x38208dc1b5014e)) (q (w 0x14e4071827300ae 0x1744097855d0a9e 0xe1c03f84b5105a 0x1914311815b12da) (w 0x193c2f1864b0cae 0x58405381b50236 0x8fc15a82a481c7 0x1c14880c10472))))) (q (q (q (q (w 0x1cc4b0890a8237 0x1d7445e836f1426 0x46c136855d0e7a 0xa9429789328237) (w 0x190a08ec239047e 0x9b41a482cf1276 0x46c3278645023a 0x2ac06080e30522)) (q (w 0x29c003803d036a 0x172a01ec24102c2 0x91c03c40a789a6 0x12c01ec007007a) (w 0x1e003803d0c12 0x1bfa01ec1a711a1 0x192025c94108fe 0x13cc2ab40658906))) (q (q (w 0xe242184079814a 0x120416584ee8157 0x125c24e88ab12e2 0x3063ae80650e8a) (w 0x25da071c4cd049d 0xaca08dc8d70e9e 0x276208ec7e10b3e 0x1422091c12308c6)) (q (w 0x38402d800505a2 0x162427f85390176 0x2043bd849d10fa 0x5160918015071a) (w 0x16c00282cd0a11 0x161405d80e1064e 0x17442e684ff0a72 0x541c68081028a)))) (q (q (q (w 0x21f43bd40158246 0x9cc2ae87450eba 0x561c68081002a 0x19cc3388a87049d) (w 0x1dc03c888c828b 0x11408d80230492 0x27e432a4045800e 0x19044fc863c80f3)) (q (w 0x3e0f9800f042a 0x1eda0adc1670aa9 0x162c033416986d6 0x2ac4c38272836b) (w 0x12f41e1859a842f 0x1bba11fc4d1097e 0x26fa120c2e91406 0x64c2d7424383ae))) (q (q (w 0x134425f83c3047e 0x21c0c381248327 0x23da123c6990712 0x21c092429181ea) (w 0xda092c6990712 0x5cc206806b0326 0x15943ae8273092a 0x1a0c03385930b1a)) (q (w 0xe6c02089a307ce 0x2bc5218627022a 0x1a2c18884bf075a 0x240411f830f01c6) (w 0xde266868f077e 0x2e40b9801b00d5 0x159427f83e704e6 0x164c08a839b0082))))))) (q (q (q (q (q (q (w 0xeb409188350c4e 0x1a0c0da855a8083 0x77c0b3803304e6 0x27c07a88010aaa) (w 0xdc24282a50082 0x179c3428007015e 0xc3c02984bf075a 0xa841df8901047e)) (q (w 0x1a2c266868f08de 0xde05b823901c6 0x6041b28829088d 0x59c0c080150d22) (w 0x5605b86910d0a 0x11aa020c09f01d1 0x1a4405b8239155e 0x27ca01bc0b7006e))) (q (q (w 0xcc37c405389a2 0x93c035c2a1015e 0x45602980f589a2 0x162c03387850cb1) (w 0xa644d888410a8a 0x12fc1d6831d052a 0xa8405780530066 0x1a641b784d1049e)) (q (w 0x19320c9c239006e 0xcc0c981b59536 0x93c15080af00a6 0x18ba0c9c23909a2) (w 0xaf40c98623100a 0x1a641c680530066 0x93c15081150622 0x8e405784d1077e)))) (q (q (q (w 0x19a029c037010e 0x1b94392885913c6 0x151a08ac1df14a6 0x45409c8aa102ce) (w 0xa4434c83770712 0x12fc38b83ad0622 0x8e402984cd01c6 0xdc04380f7016e)) (q (w 0x4562e6898680a7 0x4e62af85cd042d 0x20b42ae419380ca 0x8fe0ef8262842f) (w 0x294c131c3fd0dbd 0xffc32a429383be 0x14c11c80e30526 0x4e43a085508527))) (q (q (w 0xa4209cc0070aaa 0x91c09c429581f2 0x247209cc69906ee 0x91e1998ab90a4a) (w 0x92400880030aad 0xedc42085510f9a 0x164c2c6854f0e8a 0xccc00381390482)) (q (w 0x21c1238311052a 0x2794142400381ee 0x111a008c0f70506 0x4400181630892) (w 0x133425f84bd075a 0x2bc02982930622 0xe01b8239063a 0x3d201bc2eb0481))))) (q (q (q (q (w 0x14e127871713e6 0xf207ac0e90549 0x22443714247890a 0x5cc206845a849f) (w 0x15941bf8273093a 0xacc2cf875d0b4e 0x12fc1d680030d1a 0xc2405b82390996)) (q (w 0x12fc1e483c51202 0xa0e05b82390996 0x15943138855068d 0xacc08e85a70102) (w 0x3040328596823b 0x54139855d0eba 0x4741d680f90982 0xdfc3428239000e))) (q (q (w 0x1a2c1418aab0d1a 0x2dc0578003063a 0xc9405a4015854a 0x286c3c1843f0a06) (w 0x168c13985c514f2 0x173c2b284ff0b0a 0x264c24b85d10b9a 0x54242823b047a)) (q (w 0xc7405782831556 0xdfc34585e70d0a 0x5605b80030d1a 0x96184819d0049) (w 0x27cc060c3f50cad 0x232417780f98e3a 0x49208ec003002a 0x17dc36786f30302)))) (q (q (q (w 0xa9456480031192 0x232434c838d0c72 0x21c487419d8006 0x2abc1ff86568507) (w 0x54464811d0472 0x162c19b40158006 0xacc347859d08de 0x8e426584bf075a)) (q (w 0x2dc001868d002a 0x60420f87a6823b 0x48c10183650527 0x77c0e4809f01fe) (w 0x105c3d340ff815e 0xdfc07f8a9f0247 0x8e433e811d0d22 0xc34680150666))) (q (q (w 0x266c3a6411d816e 0x12fc2d184cb0d22 0x1dc04283ad0b9e 0x8f44428963092e) (w 0xdfc08e84850476 0x1a142f386810d1a 0x5400180b70472 0x13429783ca80ef)) (q (w 0xa0c339882b0432 0x12fc34c838d0c72 0xccc3528aaf0cae 0x1dc4648239002a) (w 0x1dc46482ef0006 0x21c1238077033a 0x54188807701ee 0x562e681928007)))))) (q (q (q (q (q (w 0xd3400386b5136d 0x2161ff865e80ef 0x1c8c03b872d01ce 0xc05b86951192) (w 0xc003871b000e 0x42c4d183e481cf 0xe342aa864102c6 0x17fc34c811b06de)) (q (w 0x3dc18882950e06 0x23243918aaf0cbe 0x8e405b8695010e 0x492085c0070006) (w 0x42c396813902ce 0x17fc0738311052a 0x21c07b86d70e06 0x1c00180b70d2a))) (q (q (w 0x1c6c188803c81cf 0x1d0400a872d00ee 0x39c242823d0aa2 0x3dc46480870e46) (w 0x17fc38186950dae 0xe00380b70006 0x37200ac2c30a21 0x38c390403d8702)) (q (w 0x2dc34940778e32 0xfdc34740e78006 0xaf421380bc8217 0x23da05ec4c5077e) (w 0x46e25f83ad125a 0xaf208ec0ad039d 0x49625388c51512 0x28aa09cc23f088d)))) (q (q (q (w 0xe94251416383be 0x58c24c4193884e 0xf6a073c0e7016e 0x9433c419d8602) (w 0x19741e2890f12de 0x132c4f983c9097e 0x11453681c8804b 0x2d42aa809f030e)) (q (w 0x17f4043823902ae 0x11600180070dfe 0x157c42a88cb0cf1 0x8e40f980450a52) (w 0x145405a42038006 0x15340c2884b0cba 0xc11c8551122e 0x147405a423f810e))) (q (q (w 0x157c39e8529076e 0x59c2db82730aba 0x1b542fe8087008e 0xe0412c40478006) (w 0x80c022863f0a4e 0x1cac11f86ab008e 0x1c640738087004a 0x9611c800300ee)) (q (w 0x11607b84cb0235 0xeb447b809f01e9 0x8fc07b86f5097e 0x9418880450e56) (w 0x8e40018087000e 0x16444ed404781ce 0x154c2ae85b700ef 0x155412485c5030e))))) (q (q (q (q (w 0x1b5437f85fd000e 0xfac28940f58006 0xc4c16484650e86 0x1cf43a283b70fae) (w 0x16dc139855d0aca 0x5bc0b3816b0a8e 0x1cac11f804701ea 0x1b5437f85fd008a)) (q (w 0xc07b8311052a 0x39c04380250472 0x1161448726804b 0x227a023c9610cb9) (w 0x1dc2ae40f58782 0x9242e2801d0aa6 0xd7a00ec0070aaa 0x1da427b843f0832))) (q (q (w 0x245c2a2854d00b6 0x3dc00e8551034e 0x21c05d80b502ae 0x21c02080b4803b) (w 0x1de54582bc8083 0xb5c1ac801b0559 0x48425186f910d6 0xaf432a83990ff2)) (q (w 0x2f426183bf0272 0xf3c0a289cd098e 0x2f626181250436 0x1b8408dc1210f09) (w 0x130c4f980a70cae 0x5ae160871e8273 0x49410d81450272 0x130c0738087017a)))) (q (q (q (w 0x4e60038239004a 0xdbc12c85270081 0x21c15e84270946 0x5be26184bf078a) (w 0x15ec32d811b0605 0x174400852103be 0x2ec1ea809f014a 0x149c2cf81570efa)) (q (w 0x18f41c0879104b2 0x87425f83ad010e 0x4e40b784c3024a 0x29611c80e7004a) (w 0x2940c0812d0a8d 0xf5a052c0e7010e 0x10141c082590b3e 0x29415f82bc8237))) (q (q (w 0xeb41e281390236 0x942618125097e 0x29611c80e7010e 0x964293892d0ef9) (w 0x29438986370702 0x8e4092821d017a 0x130c00380e7010e 0x102432b40a5804a)) (q (w 0x2f626189f3014e 0xafc1d28039104d 0x604119811b81b2 0x6ac133814d025a) (w 0x10fa092c6f30986 0xdbc3c880e100aa 0x8c421686390946 0x1c7c15e8125028a))))))))) (q (q (q (q (q (q (q (q (w 0x21c05a80bb017a 0x15042a684fd1096 0x1bcc15285510a96 0x130c25f83c500ee) (w 0x128a02ac007098e 0x14a03bc399085a 0x130c02a87131532 0x16c0a4801480a7)) (q (w 0x1034096811b02a6 0xe9437d84a30072 0x53411980d90326 0x8f411d81ab04ce) (w 0x17421f4015857e 0x1563c883d505ce 0x7200ac0150ad5 0x176043891d129e))) (q (q (w 0x130c1e280150579 0x55200ac2a5075a 0xe432a812d02f6 0x5433886ef02c6) (w 0x128c206805d123e 0xdbc1c0837d094e 0x1df448e828500aa 0xc7405780531126)) (q (w 0x130c25f83ad010e 0x8f411d8239004a 0x168c3b4884b034e 0x15442a585410a9a) (w 0x5607380a5054a 0x14e02d817b0a31 0xe4029812d02a9 0x99c0a6823301b2)))) (q (q (q (w 0xd6415640398356 0x14e531866905ae 0xefc02980770579 0x2a1400c40538986) (w 0x195c33988d70852 0x103401c805302c6 0x129c2518287054e 0xcd412087cd0592)) (q (w 0x1da42a0836f0036 0x68c445858b1096 0x15142a6854b113a 0xa9411d8551034e) (w 0xccc47b809f01d2 0xc4404380f70522 0x9426184bf075a 0x6607380150472))) (q (q (w 0x190a029ca5901d1 0x249c01185c5123e 0x128c153840d0072 0xcd412087cd094e) (w 0x15042af836f06fa 0x222c535858b0ed2 0x152c3a0889d0346 0x15440d385450a9a)) (q (w 0x14c0b182a50476 0xa44008801911f2 0xeb400a83330622 0x21c01284c3097e) (w 0xc7405780e701ee 0x23f439140118472 0x5600880070e36 0x6639683f10e51))))) (q (q (q (q (w 0x964f980a707c9 0x1ab433d8181122d 0x7201cc21d0462 0x1574293827302ce) (w 0x4436b87030bfe 0x874320401d800e 0xdbc1c086ad094e 0x7439e82590aa2)) (q (w 0x21c00a80250e5a 0xc39780b70d2a 0x5600880070e36 0x7202ac08101b9) (w 0x19041c0805d84b2 0x28ec34a80870072 0x1bd4008872f09a6 0x1de0038003002a))) (q (q (w 0x1dc254836f00b9 0xc39784d31476 0x2dc34a8087002a 0x23aa02ec011000e) (w 0x44397805d093e 0x17600380150006 0x50c021812d0cf5 0x9642a888410d5a)) (q (w 0x1a54043801d0e7a 0x1cbc2698a3b00ba 0xc00a86f50022 0x1e5440b4015800e) (w 0xe9448c401d845e 0xc397822f0952 0x1de0d3889c80bb 0xdbc34a86ad010e)))) (q (q (q (w 0x1294251822f043a 0x1c008805c814b 0x17140ad827280bb 0x96444e855d034e) (w 0xa5401c84a906de 0x17434a85ad010e 0x17fc05284d31476 0xc008872f0e06)) (q (w 0x541888333000e 0x1764f9865e8073 0x1d042af8007122a 0x1c00886ad0aa2) (w 0x21dc10e82310cf6 0xc397801d0d2a 0x7600880070c82 0x1462052c25b0239))) (q (q (w 0x68c02d818505b6 0x8ec0d389171126 0x21c14a80a50d5a 0x28ec47586950b5a) (w 0xe400e849f09a6 0x1cbc3818239015e 0x5418883330006 0x7600880070c82)) (q (w 0x19ec0ef81210cbd 0x210404f80fb0392 0x69c2a783710d5a 0x96444e85890a4e) (w 0xdbc05b869514f6 0x4439782390946 0x1c00a83110006 0x9ca01cc01d0102)))))) (q (q (q (q (q (w 0xebc2a785390112 0x16242ae859f034e 0x96444e8117052a 0x1a542d68a7b0f22) (w 0x4436b87030bfe 0x541888333000e 0xdc2044c3810102 0x223c2af809f0a52)) (q (w 0x23ac116867b10aa 0x1bd42698a3b0112 0xc008872f0472 0x152044c01d000e) (w 0x69c29c86ad018e 0xdbc53d889d0b12 0xc3978239094e 0x7404080150622))) (q (q (w 0x1c05b86950112 0x243c02e40558022 0x1cbc356821b0cf6 0x1a5404080890006) (w 0x1c008801d016e 0x81c04240a580aa 0x1c8c39682db0dd2 0x69c1198a6b0852)) (q (w 0x1a5402a80a503e6 0x99c0448039016e 0x1c00180110e5e 0xe00e80d9002a) (w 0x1952008c7650929 0x1f844364015902a 0x1841218073074e 0x98a00ac003002a)))) (q (q (q (w 0x1e432a8717040e 0x1d7c1f0401d8486 0xe60c0841f04d6 0x195c4fc80558e3e) (w 0x12143b0801d12ea 0xc00a8215054a 0x760eb8a0a802b 0x1b943928a8d01a5)) (q (w 0x34a03cc33303ae 0xe433a8669142a 0x8ac19981d700f2 0x7426687bd06b2) (w 0x5600a88eb0006 0x7400a805512e9 0x85415284850ec2 0x1e0a00ac00311d6))) (q (q (w 0x90c31c837f073a 0x79c0018637159e 0x18ba01cc9f90c7a 0x11bc0f3820701a6) (w 0x97407f40558c76 0xdfc3b08485054a 0xe419980550c72 0x5431189f90c7a)) (q (w 0x271200ac1ab0006 0xe624285bf084a 0x1d5202ac2150775 0xe43394079899a) (w 0xa94242899f0ec2 0xe603c800300aa 0x13343de8359027d 0xd9403040558072))))) (q (q (q (q (w 0x1f843d38073083e 0x12142ae8185054a 0xdfc3b0826d0c7a 0xe402a8639003a) (w 0x560d58003002a 0x27e43958a3d0089 0x540eb80af0cba 0xe45058aa88073)) (q (w 0x9b200ac01503ae 0xfec34140398006 0x156322868f1122 0x27cc14e88b100d5) (w 0xfec327406b899a 0x22cc0e740798dee 0xa94042c25d097e 0x15742c5873d0aa2))) (q (q (w 0x1ac18880390ab6 0x13344f9805501ee 0x2d400f892680ab 0x7e0bb8183010e) (w 0x1a4423582071561 0x1d1442c40898d1e 0x38c52c81ce814b 0x1cf42a882a504ba)) (q (w 0x22405780390aba 0x2aaa02ac01500aa 0xeb425f84cb082e 0x168c12e849d0566) (w 0x15742b182a50eba 0xdfc3b0826d090a 0xc18e80af0d1a 0x29e39e89608113)))) (q (q (q (w 0x1514152858b0109 0xc444b0812907da 0x1004370834f0e26 0x195c239808701ee) (w 0x22426588c913e6 0x29e053855c810b 0x2ac23389b50201 0x1d143ae88410fae)) (q (w 0x2aac01c855d0e7a 0x1b3c37985f7010a 0x15404488c9010e 0x15600a831d015e) (w 0x27c40081df008d 0xa9439e85290efa 0x9b44e1855d0abe 0x5402a8693010e))) (q (q (w 0x130c3aa40158006 0x27cc24c4047802a 0x54261804700ab 0xc4e182a4802b) (w 0x157c2948040808f 0xc00a804704da 0x106075826c802b 0x1572042c297055d)) (q (w 0xe3413680410556 0x282413280ac8083 0x2b612180af0f16 0x2de14584b710d9) (w 0x81c437868b0dbe 0x2b4266800303be 0x19544dc8716817b 0x5414f88b10dbe))))))) (q (q (q (q (q (q (w 0x31c1ac8a0e818f 0x288a035c06b017a 0xb6c32240bd8102 0x21940528526818f) (w 0x6d4052c081018e 0x27cc4488053054a 0x2b42668015015e 0x1a42063c06b0666)) (q (w 0x1442073c2db0216 0x15b4051818702f2 0x157c246837104d2 0x15343a087771096) (w 0x69c1bc838b0a8a 0x1a0c55a80770aa2 0x1b142f686d90dca 0x81c02982a501ce))) (q (q (w 0x540408003015e 0x1ac1888333015a 0x1ae0638a93018e 0x9b2056c21704d9) (w 0x1a0a063cac30e8e 0x232404440e78f06 0x27cc2e58aac8113 0x254405a40e98996)) (q (w 0x204001878b013e 0x2dc37040eb802a 0x1ac00181df13ee 0x2a740538268816f) (w 0xc34680b70cae 0x3a403580150102 0x39c34840a781d6 0x15742b182590b46)))) (q (q (q (w 0xe04040800304da 0xe44518562816f 0x2dc1a783810102 0x5407480eb014e) (w 0x2f42c1801e8073 0x29e1b78076803f 0x10a402984a3054a 0x9643a540b78996)) (q (w 0x2dc390838d003e 0x195c18889850ce6 0x1b3c379868d0e26 0x27cc00a80810006) (w 0x1ac01c801d0996 0x294341401f815e 0x14c18882a500ee 0x132c4f980810df2))) (q (q (w 0xe400e80150702 0x22b446240a5815e 0x116c16a830d1202 0x5ec33084290946) (w 0x23ec13440b782e6 0x19143498311016e 0x132c4f980030d16 0xe400e8089002a)) (q (w 0x10fa00ec0a500d6 0x195427e81770192 0x1dc2a883110a9a 0x2ec02d8053054a) (w 0x149c134803706e2 0x9643c8855d0b1a 0xc1c0801d01ee 0x132c4f980150102))))) (q (q (q (q (w 0x7600f80af0072 0x1c6439080c70d25 0xfe4322401f8006 0x7c0b1868f0d22) (w 0xe400180810082 0x54035801d01d6 0x2bc01c8053008e 0x14412f8738802b)) (q (w 0x27cc44883e4803b 0x7e00a800709ba 0x204356800f037d 0x1f8434a848500e6) (w 0x1cbc2ae88c90ec2 0x4d40ef85bd04da 0x7c39184490006 0x269a007c007002a))) (q (q (w 0x157c3748529004e 0xc0eb826d13ee 0x9201bc007002a 0x1a54464872f09a6) (w 0x1c8c007865f006e 0x960038015003e 0x1904356821500c1 0x1f8447a848500e6)) (q (w 0x1cbc2ae87610e8a 0xc3aa84d304da 0x1c6c188801f0e46 0x1ab201bc015000e) (w 0x10a407d84a3014e 0x2614397867b09a6 0xdc34a80871192 0x9432f871b0622)))) (q (q (q (w 0xc00f8723001e 0x1c00c8015000e 0x13142914003802a 0x560b484be801f) (w 0x1c7a00cc12f09d5 0x7e177870d13aa 0x13aa012c4cd13a9 0xde2b781b300ea)) (q (w 0xe0c1b984650902 0x1e9c1cb85b70e7a 0x119408c40398aba 0x6042ae83970e7a) (w 0xda020c42510aa 0x125424e84650706 0x11e2418037882a 0x1d740d98083006d))) (q (q (w 0x157423284830e7a 0x107c0c08855072e 0x153c4a58980806f 0x17440bf81750aca) (w 0x14e2428495072e 0x2e41ec82a90051 0x162c27f85a30676 0xa62e385d10b9e)) (q (w 0x140401480470929 0x249c34d84e3076a 0x3dc0d9808300ea 0x15cc52885548053) (w 0x17442c5856504da 0x119423384950b8e 0x118c528404781ee 0x9b424a85730aaa)))))) (q (q (q (q (q (w 0x1d042c5855f0b9a 0x5d402380290a8a 0x9ca014c0f702fe 0xc0a014c0290072) (w 0xc1a140398552 0xa2023c1df1416 0x1c5c36986fb00a6 0x7a014c72b0bf6)) (q (w 0x943ee80030ab2 0x7e02381df1416 0x14e0ef8811008d 0xa60ef8a050051) (w 0x44401480410089 0x1f74255801f00a6 0x7e02381df1416 0x282c212841b0e55))) (q (q (w 0x194a00fc1df003e 0x2772014c003012a 0x1060018653099a 0x116265818d1559) (w 0x10432b80370cb6 0x192c2f180290c8a 0x7c329865d0c9e 0x25f42ae401f8006)) (q (w 0x8e412e826d054a 0x190c0a7866e8053 0x7e00f80af0006 0x194c020c18d144d) (w 0xc00f84c302c6 0x1f8c3b58766803f 0x14e0018164808f 0x1c34030c3870525)))) (q (q (q (w 0x1c3c02984cb0f7e 0xc31a866f0956 0xc3298163003e 0x77c01481c680d7) (w 0x1ed40ef80408053 0xe44499407780d6 0x29620b89c68113 0x1ac02080770589)) (q (w 0x1eac0ef84b88083 0x77c057806b0082 0x1de416859e80d7 0x197432b80610cb5) (w 0x132c03586230c86 0x7c02084c3099a 0x1cec02d888a803f 0x8f411d81a7122e))) (q (q (w 0xd8c04182f08083 0x1f8c24a840700da 0x1d740fd81fd0ece 0x156c2ae80fd0e7a) (w 0x16e0d3848504da 0x1d041c183730229 0x1863b38047122e 0x12543e18317048d)) (q (w 0x1d9c48b87410b9a 0x57a035c48501ee 0x13bc3a18531001a 0x1ae11e806a80db) (w 0x29e24284f90ecd 0x17442b2854f0501 0x36c1c7803a816f 0x138c078850701ba))))) (q (q (q (q (w 0x61c0d480090aaa 0x6e40d980b102f2 0x153c27f853904e6 0xea004c07f0aca) (w 0x155407880db000a 0x45205dc179030e 0x245c3a0838f06f6 0x31e3b3823d008e)) (q (w 0x3260bc81870aa9 0x159400488bf04e5 0x1b2004c07f018e 0x157429a882d071e) (w 0x28c0648273151e 0x1b603f80c70142 0x3402b80f10d35 0x14e40dc87cf0b6a))) (q (q (w 0x360b3807f0a9e 0xa202bc0cd04e5 0xa64fc870d082e 0x14d43ae855f00ad) (w 0x27c05a85270a52 0x15e11c823d111e 0xa600180290d11 0x2860ef8a410549)) (q (w 0x28402d823d00c1 0x1c2402984cb0e1a 0x1b2c2f986eb1422 0x14e00186530052) (w 0x18602d806b0081 0x97440082190ef1 0x1c2c1f986dc80d7 0x194c0ef870914a6)))) (q (q (q (w 0xe1c17d40a18006 0x1ac04f8635016a 0x28403082a51002 0xa40ef80530e0e) (w 0x1bac00f814d015e 0x1c3c32986cb0be6 0x1e4c02d40298006 0x77c36585f30dd6)) (q (w 0x10c15280030ca6 0x7c3d686890c6a 0x1eb43448a210006 0x2bc387802900e6) (w 0xe1c3c140298006 0x77c25c87b480a7 0xa405781df0f56 0x9b44c3804080d7))) (q (q (w 0x157c2e6894f1296 0xdcc00989370b46 0x15142a687410706 0x245c3b380471116) (w 0x4e24281a701ee 0x1742020c4cb08e5 0x2b424e87a7001a 0x10c311807f070e)) (q (w 0xbcc32280410afe 0x7c1a580e30cae 0x178c325864f0052 0x3612e806b0cba) (w 0x262b2800904d9 0x9cc03680bb0161 0x212c27e855f04da 0x15d42a687410a1a)))))))) (q (q (q (q (q (w 0x275c232838f0366 0x174429688d3093a 0x10c311807f0012 0x1914022865b0afe) (w 0x7cc006865505e6 0xa400f814d0956 0x19742f1864b0c9e 0x1dbc4b1400980d6)) (q (w 0x270432b83ad0026 0x1ef414f8645041a 0x7c0a684cb0b96 0xd2c00482a5090a) (w 0x36035865d0052 0x3640eb845f10cd 0x9cc2e284328027 0x4c32287670106))) (q (q (w 0x153c2f1864b0c9e 0x14b42e885651296 0x23bc322406d890a 0x9cc11d818701be) (w 0x252c036862304da 0x14b42e885650a9e 0x5341a5800d0cb6 0x192c3278029003e)) (q (w 0x2415284850bc6 0x1462006c06b0cba 0x15c3c180b900fa 0x17c447873b013e) (w 0x9cc1ed82390476 0x159427f85a304da 0x258c2e885cf076a 0x188c32b83871132)))) (q (q (q (w 0x5340eb8013004a 0x192c3278029003e 0x2415284850bc6 0x1ac00686550cba) (w 0x196c05b852c8027 0x178c325864f008a 0x16c11d823d090a 0x178c32580610106)) (q (w 0x191400f814d0c9e 0x2415286550026 0x34014806b0cba 0x36a006c1630013) (w 0x159c0fb8519000a 0x1621a83ad0816 0x128c533839f1265 0x129a009c4c30852))) (q (q (w 0xa62618a8b0112 0xc329834b1005 0xcc2022c00d0012 0x130c3d48353012e) (w 0x12fa02bc029045a 0x123420789cd000a 0x9b44a587af0472 0x168c2af8375070a)) (q (w 0x1d040bc818709fa 0x6cc48b888b0a9a 0x11432a80570cae 0x1914152807f034e) (w 0x196c014822d0436 0x178c3d486230026 0x34329864f0c96 0x2bc00f80090986))))) (q (q (q (q (w 0x62432440058006 0x19943f286968013 0xeac35c400d8d82 0xd42e785a30f1a) (w 0x16c4518838712da 0x4e07b86c30892 0x19fa014c4151355 0x12c201ac06f01ee)) (q (w 0x11612281fb02da 0x8c06780711129 0x14fc0a584f703fe 0x13bc15b85750a62) (w 0x69c02283cd06e6 0x2722011c0f708fe 0xc310404586ae 0xa6a02bc0070e22))) (q (q (w 0x1af41f884c907ea 0x69c08c405b8956 0x1d143ae883880bf 0xd04130834480c3) (w 0x149c04087eb0d72 0x2f42cf8775075a 0x1ae040838d00c2 0x2cc19c841f0071)) (q (w 0xef400080710076 0x14cc2bc859501a2 0x12042ba856d0a1a 0x164163845d08c6) (w 0x19424e849701e6 0xf4070898912da 0x16242c285390b9a 0x167c1ed877500d6)))) (q (w 0x1abc030858d0a4e 0x61c680810d66 0x18aa01cc41f0939 0x12141c38697148a) (w 0x1aea01dc495093a 0x20dc01d86c313c2 0xf60f487368077 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58033051464416525168123929),(1,5704785945),(2,140192094945305),(3,1040449),(4,12886278208),(5,69826907906113),(6,14020660508690956517440),(7,1148557009375166637),(8,563017030878896190),(9,5213208214523301214816865377230877),(10,1153061705091350683),(11,19948973304261589440970756),(12,14647012061240331747334),(14,9445881516147971702928),(15,1148512467341869081),(16,1261048031395127301),(17,1287466631842494455120437987962273579023426070267823254424809807970310),(18,140202833780920),(20,980563363679120078405179555885),(22,65289410679056260041703569),(25,8892344063958369763480),(26,9371954901326180327488),(27,20771479586608467262989130801130708998),(28,1711436585461579821),(29,114855037228349729647984704),(30,15100977305),(31,8117409660680814141588),(32,17114734808),(33,12550774941),(34,1148557007496085657),(35,563000534916046868),(37,1720513604644421711),(40,11678236816),(41,12987070839973862776861),(42,17181343796),(43,139652205051969),(45,140204712656960),(46,140754535039016),(47,169328750534701),(48,1878069770264944660),(49,864783491727269925),(50,208915598630997),(51,12618036868861838139465),(52,1085478023464296601),(55,1144037463540572278),(59,1589839394112970772),(60,11274936393),(66,77380587462715047916650632),(74,14295670941),(82,563012082338439197),(83,563012079788138516),(84,122060220711065),(85,1711436585461522509),(94,12544348967910376710169),(95,6789194545579070529687),(96,123156577443936),(101,386576056485764176822923853649611845582852),(105,55617265955109011611885641),(106,963884682957062280),(107,119859385426076),(113,140202833797310),(122,140202833797270),(123,974901),(124,17181704288),(126,3383611),(130,1261042532360593416),(131,95668317429913),(132,9445602263833815392413),(134,106114550341785),(135,123708011561121),(140,169328347856941),(143,13423345728),(145,563012082002829360),(147,1393962651480534391648239238504754077455556614),(149,119997251088368065889640454),(152,101716905590808),(153,139101711376537),(160,15101239489),(168,963840147433627727),(172,1062955627482316973),(174,16106963017),(176,8523358232),(180,14966554779),(181,16107962464),(196,12885426217),(198,17181614281),(199,132503030833310),(205,16174817464),(206,1585329197751697425),(207,9445602263284059545757),(208,797230050293841964),(214,14295572505),(215,2176954514019643981832),(226,16107765872),(229,1153060609002528941),(230,104465953972377),(232,12953551029),(234,1139532212229275676),(242,117110136447129),(276,139101174309021),(288,12618536781615085559887),(294,106115691405456),(295,132506251477064),(297,12953575568),(300,1878051627853062164),(303,140200551866512),(304,1777863),(312,131954818023527),(316,16980353181),(326,16980123829),(335,1638599),(336,1753287),(338,1523770),(344,972895181484925064),(348,4237311749177297954312641969703057930632445958),(349,1144037465084567752),(350,1786060),(352,15033311328),(361,13490389145),(364,141295700672576),(369,14362779800),(370,12080521268),(375,141304357847136),(378,4169401060404647960624),(380,101716167393304),(387,14362779673),(389,140202229637301),(394,139103321792665),(396,9371954912322101698613),(397,1135008271435792470),(401,117110539198621),(404,13423149169),(406,1482773),(414,16107601972),(415,140751918145689),(435,9335016377732713349272),(436,121510733250747),(438,99517413531805),(458,169328347611155),(468,1135030266232471708),(475,169330495365139),(477,17114300603),(495,37783433354947741056475161),(497,16107503656),(500,116559507759188),(528,69826572361793),(540,12148088895),(542,14430150837),(554,15237839337042702377063),(555,37783433377468488107073609),(560,140199075192976),(564,1715938536156971058),(565,98967321714740),(574,140750978744473),(579,117110136447128),(580,14832803997),(583,1144033615250096281),(601,15033761888),(602,38388006895661207014055961),(628,14955539120820718521864715124718321670),(632,14610172612439680614406),(637,292183169190877664491053121606),(639,3547417),(660,3449113),(662,208915598884977),(663,986392784616775837),(668,3547421),(675,292763116058738708),(676,17114341560),(679,3547445),(680,1387155418434150425),(682,311984466277949301900057903110),(690,3547457),(691,1585329197751713865),(692,20771337609745775615846075549136060422),(695,14610298737421724516418),(706,3449173),(707,187475122028636),(709,3383639),(716,17114292378),(721,3514721),(722,102815948415129),(725,3383655),(728,141294761148480),(732,36876037919385275385397268),(733,141304223498304),(734,16980517048),(777,16980123817),(793,15385147560757058314260),(849,119997251088368065554096134),(852,123708548587689),(868,990873288727773268),(886,140203907547320),(888,1153060607123480733),(890,141295700901984),(894,17047289982),(896,140751918407864),(898,105561640067136),(921,14429790361),(922,1531274456545771593),(925,2271823009066154195719340926566406),(926,3416373),(927,208915598770235),(928,3449141),(929,262470492037476332790507159556),(930,3416405),(932,169328750534692),(935,2629913),(936,17181352105),(937,828759099802067089),(938,2097333),(940,140751784050841),(941,17181614233),(942,3416445),(947,169328750534676),(948,3514709),(950,977391080570536008),(952,169328750534697),(953,1387137825644060713),(959,4612235522459287830578),(960,140754602934465),(961,1585329197751697481),(966,1585336894333091927),(967,12752191511),(971,3383679),(973,1535774205734699033),(974,13490364569),(975,572025878663061589),(976,14295695513),(977,14295670937),(980,1153060607123366045),(981,14362804376),(982,1482900),(984,119311307309208),(986,140751918506168),(989,314473646569911886701293961296),(990,17181638837),(996,106115221594285),(997,176475576115236),(1000,110513066680473),(1002,106114617516182),(1003,1387155418031472665),(1005,14295572633),(1006,14295834808),(1009,208915598639163),(1011,208915733127213),(1012,11342651528),(1015,1769641),(1017,14496997545),(1018,139102650966209),(1020,140754468577477),(1022,9445872508950126370985),(1025,17114833112),(1026,3136315827835799674900),(1027,16980123832),(1028,1585335794821406800),(1030,1153060607593291933),(1031,1153060607123529885),(1034,12617949353),(1036,140750978621593),(1037,1153060607593242781),(1040,140204712886460),(1042,13422698598),(1045,102815948316816),(1046,1878069770264682516),(1054,110512731136153),(1056,1387155418031357977),(1057,14429913241),(1058,1387141124380270633),(1062,140752589332633),(1063,17181712537),(1064,1261048030589820948),(1065,140751918268569),(1067,1531274456545697812),(1068,1531271707766628372),(1069,12544222866020493402132),(1071,1531289300422533193),(1076,140751783927961),(1079,140752589611192),(1080,869295889998151766),(1081,4612235508165166907412),(1082,37783433354950489835978772),(1084,309521886043776930732528926745),(1087,2072769),(1090,4612235510914080219156),(1101,238710573406298120),(1102,3394583760614417907732),(1106,140754602934459),(1107,140200685936793),(1109,1878069770264944708),(1110,17114325136),(1111,106114751733918),(1114,905319193217540233),(1120,12752068761),(1121,209460522156052),(1122,1153061707172241598),(1124,563003285439946777),(1126,12550865071),(1129,208915598811243),(1141,1540277),(1143,1769653),(1154,2097345),(1159,292763115857453076),(1162,175926222889001),(1163,292766414929264660),(1168,123158724870185),(1169,119860459208768),(1170,102766959772414902783942681),(1172,4169256927073287872532),(1173,140749031604268),(1176,12953493677),(1178,1974465),(1179,1860053724232704050),(1185,1387141124380237844),(1186,3568225410830828503389053222119651370225238022),(1189,175926223003679),(1191,23623114831),(1194,18790686727),(1195,17114833049),(1197,1585329197751640141),(1201,563017030140936284),(1206,1711437685778554909),(1209,193520556802127),(1211,175926222856209),(1215,25502392427),(1226,16980312257),(1227,5152177735525100379534804260659225),(1228,37783101264013718066782237),(1230,175929444278313),(1231,12148121757),(1234,4612122914324446879769),(1236,4612235519707891253289),(1237,980563363679120083354257047618),(1241,17181638849),(1243,17047027838),(1245,102816686710957),(1251,4612194984565418827805),(1252,140204712853688),(1253,132506252411064),(1255,140751985451161),(1256,117659892261016),(1258,140752589594808),(1262,17181712597),(1263,16980353237),(1267,35666780080896418228256788),(1269,17181515929),(1273,2097321),(1275,14430052536),(1282,14430150840),(1283,102763306790158905553362969),(1285,17114734776),(1294,1387137825039917075),(1296,954846687443263509),(1298,37782326446701833007431700),(1300,141300197212272),(1301,17114833080),(1302,1157548257858814016),(1304,141302344581184),(1305,141295700803648),(1306,141295566585920),(1309,1157557054086283376),(1312,17114292408),(1315,954862637341638700),(1316,16174817449),(1319,1581243),(1326,119697676230361337695944770),(1330,12953542825),(1332,132506252026009),(1333,3579060210200035606557),(1335,131954818514988),(1339,208915598680141),(1341,12544200348022960726041),(1342,1008923972261961824),(1345,21476343873),(1351,2398315446753187569689),(1352,1966121),(1353,1966248),(1355,98962891939877),(1361,14496899225),(1362,123158724927584),(1369,139651399532585),(1373,117660630048832),(1376,16107044905),(1382,140751985352857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1857798 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1af455d80d30d71 0x105c5198acd06a2 0xee0f4803b12da 0x1ba02cca2b0d85) (w 0x1b0402c84ab0e0a 0x216c2c285cd0076 0x23c315803d0d76 0x1ac43d681e900e6)) (q (w 0xec3e880088077 0xec3d186b68077 0x16c43cf8a328077 0x1afc269800c807b) (w 0x1ac4196885680b3 0x1ae42e689f70b0a 0x16c41bf803d00b2 0x134c11a81d7146a))) (q (q (w 0x25435b403d8d7e 0x134c11b8235007a 0x23ac33f403d8d7e 0x132c0d680598632) (w 0x132c518805880d7 0x3202cca330d7e 0x19fc42287410b9a 0x28c4035864911d6)) (q (w 0x134c34b86651466 0xd2006c03d0d7e 0x1fbc00440358076 0xc64004c11f06aa) (w 0x28c435f84cb1466 0x854315403d8cfe 0x28d435b80590002 0xd4305800d0b62)))) (q (q (q (w 0xf451886bf0996 0x1ae15d86b880b3 0x1f9c2e785a30f1a 0xc8c3ee862b070e) (w 0x16c451a81d700b2 0x182c00686651466 0x28c435f84cb006a 0xe84491400d807a)) (q (w 0x192201ec32b0726 0x17344bf80230fde 0x15143a080fd0f2e 0x1cc02381b30706) (w 0x17ac35986af007a 0x1a5c0d380d9029a 0x1ec2011c99f0cfe 0x28d4305802308e2))) (q (q (w 0xc6402180350b62 0x1afc51884cb1466 0x36006899f0cfe 0x1f744b183b300d5) (w 0x1adc1c3847f03ae 0x28cc006862b0002 0xd43058a350b62 0x8e51886bf0996)) (q (w 0x19fc00980630969 0x28d4006862b0046 0xd43058a330b62 0x3651886bf0996) (w 0x1b0a009c1e110a5 0x30c40140238632 0x1e3201ac06f1456 0x1d5433f403d8b42))))) (q (q (q (q (w 0x18e006847280b3 0x1da4503805b0d81 0x1aec01188410a9a 0xd3c35b860b0d72) (w 0x18c1aa835d06b2 0x16c20086b080b7 0x192400680590252 0x130c011405993e6)) (q (w 0x3402c405b89aa 0x16626a89dc801b 0x9f2031cac10cb5 0xe1c01c406b84a6) (w 0x1b603a83948073 0x1a9a00cc0190d45 0xeec39440718086 0x20e002861a80fb))) (q (q (w 0x2a8a044c19708c1 0x1ca432c808306ba 0x2861ae8040813f 0x1439440a38e52) (w 0x208403740ad800e 0x1962058c4d709aa 0x133c25f40b38b4a 0x6143998658816f)) (q (w 0x7743a984608173 0x30e45681c68177 0x1f44505815d0dc5 0x31c1ff8658818f) (w 0x1c39480030c36 0x100437140c783ae 0x31c50587248193 0x1af4003872903ae)))) (q (q (q (w 0x3363ee80c8818f 0x332067c7dd0dc5 0x1af2066c65903ae 0x1af2068c729000e) (w 0x294392819b015a 0x1f7437181e50c36 0x75c39380cd026a 0xb8a04ac0950c76)) (q (w 0x1ca426180450f6a 0x25411186bd000e 0x249430d404583ae 0x1c5204ac35d069e) (w 0x266437140cd88ae 0x17342c288ef012a 0x19d40cd87250072 0x87c353863b0e4e))) (q (q (w 0x31c10582210446 0x75c1e780450e16 0x21d420f8724808b 0x19d4242838d126a) (w 0x88c10f86a70e4e 0x20418886bd0416 0xd3430d87150006 0x256022871d06b6)) (q (w 0x1ca435e84210e49 0x31e26684e109ba 0xc31d82210d79 0x213423b861b012a) (w 0x11438e81d7018e 0x50401280d0812b 0x11438e80950e16 0x1160eb81bd03ae)))))) (q (q (q (q (q (w 0xf204ac2210379 0x1c7449283810b0a 0x954457403d8e2a 0x1c52063c27f04f6) (w 0x131425140d990a6 0x37e0f4875881b7 0x38639d812b09e1 0x1ca203ec00700f9)) (q (w 0x1f407280070b32 0xf4c455859e80fb 0xeb445240e586fe 0x1f440d872701ca) (w 0x1c2c00387290996 0x396385828b05ee 0x132c07289eb0dc5 0xc30d80070e52))) (q (q (w 0x28c06440e58e16 0x1c38580030c36 0x116c0cc867481cf 0x173424e840d084a) (w 0xa2c188831f0b0a 0x39c32c833f0e2a 0xdfc07280a30dc6 0x186c03e881b0e4e)) (q (w 0x1ca4265870b0006 0x21a4041407d800e 0x119401440a3826a 0x1cf43ae87730256) (w 0x10c33a89150aba 0x1bdc36885f90c36 0x11434786f10e4e 0x132c03e80a30cb2)))) (q (q (q (w 0x1f43ad80070e52 0xa600387290996 0x28c32c818d0191 0x1f600387290996) (w 0x186c00389570e51 0x32603e870b0006 0x1cd2072c9771289 0xcfc37187150622)) (q (w 0x6c40728659013e 0x1b442fc894b076e 0x1c39484cb0dee 0x1594001861b034e) (w 0x17342c285d10a9e 0x1f4385837f0fc6 0xa435380c90e4e 0x1b8a014c0450d1e))) (q (q (w 0x11f432c8311100a 0x4c0f089f30e2a 0x1a3c04580030c36 0x1c39484cb008a) (w 0x226a009c0290c76 0x1d6c30d407d804e 0x114347812900fa 0x63437180290c76)) (q (w 0x4c38580a30cb2 0x4e00387290996 0x4e00989350d79 0x1962014c5490e51) (w 0x15744ce407d8802 0x1a3c35e80ad105a 0x76c3c740c9808a 0x149c05ac0b50496))))) (q (q (q (q (w 0x39e022868f105a 0x2c610d80b1094d 0x153c0dc8a970165 0x1a3c20b849d0ba2) (w 0x1cc0098725008a 0x25c0588727070e 0x18ec022868f01ee 0x293c03740978086)) (q (w 0x1af2058c0f71482 0x9cc35e40b3949e 0xe4393875b09ae 0x6e43a0855f0b9a) (w 0x4c392817d0242 0x2c2074c0450d1e 0x1a3c074865903ba 0x18ec03983cf008a))) (q (q (w 0x135c25340b18122 0x2c433a40e98422 0x243c05640b1812e 0x11434780e90d7a) (w 0x19d4058861b00e6 0xdc05940eb812e 0x186c37b86d10bf2 0x1c9c00987250162)) (q (w 0x1a3c04b867501d6 0x1d3c4284097808a 0x1c9435e80ad133a 0x267405640b18026) (w 0x159a059c0130e4a 0x1e0439440eb8766 0x168c2b383ad0766 0x11434781b30a9a)))) (q (q (q (w 0x3c626b80130e4a 0x3c405880350c35 0x69c03983cf01ee 0x11434780970d4e) (w 0x29e053872681e7 0x1c94022868f01e6 0x25c35380730026 0x29c1aa899481e7)) (q (w 0x4c39280450d1e 0x1b8c04b86a700e6 0x24a404140a781e6 0x4c39280450d1e) (w 0x18ec1c380468107 0x11434780830122 0x24a432c409180e6 0x24439384c30146))) (q (q (w 0x29c35e80070e52 0x4c39280450d1e 0x24604b86a700e6 0x11434780b9122d) (w 0x1ca404180130e4a 0x20e38a8073000e 0x2812051c0131521 0x1c54051865903da)) (q (w 0x25c35380830d7a 0x130c03740838122 0x7b44fb409189ae 0x265c54b87150cb2) (w 0x4c392841710f2 0x1ca423f80030d7a 0x1c9c26780450d1e 0x186c00186bd09ae))))))) (q (q (q (q (q (q (w 0x1c9441280830e16 0x10c31d40978026 0x221405487148147 0x167c1e983ad053e) (w 0x4c39282fd00c2 0x2272030c37f0dc6 0x184053c46508c6 0x244393837f00e6)) (q (w 0x11434780f7079e 0x29e1bf80a680c3 0x119c054ca971449 0x11434780a710e6) (w 0x2a5c0db40a786fe 0x27205cc0450d1e 0x230c24e409d808a 0x10c33a841f0242))) (q (q (w 0x1cc0098725013a 0x244393870b06fe 0x11434780f7079e 0x153c05c409d8cb2) (w 0x1a9c0d387e30ba2 0xdfc0398659013a 0x3dc1e780910e4e 0x27638580450d1e)) (q (w 0xc415881f113ed 0x25c030835d013a 0x572030c0830e16 0x241401a40978026) (w 0x1141e7868f01ee 0x25c371403580c2 0x2e60308819013b 0x2a206cc1e101b1)))) (q (q (q (w 0xdfc06c888508ca 0x2e432c80350e4e 0x20c38580730d1e 0x42201ac061008a) (w 0x11404d406183b6 0x30a01ac083006a 0x1f8a041c1dd0056 0x26e11e823b0ad2)) (q (w 0x27e0228a97013d 0x1ba054c1e11391 0x2e607b88030266 0x1f8a061c0350655) (w 0xfc33a40d986fe 0x4c2018724807f 0x1c940c2812281e7 0x3ee35e837f0026))) (q (q (w 0x1274353841f007d 0x4c392803501b2 0x168c404403f86fe 0x1c9417e803f0b9e) (w 0x1dc029403f8026 0x1c9401f863b0116 0x114347837f0026 0x48c0b9883c807f)) (q (w 0x3ec32c803f0dc6 0x1af4009872506fe 0xfc5158726807f 0x3dc1e7806f03c2) (w 0x1ca201fc0450d1e 0x210c38a879f114e 0x1c92029c03f03de 0x1de02980130652))))) (q (q (q (q (w 0xb60168253038d 0xb431d808b014d 0x14c32c807706ba 0x7bc022868f006a) (w 0x7bc403402d807e 0xb60168727007e 0xb438583570655 0x265435e402d806a)) (q (w 0x186c061870b0006 0x184c35e403f805a 0xd3c371807d0006 0xb430d803f0e2a) (w 0x29ac406863a80a7 0x3a435381a700a6 0x11434780030d7a 0x1b8a029c02d0c36))) (q (q (w 0x14c385835501e6 0x3c43644077807e 0x3a435381a70dc6 0x1af4407863b00fe) (w 0xfc1aa8077015a 0x186c01a80530e16 0xfe022868f005a 0xfc26b84c301a1)) (q (w 0x1a9c03f80a2807f 0x26ac23284850366 0x1cf43ae812b11a6 0xdc05986750aba) (w 0x1b442fc86bd015a 0x1a3c016861b0dee 0x1c9401f8727008a 0x168c07540538026)))) (q (q (q (w 0x125406780778b9e 0x1c2c23f81ed082e 0x4c39288c90d92 0x14c2678729006a) (w 0xb430d80450d1e 0x4c549803f0e4e 0x1c2c01a832e80a7 0x1c9c022868f1192)) (q (w 0x22e016861b007e 0x3b4089824d0401 0xaf201ac035041e 0xd4045852f05ba) (w 0x39a01ac24b041e 0xd431d838700fe 0xfc39380450d1e 0x2b201ac02d0c36))) (q (q (w 0x4c01a86bd1522 0x1f2a01ac02d0c36 0x17e405680b3024e 0x4c39286f70da2) (w 0x114347802d0c36 0x1c9c01a86a7090a 0xae43a4408b807e 0x121439e875d00da)) (q (w 0x4c4d487248147 0x1214022868f034e 0xfc39380350d4e 0x29e1aa847a806b) (w 0x19640f680970dc6 0x1c2c04586bd006a 0xfc39380531192 0x114347802d0c36)))))) (q (q (q (q (q (w 0xd61128060805b 0x107c24e80770051 0xb41b780350cea 0x29c37187b50e2a) (w 0x11434788c90e16 0x1e0a014c0130e4a 0x18ec03f882d0b3e 0x1c9405386e30052)) (q (w 0x1c2c016836f0026 0xa6022868f1192 0x114347807f0191 0xb41b780130e4a) (w 0x61417a86e2806b 0x4c39280ad014e 0x2324385802d06de 0xa435e80450d1e))) (q (q (w 0x1c9c13c802c8053 0x95c05b403f8052 0xeb4380803d0e52 0x167c3c183d70dc6) (w 0xf3c00182590d7a 0xb41b780130e4a 0x18ec022868f00fe 0x277c385403d807e)) (q (w 0xb40148727007a 0x1b8c04f8a8e8053 0x1c05680b1030a 0x1c2c1d1863b00fe) (w 0x11434786bd0006 0xf601680130e4a 0xf601e81db0051 0x19d42ae80a300e1)))) (q (q (q (w 0x1af401b80ad0166 0x1a3c37b86d10bf2 0xde0098725008a 0xdc01fc1ed1525) (w 0xa401e87270026 0x18ec01f8034806f 0x4c01e8727006e 0x135c39340298052)) (q (w 0x1a3c00188c90d7a 0x1a9a01ac029008a 0x20b40238527016a 0x11434784d70e4e) (w 0xde014802d06de 0xdc03f84890c75 0x1c2c01680450d1e 0x120c2b74035806a))) (q (q (w 0x4ac20e8411092e 0x1cf43ae8727093a 0x2cc394855d0986 0x1b442fc8007015a) (w 0x1c94022868f0dee 0xa4016836f0026 0x10ba014c0350d7a 0x1244016801305be)) (q (w 0xd40ca8158806b 0x186c0448146806b 0x186c1e7806f0052 0x11434780f70052) (w 0x20c0374037806a 0xa430d83cf006a 0xd6022868f01ee 0xdc01481dd0c35))))) (q (q (q (q (w 0x1f6c1d44035806a 0x1244014861b079e 0x41c0624037805a 0x4b40dc8073119a) (w 0x27401881f106ba 0x12742e8854f006e 0x1a3c01a8675083e 0xdbc0098725008a)) (q (w 0xd6014861b005a 0x3140c581070751 0x7c4018883d0fb6 0xa430d83cf013a) (w 0x19d402380730922 0x17442a781a70232 0xdbc01a86a70fc6 0xc6022868f005a))) (q (q (w 0xd4438580cd0dc5 0x186c018835706ba 0xd435384850052 0xb41b780130e4a) (w 0x24440c8824805b 0x4c39283cf01ee 0xb439380290c36 0x11d2014c0450d1e)) (q (w 0xa4549402d83c2 0x69c3cd40138026 0x21c1b386a710b2 0x21bc30d80450d1e) (w 0x7b4438871d09aa 0xa6371807d0026 0x135401483591365 0x1c2a014c0130e3a)))) (q (q (q (w 0x4c38e80290282 0xc02c870a8053 0x4c38e80290d7a 0x133406840298c36) (w 0xc6009871d09c2 0xd600981410e39 0x4c38e8401049d 0x21c42b40379522)) (q (w 0x1c9201ec0450d1e 0x1c541fe834d1396 0x15442a6876910b2 0x1b8c022868f010e) (w 0x7b4009871d0d52 0x196430d80ad0d7a 0x2754385403f806e 0xc40cf86a7007e))) (q (q (w 0x1af40f680130e3a 0xdc32c861b015a 0x4b40d0827c80a7 0x92c466810f082e) (w 0x1f5c42084650936 0x16242c2854f0b9a 0xfc1c686a7007a 0x14c31d80350e16)) (q (w 0x1af435481ed0dc6 0xc401b8659015a 0x11434780290e4e 0xa630d80130e3a) (w 0x4c38e8031109d 0x5a410240138052 0x9d40e64029897e 0x10c06b4031915e)))))))) (q (q (q (q (q (q (q (w 0x1c002872c806b 0x7b40f886bf0c3a 0xf65028037826a 0x63201fc3f10025) (w 0x14490872305de 0x10e391875b0c32 0x10a022c9df1041 0xa2021c6bb0582)) (q (w 0x1bc402182510422 0xfd400940298e46 0x241435d801f0087 0x1c8c37a875b0c32) (w 0x1c8c1aa8802803f 0x1b8401381ae80a7 0x1161138044804f 0x11435d80270009))) (q (q (w 0x1ea431c807f00a6 0x186401482a5003e 0x1c8439186f50eb6 0x1c51680f8803f) (w 0xfcc009401f803e 0x1aea014c6e1004f 0x7c45154045920a 0x1861ae80a880a7)) (q (w 0x1c8c30c80530965 0x3dc022800b0006 0x11600f87090e42 0x1142dd800b0de9) (w 0x3dc390801f0e12 0x9dc0e688ae803f 0x2fc3ea404583d6 0x1a32029c1eb021a)))) (q (q (q (w 0x1c6390801f051a 0x1864566835d0051 0x7c34687090006 0x1c435d80070dea) (w 0x1de09a80048053 0x195c3de83551241 0xa406f861900ee 0x1bd4391801f0d1a)) (q (w 0x7e03886bb000e 0xa600380770e45 0x302038c0070e45 0x4c18586bb00ee) (w 0x1c2d887bc80fb 0x4c1f8807d0e46 0x1f41a5830680fb 0x1aec0f1854880fb))) (q (q (w 0x22603e87090006 0x1b840cd83fd0e3d 0x22e38480030d76 0x1aea048c2211029) (w 0x1094339409783a2 0x1c4c04b821f07be 0x18e40f1808b13ee 0x1c2400186bb0122)) (q (w 0x1c8c00f847f00fa 0x4c1fa86570112 0x16c4177807080fb 0x37c069870880e3) (w 0x214c370871314fa 0x18640f4807108fa 0x2a92044c3f900fa 0x195c03e86190fa2))))) (q (q (q (q (w 0x1a3403ec0130112 0x7c296871e8113 0x25e0f88a0a8117 0x234c03280ab0e85) (w 0xc44234808d00f6 0x11e438483510e26 0x1bcc36785f70f42 0x7c07b84850c32)) (q (w 0x7c403e868d034e 0x1c8c04b871f0d4a 0x196014861902c2 0x1d9c3a085cd0115) (w 0x1f434686a5090a 0x5843918097003e 0x290403280290c32 0x99c014861900de))) (q (q (w 0xa430c81dd01ee 0x1c423a401f8112 0x1aec0ec816b0892 0x7e00980c1003e) (w 0x197a004c0090045 0x15c1aa83f50fde 0xfcc37480f700de 0x260098009000e)) (q (w 0x22011c4cb0319 0x5a014c4d70986 0x119c0d883ef026e 0x1bbc0368021066a) (w 0xd541a586110db2 0xba407b847306ae 0x1242f782eb05da 0x16ac2a784ff0d8e)))) (q (q (q (w 0x253c2ce85a70b16 0x5e37f83cf0052 0x1bfc00b8059003d 0x861fd86d8802f) (w 0xc38180a90c21 0xd3c3fa86b30016 0x1842014c0f70042 0x2c001870300c2)) (q (w 0x3a44a1869c8017 0x18440438a7b06de 0xc4400586b30266 0x1d142c9854f0dde) (w 0xbac01482410b1a 0x1b62005c02101ee 0xc5405c402987e6 0x21fc359404986ba))) (q (q (w 0xa402486110006 0x5c375800b0c9e 0x1c359400b8dfe 0x3d40e180e2802f) (w 0xffc37d4025804a 0xa8401080330093 0x1c0c0028077004a 0x1acc00180070dd6)) (q (w 0x1c0a012c9b30c22 0x13342708017802e 0x1d9c0cf82a48067 0xe342a781ed0c62) (w 0x1acc4f385930c9e 0xc043806707f6 0xd6437786eb0db2 0xba407b834d06a6)))))) (q (q (q (q (q (w 0x94019800b05d6 0x1eea012c6110066 0x292437d405988fe 0x164381406187ee) (w 0x1bbc1a7847b099e 0x3dc1bf808713ce 0xbac17682e905ce 0x1643ee86ea80b3)) (q (w 0x7c0f680610db2 0x1960ed87dc80c3 0x19437581db00b1 0x2c3088025003e) (w 0x2c030864f0042 0x1bea010c0250c22 0x11cc265805987f2 0x1bac1fd86d906aa))) (q (q (w 0x1acc0048003000a 0x8630880250042 0x162012c0490142 0x1bc0f7847d09be) (w 0x8407b83cf004a 0x7c019884e804b 0x960148021004a 0x7c1bf831109f5)) (q (w 0xd441ad86eb0dde 0xbac17482e706ae 0x137c23e80288093 0x124376402983e2) (w 0x3dc53480290012 0x9432781f10016 0xfc437d400b8042 0x12423c400b8016)))) (q (q (q (w 0x9600580128043 0x167438187970095 0xdfc3598973099e 0xcc00f84910006) (w 0x1c0c26786b28053 0x1261ac801e8067 0x2626284d90011 0x7a025c4cd003d)) (q (w 0x138400f405986a6 0x1961ad801e80c3 0x2200fc4dd003d 0x764063400989b6) (w 0x1b61ab82e280cf 0xfc37d84d30ea9 0x1be009800b0d0a 0x4c00587550d09))) (q (q (w 0x1c60eb86848017 0x5e030804b002d 0x1a143f980430c9d 0x1c203ec355004a) (w 0x100436c4071804a 0x1fbc327408780fa 0x1a12043c34b010e 0x1a12044c0250f46)) (q (w 0x22403c802513a2 0x1e603e86d9010e 0xd3c00181510065 0x11743ce84790c22) (w 0x9434280790dd6 0x1842019c00b00e2 0x2c01980290f3a 0x1e4375806f0dfe))))) (q (q (q (q (w 0x1842012c0250d0a 0x1bc37f80290042 0x2c03880790dd6 0x25cc2cf874510be) (w 0x1bac005801706fe 0x1b6403786ff00f2 0xc332400b804a 0x23c4cf80178c0a)) (q (w 0x9626b805a8043 0x15ba014c00b0aa9 0x2c52e40338016 0x1be00580e480b7) (w 0x382038c00b0135 0x164239400b8016 0x1f622a801280f3 0x11ea043c19908b5))) (q (q (w 0x1f4437e40898092 0x1c4405e871a8117 0x22c31087dd13ee 0x271c2c286e903a6) (w 0xe601c841f0b9a 0x19ea046ca2913e5 0xe604680391262 0x74c01c82d908e9)) (q (w 0x1b0a01cc6410d86 0xe4397408d851a 0xe63618091011a 0x188400184870e21) (w 0x17201cc0390116 0xe44db405d8086 0x2602e80090d2a 0x1aa02ec1910219)))) (q (q (q (w 0x77409e80530056 0xac12988c080d7 0x1160ee8045027a 0x1aa029c05d00a5) (w 0x14c03381dd0062 0xd743b64031808a 0x14e04187e8808b 0xc435c80070e35)) (q (w 0xac2029c73300a6 0xccc013868306ba 0x1a54230802b00a6 0x2aca015c7db000e) (w 0x199202ec65f0f3a 0x132c26f867b000e 0x1c03b867a80cf 0x1ac309866480d7))) (q (q (w 0x20e02186430c0a 0x4c40c83f30cd1 0x132c1f886768117 0x4c003867b0116) (w 0x22c01886648117 0xb601686048117 0x19dc04583ff0c85 0xb6302802d00ce)) (q (w 0x19ec02c804b08e5 0x199400b80070cde 0x24aa00bc02d015e 0x5e00b806104ce) (w 0x1663de87b500d9 0x1b601680af0105 0x24aa041c4010cd1 0x20a045c02d00d6))))))) (q (q (q (q (q (q (w 0x19bc0458643031a 0x20c001892a8107 0x1f42e34083805a 0x19dc00b837f092e) (w 0x19ec23f81db00ce 0x1b433c8083099e 0x20c0338a6e802f 0x76c00b866f0fba)) (q (w 0x19c1ff8676802f 0xb403586430106 0xca00bc0170cca 0x11e2016c4810906) (w 0x5c425e403383b6 0x11e2033c44508b2 0x1a44235807705f2 0x19fc00386950082))) (q (q (w 0x1c34a40338066 0x1ae26f84cb0cfe 0x4a036c265097d 0x1a0c33f800507f6) (w 0x19fc001868906aa 0x132c23a813103b6 0x152019c33d0066 0x156172869100d6)) (q (w 0x62201dc03b0c15 0xda401a406b9262 0x29400640358426 0x18aa03ec7dd0d62) (w 0x19240f3807d06da 0x1ae49886c100d6 0x121420b84390021 0x1dc0f2861d0c3e)))) (q (q (q (w 0x1ac01a82a50996 0x4426583e28023 0x1f600286028023 0x17442b281d71505) (w 0xffc51d8485092e 0x132c01a82a50022 0x46035800706de 0x1f7403988510dd1)) (q (w 0x174427f81d70f5a 0xe432f8485092e 0xc43d54035800e 0x185c001870680d7) (w 0x20e151804506aa 0x32008c011002d 0x1c32045c72d000e 0x21fc305408d926a))) (q (q (w 0x28ac3104091800e 0x5a048c09103be 0xfd43014097845a 0x2412048c0130122) (w 0xc35f831d004a 0x27dc42d86e4804b 0x18451a80bd0e2e 0x20401b80030d7e)) (q (w 0x17344b640818c3a 0x18451480810b0a 0x18740018a350d7e 0x25601b80948103) (w 0x187204dc07b09d1 0xdc03540318062 0x269401ec08d007a 0x1caa035ca65054a))))) (q (q (q (q (w 0x712046c06b0452 0x23403080898112 0x222046c0370c7a 0xf40578081006e) (w 0x1caa035c06b011a 0x9601e806b004a 0x25431e80810ea1 0xf405780250d22)) (q (w 0xb4c13840258062 0xdc35f80770c3a 0x9600980250116 0x5a018c9bb002d) (w 0x9403140379262 0x18e3e48016807b 0x5a035c21f002d 0x65c00b40818456))) (q (q (w 0x23610980168113 0x5a04ac429002d 0x5340d2409d8856 0x2861188016813f) (w 0x5a051c82b002d 0x63c00b40a78ffa 0x3e00780168153 0x5a055c1cb002d)) (q (w 0x15c35b4017810e 0x18401f808a810f 0x1d5201fc755003e 0x70201fc03f0096) (w 0xb8a025c32b08e2 0x130c008804b0126 0x75c02c843d007e 0x12e04b88ea8023)))) (q (q (q (w 0x17431083870069 0x23404082a50c82 0xe4025872f11d6 0x4601f80070022) (w 0x25c36080a5007d 0x1ac040862b001a 0x11e201ac01111d6 0x1ac41aa88eb0376)) (q (w 0x23ac0358011006a 0x431540118f5a 0x604b80810d82 0x11e201ac00700b9) (w 0xfc44283fd008a 0xa9424287ad00e6 0xf400883e90062 0xdc01d80350996))) (q (q (w 0x7e42dc4045815e 0x7d40658013051e 0x9bc06e895b033a 0x16142b285390b42) (w 0xc6c18883210b12 0xe042fe86d500e6 0xd4265803d030a 0xdc018803b054a)) (q (w 0x114387863f0cba 0x23c0578011007e 0xd401d40318f5a 0x2bc01884d70986) (w 0x118404480ba8063 0xdc01d80070072 0x23aa018c0af0062 0xfc01d86b70002)))))) (q (q (q (q (q (w 0x291c04c40358022 0xf63d680110006 0xf430a80210131 0x1eb400884cf006a) (w 0xdc01d40218062 0xc4008802100ae 0x21c00081bc806b 0x8402b803500c6)) (q (w 0x75c008803f0062 0x9432d40018eaa 0x8626589048023 0x178a012c0490081) (w 0x183a018c5df03e2 0x14013864d03e2 0x282c2248021001a 0x9601280278086))) (q (q (w 0x1f201ac3f500f9 0x13402788b5005e 0x1124010800d07ea 0x161c18f402f8026) (w 0x187c30a837f0622 0x187c001870e806f 0x1dc01a80128077 0xd60108449001a)) (q (w 0xd401b828701a9 0xbc1a78083084a 0x8c020835d0076 0x1124010800d004a) (w 0xa1c0028036806b 0x98420682af07ea 0xd4054801308b6 0x20c02680250996)))) (q (q (q (w 0xbc224800d069e 0x8c020835d0042 0x8c1308084806b 0x132c01a802f0082) (w 0xaf41e3806c805f 0x27a01ac4cb084e 0x8401a845b03be 0x132c03380511456)) (q (w 0x6c0d74035805e 0x7543fc807f055e 0x2444628003057a 0x36c050807d115a) (w 0x3c0538033054a 0xd400080ab012a 0x132c401835d04c2 0xbc2248021001a))) (q (q (w 0x6e03f8632801f 0x18d405187710549 0x9cc2ae873d0036 0x1bc3a440038006) (w 0x174403d85650a9e 0x6e1bf80d9008e 0xa9410480a30029 0x177c30686150036)) (q (w 0xec03e88ad0006 0x5cc0008033001a 0x112401081e101de 0x8c007802f004a) (w 0x132c22d80a9002e 0x26c0fe40039416 0x1401882390c2a 0x1d9c3b884bf1442))))) (q (q (q (q (w 0x24dc2a780ef078e 0x171c2e8805101fa 0x12141b0873f00ce 0x34265803b057a) (w 0x8c07b802f0892 0x3c001809d081a 0x401981a70042 0x282c0f082a51416)) (q (w 0x12fc1e382bc8003 0x274000825f003a 0x601784cb0006 0x7425f81030b31) (w 0xe01784cb04be 0x153c02f87550065 0x132c212873f0ba2 0xec0008003054a))) (q (q (w 0x840068023001e 0x626589eb0892 0xaf422283c700a1 0x132c45684bd097e) (w 0x60008305061a 0x14a43a089550015 0x12141bf877e8007 0x9a002c1a701ee)) (q (w 0x1a437440018002 0x1c32f81e107e6 0x42248a4f001a 0xc44002400b87ea) (w 0x16f43d0872f0e22 0x78401c802b00a6 0x112400680070cbe 0x2c15283f50002)))) (q (q (q (w 0x123a002c013126a 0x40f0847b0eaa 0x1944e78005003e 0x1bf2002c005003e) (w 0x1c00280570fba 0x29dc016400b8002 0x24d4006400f80b6 0x2aca005c4490016)) (q (w 0x1c02b865f031a 0x422481db001a 0x5600f800b000a 0x7b4006807900ad) (w 0x2c00280010892 0x3a00ac015003e 0x3e39e875d0032 0x9cc2a3855d00ea))) (q (q (w 0x1cf450e800e802f 0x17344bf8070801f 0x4ec08280030052 0x1574293818304da) (w 0x5c0bd8177001e 0x75c32f80550252 0x188436b85ff03be 0x2c00680070e5e)) (q (w 0x40038009000a 0x542248935001a 0x41f880108003 0x430026) (w 0x0 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h44 h50 h52 h58 h64 h81 h91 h105 h122 h123 h124 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s1857798 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1495 u85 85) u89 89) u125 125),(R u52 (R u50 Z2663 50) 52),Z3939⟩,⟨Z453,(R u37 (R u1 Z1666 1) 37),(R u57 Z3110 57),Z4020⟩,⟨(R u71 Z745 71),Z2031,Z3351,Z4129⟩,⟨Z1197,Z2342,Z3707,Z1197⟩⟩,⟨⟨Z156,Z1538,Z2769,Z3959⟩,⟨Z497,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3200,Z4056⟩,⟨Z875,(R (R Z2140 u44 44) u58 58),Z3427,Z4151⟩,⟨Z1226,Z2373,Z3760,Z1226⟩⟩,⟨⟨Z288,Z1562,Z2824,Z3979⟩,⟨Z581,(R u37 Z1906 37),(R (R Z3263 u123 123) u125 125),Z4077⟩,⟨(R (R (R Z1019 u82 82) u83 83) u116 116),(R (R Z2219 u105 105) u123 123),Z3531,(R (R (R Z1019 u82 82) u83 83) u116 116)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z2414,Z3861,(R (R (R Z1338 u82 82) u89 89) u122 122)⟩⟩,⟨⟨(R Z360 u16 16),Z1595,(R u57 Z2922 57),Z3999⟩,⟨(R (R Z678 u16 16) u30 30),(R u101 Z1941 101),(R u124 Z3309 124),Z4107⟩,⟨(R Z1128 u82 82),Z2276,Z3617,(R Z1128 u82 82)⟩,⟨(R u124 (R u91 Z1430 91) 124),Z2468,Z3897,(R u124 (R u91 Z1430 91) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1499 u85 85) u89 89) u125 125),(R u37 Z2716 37),Z3944⟩,⟨Z457,Z1723,(R u57 Z3117 57),Z4025⟩,⟨Z787,Z2053,Z3373,Z4133⟩,⟨Z1205,Z2346,Z3715,Z1205⟩⟩,⟨⟨Z164,Z1542,Z2794,Z3964⟩,⟨(R u91 Z529 91),Z1825,(R (R Z3209 u122 122) u125 125),Z4061⟩,⟨(R u50 Z879 50),(R (R Z2164 u105 105) u122 122),Z3434,(R Z4161 u115 115)⟩,⟨(R u57 Z1245 57),Z2378,Z3778,(R u57 Z1245 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z1579 u27 27),Z2859,Z3984⟩,⟨Z602,(R u37 Z1910 37),Z3294,Z4082⟩,⟨Z1032,Z2251,Z3566,Z1032⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2427,Z3874,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4005⟩,⟨Z701,(R u37 (R u7 Z1971 7) 37),Z3321,Z4113⟩,⟨(R u7 Z1139 7),(R u101 Z2311 101),Z3651,(R u7 Z1139 7)⟩,⟨(R u124 Z1436 124),(R u52 (R u50 Z2557 50) 52),Z3907,(R u124 Z1436 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1530,Z2755,Z3949⟩,⟨Z479,Z1749,Z3158,Z4030⟩,⟨Z795,(R u57 Z2067 57),Z3384,Z4139⟩,⟨Z1213,Z2361,Z3722,Z1213⟩⟩,⟨⟨Z187,Z1546,(R (R Z2802 u114 114) u117 117),Z3969⟩,⟨(R (R Z567 u16 16) u28 28),(R Z1868 u116 116),(R Z3233 u64 64),Z4067⟩,⟨(R Z885 u17 17),(R Z2169 u122 122),Z3446,(R Z885 u17 17)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2385,Z3823,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1583,(R Z2883 u64 64),Z3989⟩,⟨(R Z625 u5 5),(R u37 Z1915 37),Z3298,(R Z4093 u115 115)⟩,⟨(R Z1098 u30 30),(R u124 Z2259 124),Z3589,(R Z1098 u30 30)⟩,⟨(R u91 Z1421 91),Z2437,Z3879,(R u91 Z1421 91)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u124 Z3097 124),Z4009⟩,⟨(R u7 Z719 7),(R u101 (R u71 Z1997 71) 101),Z3325,Z4117⟩,⟨(R u71 Z1163 71),Z2330,Z3666,(R u71 Z1163 71)⟩,⟨(R u124 Z1440 124),(R u52 (R u50 Z2648 50) 52),Z3918,(R u124 Z1440 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1534,(R u50 Z2765 50),Z3953⟩,⟨(R (R Z488 u66 66) u73 73),Z1773,(R (R Z3182 u30 30) u64 64),Z4051⟩,⟨Z804,(R u57 Z2080 57),Z3390,Z4145⟩,⟨Z1221,Z2369,Z3756,Z1221⟩⟩,⟨⟨(R Z269 u5 5),Z1553,Z2811,Z3973⟩,⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R u101 Z1889 101),Z3247,Z4071⟩,⟨Z982,(R Z2194 u44 44),Z3458,Z982⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2394,Z3833,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),(R u91 Z1590 91),(R Z2910 u116 116),(R Z3994 u115 115)⟩,⟨Z652,(R u101 Z1936 101),Z3304,Z4103⟩,⟨(R (R Z1124 u82 82) u85 85),(R u124 Z2266 124),Z3613,(R (R Z1124 u82 82) u85 85)⟩,⟨(R u91 Z1425 91),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3883,(R u91 Z1425 91)⟩⟩,⟨⟨Z446,Z1654,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4015⟩,⟨(R u7 Z725 7),Z2022,Z3331,(R Z4123 u115 115)⟩,⟨Z1191,Z2336,Z3690,Z1191⟩,⟨Z1463,(R u52 Z2654 52),(R Z3929 u115 115),Z1463⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R Z1496 u89 89) u125 125),(R u52 Z2666 52),Z3940⟩,⟨Z454,(R u37 (R u1 Z1672 1) 37),(R u57 Z3111 57),Z4022⟩,⟨(R u71 Z746 71),Z2034,Z3353,Z4130⟩,⟨Z1199,Z2343,Z3708,Z1199⟩⟩,⟨⟨Z158,Z1539,(R u50 Z2770 50),Z3960⟩,⟨Z500,Z1818,(R (R Z3205 u122 122) u125 125),Z4057⟩,⟨Z876,(R (R Z2141 u44 44) u58 58),Z3428,Z4152⟩,⟨Z1227,Z2374,Z3762,Z1227⟩⟩,⟨⟨Z293,Z1563,Z2829,Z3980⟩,⟨Z588,(R u37 Z1907 37),(R u124 Z3291 124),Z4078⟩,⟨(R (R (R Z1020 u82 82) u83 83) u116 116),(R (R Z2220 u105 105) u123 123),Z3545,(R (R (R Z1020 u82 82) u83 83) u116 116)⟩,⟨(R u91 Z1373 91),Z2418,Z3866,(R u91 Z1373 91)⟩⟩,⟨⟨(R u71 Z362 71),(R u91 Z1597 91),(R u57 Z2924 57),Z4001⟩,⟨Z682,Z1957,Z3317,(R Z4109 u115 115)⟩,⟨Z1129,(R u37 Z2285 37),Z3618,Z1129⟩,⟨(R u124 Z1433 124),Z2484,Z3899,(R u124 Z1433 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1527,(R Z2722 u49 49),Z3945⟩,⟨Z459,(R u50 Z1726 50),(R u57 Z3118 57),Z4026⟩,⟨Z788,Z2054,Z3375,(R Z4135 u115 115)⟩,⟨Z1209,Z2347,Z3716,Z1209⟩⟩,⟨⟨Z184,Z1543,Z2795,Z3965⟩,⟨(R u91 Z538 91),Z1831,Z3211,Z4063⟩,⟨Z881,(R (R Z2166 u105 105) u122 122),Z3437,Z4163⟩,⟨Z1288,Z2381,Z3784,Z1288⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u91 Z1580 91),(R u52 Z2866 52),Z3985⟩,⟨Z605,(R u37 Z1911 37),(R u124 Z3295 124),Z4085⟩,⟨(R (R Z1046 u5 5) u17 17),(R u124 Z2252 124),Z3568,(R (R Z1046 u5 5) u17 17)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2430,Z3875,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨Z386,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3010 57),Z4006⟩,⟨Z703,(R u37 (R u7 Z1973 7) 37),Z3322,Z4114⟩,⟨(R u7 Z1143 7),(R u101 Z2317 101),Z3661,(R u7 Z1143 7)⟩,⟨Z1437,(R u50 Z2560 50),Z3909,Z1437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1531,(R u50 Z2758 50),Z3950⟩,⟨Z482,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z3179 u58 58) u64 64),Z4032⟩,⟨Z798,(R u57 Z2070 57),Z3385,Z4140⟩,⟨Z1215,Z2362,Z3724,Z1215⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1547,(R (R Z2804 u114 114) u117 117),Z3970⟩,⟨(R (R Z568 u16 16) u44 44),(R Z1869 u116 116),(R Z3234 u64 64),Z4068⟩,⟨(R (R Z938 u17 17) u27 27),Z2170,Z3449,(R (R Z938 u17 17) u27 27)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2388,Z3824,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z334,(R u91 Z1584 91),Z2888,Z3990⟩,⟨Z628,(R u101 Z1932 101),(R u124 Z3301 124),Z4095⟩,⟨(R Z1101 u30 30),(R u124 Z2261 124),Z3609,(R Z1101 u30 30)⟩,⟨(R u91 Z1422 91),(R (R Z2456 u44 44) u64 64),Z3880,(R u91 Z1422 91)⟩⟩,⟨⟨Z440,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z4010⟩,⟨(R u7 Z720 7),(R u101 (R u71 Z1999 71) 101),Z3326,Z4118⟩,⟨Z1182,Z2332,Z3668,Z1182⟩,⟨Z1447,(R u52 (R u50 Z2650 50) 52),Z3921,Z1447⟩⟩⟩,⟨⟨⟨Z141,Z1535,(R u50 Z2766 50),(R Z3955 u115 115)⟩,⟨(R (R Z490 u66 66) u73 73),Z1788,(R (R Z3183 u30 30) u58 58),Z4053⟩,⟨Z807,Z2086,Z3395,Z4146⟩,⟨Z1222,Z2370,Z3757,Z1222⟩⟩,⟨⟨(R Z270 u5 5),Z1555,Z2815,(R Z3975 u115 115)⟩,⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R u101 Z1891 101),(R (R Z3258 u123 123) u125 125),Z4072⟩,⟨(R u52 Z989 52),(R Z2195 u44 44),Z3495,(R u52 Z989 52)⟩,⟨Z1326,Z2401,Z3835,Z1326⟩⟩,⟨⟨(R u7 Z340 7),(R u91 Z1591 91),(R Z2911 u116 116),Z3995⟩,⟨(R (R Z673 u16 16) u30 30),(R u101 Z1937 101),Z3305,Z4104⟩,⟨(R (R Z1125 u82 82) u85 85),(R u124 Z2268 124),Z3614,(R (R Z1125 u82 82) u85 85)⟩,⟨(R u124 (R u91 Z1427 91) 124),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3885,(R u124 (R u91 Z1427 91) 124)⟩⟩,⟨⟨Z450,Z1655,(R u124 (R (R Z3103 u116 116) u123 123) 124),Z4016⟩,⟨(R u71 Z736 71),Z2025,Z3333,Z4124⟩,⟨Z1193,Z2339,Z3692,Z1193⟩,⟨(R Z1469 u30 30),(R u52 Z2657 52),Z3931,(R Z1469 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z1497 u85 85) u125 125),(R u37 Z2703 37),Z3941⟩,⟨Z455,(R u37 (R u1 Z1677 1) 37),(R u57 Z3112 57),Z4023⟩,⟨(R u71 Z748 71),Z2049,Z3359,Z4131⟩,⟨Z1200,Z2344,Z3710,Z1200⟩⟩,⟨⟨Z159,Z1540,(R u50 Z2771 50),Z3961⟩,⟨(R Z519 u27 27),Z1819,(R (R Z3206 u122 122) u125 125),Z4058⟩,⟨(R u50 Z877 50),(R Z2142 u58 58),Z3432,(R Z4158 u115 115)⟩,⟨Z1229,Z2375,Z3763,Z1229⟩⟩,⟨⟨(R u7 Z304 7),Z1568,Z2841,Z3981⟩,⟨Z598,(R u37 Z1908 37),Z3292,Z4079⟩,⟨(R (R Z1021 u83 83) u116 116),(R (R Z2222 u105 105) u123 123),Z3563,(R (R Z1021 u83 83) u116 116)⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2420,Z3868,(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩⟩,⟨⟨(R u71 Z365 71),(R u91 Z1598 91),(R u57 Z2925 57),Z4002⟩,⟨Z688,Z1958,Z3318,Z4110⟩,⟨(R u7 Z1132 7),(R u37 Z2291 37),Z3619,(R u7 Z1132 7)⟩,⟨Z1434,Z2486,Z3901,Z1434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1528,Z2753,Z3946⟩,⟨Z460,(R u50 Z1729 50),(R u57 Z3123 57),Z4027⟩,⟨Z790,Z2056,Z3380,Z4136⟩,⟨Z1210,Z2348,Z3718,Z1210⟩⟩,⟨⟨Z185,Z1544,Z2799,Z3966⟩,⟨(R (R Z541 u67 67) u73 73),Z1866,Z3230,Z4064⟩,⟨(R u50 Z882 50),(R (R Z2167 u105 105) u122 122),Z3439,Z4164⟩,⟨Z1296,Z2382,Z3805,Z1296⟩⟩,⟨⟨(R u71 Z320 71),Z1581,Z2869,Z3987⟩,⟨Z609,(R u37 Z1912 37),(R u124 Z3296 124),Z4087⟩,⟨Z1076,(R u124 Z2255 124),Z3569,Z1076⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2432,Z3876,(R (R u91 (R Z1392 u83 83) 91) u123 123)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u57 Z3011 57),Z4007⟩,⟨Z704,(R u37 (R u7 Z1974 7) 37),Z3323,Z4115⟩,⟨(R u7 Z1145 7),(R (R Z2325 u105 105) u125 125),Z3663,(R u7 Z1145 7)⟩,⟨(R u124 Z1438 124),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3915,(R u124 Z1438 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1532,Z2762,Z3951⟩,⟨Z485,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4033⟩,⟨Z799,(R u57 Z2074 57),Z3386,(R Z4142 u115 115)⟩,⟨Z1219,Z2365,Z3752,Z1219⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1548,Z2806,Z3971⟩,⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z1870 u116 116),(R Z3235 u64 64),Z4069⟩,⟨Z970,(R Z2191 u44 44),Z3452,Z970⟩,⟨(R (R Z1312 u28 28) u58 58),Z2389,Z3829,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),(R u91 Z1585 91),(R Z2906 u116 116),Z3991⟩,⟨Z635,(R u101 Z1933 101),(R u124 Z3302 124),Z4099⟩,⟨(R Z1102 u30 30),(R u124 Z2263 124),Z3610,(R Z1102 u30 30)⟩,⟨(R u91 Z1423 91),(R (R Z2457 u16 16) u44 44),Z3881,(R u91 Z1423 91)⟩⟩,⟨⟨Z443,Z1634,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R Z4012 u115 115)⟩,⟨(R u7 Z722 7),(R u101 (R u71 Z2000 71) 101),Z3327,Z4119⟩,⟨Z1184,Z2333,Z3670,Z1184⟩,⟨Z1459,(R u52 (R u50 Z2651 50) 52),Z3923,Z1459⟩⟩⟩,⟨⟨⟨Z152,Z1536,Z2767,Z3956⟩,⟨(R (R Z491 u66 66) u73 73),(R (R Z1813 u67 67) u97 97),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4054⟩,⟨Z809,Z2117,Z3424,(R Z4148 u115 115)⟩,⟨Z1224,Z2371,Z3758,Z1224⟩⟩,⟨⟨(R Z272 u5 5),Z1556,Z2817,Z3976⟩,⟨Z576,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3259 u123 123) u125 125),(R Z4074 u115 115)⟩,⟨(R (R Z1017 u82 82) u83 83),(R (R Z2217 u105 105) u123 123),Z3500,(R (R Z1017 u82 82) u83 83)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z2408,Z3837,(R (R (R Z1336 u82 82) u89 89) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R u91 Z1592 91),(R u57 Z2919 57),Z3997⟩,⟨(R (R Z675 u16 16) u30 30),(R u101 Z1938 101),(R u124 Z3307 124),Z4105⟩,⟨(R Z1126 u85 85),(R u124 Z2269 124),Z3615,(R Z1126 u85 85)⟩,⟨(R u91 Z1428 91),Z2464,Z3886,(R u91 Z1428 91)⟩⟩,⟨⟨Z451,Z1657,(R u124 (R (R Z3104 u116 116) u122 122) 124),Z4018⟩,⟨(R u71 Z739 71),Z2028,Z3337,Z4125⟩,⟨Z1195,Z2340,Z3696,Z1195⟩,⟨(R Z1470 u30 30),(R u52 (R u50 Z2659 50) 52),Z3935,(R Z1470 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z1498 u85 85) u89 89) u125 125),(R u37 Z2710 37),Z3942⟩,⟨Z456,Z1712,(R u57 Z3116 57),Z4024⟩,⟨Z785,Z2051,Z3372,Z4132⟩,⟨Z1202,Z2345,Z3713,Z1202⟩⟩,⟨⟨Z161,Z1541,Z2793,Z3962⟩,⟨(R u91 Z525 91),Z1822,(R (R Z3207 u122 122) u125 125),(R Z4060 u115 115)⟩,⟨Z878,(R (R Z2143 u44 44) u58 58),Z3433,(R Z4160 u115 115)⟩,⟨(R u57 Z1242 57),Z2377,Z3764,(R u57 Z1242 57)⟩⟩,⟨⟨(R u7 Z314 7),Z1569,(R (R Z2855 u115 115) u117 117),Z3983⟩,⟨Z599,(R u37 Z1909 37),Z3293,Z4081⟩,⟨(R (R Z1022 u82 82) u116 116),Z2250,Z3564,(R (R Z1022 u82 82) u116 116)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2424,Z3873,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨(R u71 Z366 71),Z1606,(R u57 Z2928 57),Z4003⟩,⟨Z690,(R u37 (R u7 Z1962 7) 37),Z3319,Z4112⟩,⟨(R u7 Z1137 7),(R u101 Z2304 101),Z3645,(R u7 Z1137 7)⟩,⟨(R u124 Z1435 124),Z2487,Z3903,(R u124 Z1435 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1529,(R u50 Z2754 50),Z3948⟩,⟨Z478,(R u50 Z1732 50),(R u57 Z3124 57),(R Z4029 u115 115)⟩,⟨Z794,Z2057,Z3382,Z4138⟩,⟨Z1212,Z2349,Z3719,Z1212⟩⟩,⟨⟨Z186,Z1545,(R (R Z2800 u114 114) u117 117),Z3968⟩,⟨Z546,(R Z1867 u116 116),(R Z3232 u64 64),Z4065⟩,⟨(R u50 Z884 50),(R (R Z2168 u105 105) u122 122),Z3445,Z4167⟩,⟨(R (R Z1309 u28 28) u30 30),Z2383,Z3809,(R (R Z1309 u28 28) u30 30)⟩⟩,⟨⟨(R u71 Z321 71),Z1582,(R u52 Z2878 52),Z3988⟩,⟨(R Z621 u5 5),(R u37 Z1913 37),(R u124 Z3297 124),Z4089⟩,⟨Z1088,(R u124 Z2257 124),Z3570,Z1088⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2435,Z3878,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z1630 u16 16) u30 30) u64 64),(R u57 Z3013 57),Z4008⟩,⟨Z705,(R u101 (R u71 Z1988 71) 101),Z3324,Z4116⟩,⟨(R u7 Z1149 7),Z2329,Z3665,(R u7 Z1149 7)⟩,⟨(R u124 Z1439 124),(R Z2620 u49 49),Z3917,(R u124 Z1439 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1533,(R u50 Z2764 50),Z3952⟩,⟨(R (R Z487 u66 66) u73 73),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4050⟩,⟨Z801,(R u57 Z2076 57),Z3388,Z4143⟩,⟨Z1220,Z2367,Z3754,Z1220⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1550,Z2808,Z3972⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R Z3236 u64 64),Z4070⟩,⟨(R u52 Z974 52),(R Z2193 u44 44),Z3456,(R u52 Z974 52)⟩,⟨(R (R Z1313 u30 30) u58 58),Z2392,Z3830,(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),(R u91 Z1586 91),(R Z2908 u116 116),Z3992⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 Z1934 101),(R u124 Z3303 124),Z4101⟩,⟨(R (R Z1123 u82 82) u85 85),(R u124 Z2265 124),Z3611,(R (R Z1123 u82 82) u85 85)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3882,(R u124 (R u91 Z1424 91) 124)⟩⟩,⟨⟨Z444,Z1641,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4013⟩,⟨(R u7 Z723 7),Z2011,Z3328,(R Z4122 u115 115)⟩,⟨Z1187,Z2335,Z3689,Z1187⟩,⟨Z1461,(R u52 Z2653 52),Z3925,Z1461⟩⟩⟩,⟨⟨⟨Z155,Z1537,Z2768,Z3958⟩,⟨Z493,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3199,Z4055⟩,⟨Z810,(R (R Z2138 u44 44) u58 58),Z3425,Z4149⟩,⟨Z1225,Z2372,Z3759,Z1225⟩⟩,⟨⟨Z287,Z1557,Z2821,Z3978⟩,⟨Z577,Z1905,(R (R Z3260 u123 123) u125 125),Z4075⟩,⟨(R (R (R Z1018 u82 82) u83 83) u116 116),(R Z2218 u105 105),Z3524,(R (R (R Z1018 u82 82) u83 83) u116 116)⟩,⟨(R (R Z1337 u89 89) u122 122),Z2411,Z3854,(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z1594,(R u57 Z2921 57),Z3998⟩,⟨(R (R Z676 u16 16) u30 30),(R u101 Z1939 101),(R u124 Z3308 124),Z4106⟩,⟨(R (R Z1127 u82 82) u85 85),Z2271,Z3616,(R (R Z1127 u82 82) u85 85)⟩,⟨(R u124 (R u91 Z1429 91) 124),Z2466,Z3895,(R u124 (R u91 Z1429 91) 124)⟩⟩,⟨⟨Z452,Z1658,(R u57 Z3106 57),Z4019⟩,⟨(R u71 Z742 71),Z2029,Z3339,Z4128⟩,⟨Z1196,Z2341,Z3703,Z1196⟩,⟨(R Z1472 u30 30),(R u52 (R u50 Z2660 50) 52),Z3937,(R Z1472 u30 30)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
