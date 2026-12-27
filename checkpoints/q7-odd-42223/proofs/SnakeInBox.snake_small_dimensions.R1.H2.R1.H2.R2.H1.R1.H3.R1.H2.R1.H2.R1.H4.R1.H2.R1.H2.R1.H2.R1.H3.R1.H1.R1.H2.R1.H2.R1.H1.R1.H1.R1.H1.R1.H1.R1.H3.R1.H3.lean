import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 909391) (lf 62129856946257)) (node (node (lf 3288604689) (lf 123155503644696) (lf 3288604689) (lf 3288604689)) (lf 62126769446957) (lf 1117015867454554264) (lf 140203773386943)) (node (node (lf 1261025489527685128) (lf 117659958689846) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12953542813) (lf 9371950412022486253726) (lf 3195163)) (node (node (lf 53328528777241) (lf 2031823) (lf 53328528777241) (lf 53328528777241)) (lf 581699) (lf 7449960491) (lf 3457357))) (node (node (node (lf 73735) (lf 10200743943) (lf 73735) (lf 73735)) (lf 58826892337187) (lf 132506252353741) (lf 9445818464107209818288)) (node (node (lf 5570256915) (lf 116558702215196) (lf 5570256915) (lf 5570256915)) (lf 7084346957107568115856) (lf 68725718605909) (lf 141304224686273)) (node (node (lf 50031738707987) (lf 126456320278586) (lf 50031738707987) (lf 50031738707987)) (lf 1135012671697289372) (lf 123709622460577) (lf 3408169)) (node (node (lf 123705863938193) (lf 131955757547606) (lf 123705863938193) (lf 123705863938193)) (lf 125908377247941) (lf 68727060930637) (lf 3359067))) (node (node (node (lf 2751668233) (lf 1105999) (lf 2751668233) (lf 2751668233)) (lf 59926403915789) (lf 1531274456545656852) (lf 2089143)) (node (node (lf 117108257235091) (lf 13892911144) (lf 117108257235091) (lf 117108257235091)) (lf 11437260579116744491030) (lf 123709890977949) (lf 3416479)) (node (node (lf 10478164980977407000588) (lf 138551351017536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 69823216672815) (lf 13134568226422340206628) (lf 3359031)) (node (node (lf 55528088969251) (lf 16644882534) (lf 55528088969251) (lf 55528088969251)) (lf 1477237857751433224) (lf 132507057823917) (lf 3424613))) (node (node (node (lf 647215) (lf 16912449543) (lf 647215) (lf 647215)) (lf 12819243183) (lf 12617996332616565440534) (lf 1711436586065690716)) (node (node (lf 84023517438318590189256710) (lf 13892943916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288604825) (lf 69825498701911) (lf 3326223)) (node (node (lf 10805829787) (lf 16913031292) (lf 10805829787) (lf 10805829787)) (lf 35738356162593) (lf 13208364209366475784230) (lf 3522881)) (node (lf 88859811084653856798556166) (lf 6241755205) (lf 69826572574823) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (lf 10920940892388331929608) (lf 1958095) (lf 13577312605488510992432)) (node (node (lf 10805715081) (lf 16644243480) (lf 10805715081) (lf 10805715081)) (lf 62126769446929) (lf 6241869851) (lf 141304359002337)) (node (node (lf 88520954912905) (lf 131953610063926) (lf 88520954912905) (lf 88520954912905)) (lf 2072763) (lf 1585320401457348688) (lf 3391773)) (node (node (lf 35736342700049) (lf 17047347326) (lf 35736342700049) (lf 35736342700049)) (lf 1630403) (lf 15906726059) (lf 3375445))) (node (node (node (lf 1122439) (lf 11274616839) (lf 1122439) (lf 1122439)) (lf 96218878664867) (lf 5839167571) (lf 1007699)) (node (node (lf 10403111059) (lf 126454307012636) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 68725987057749) (lf 141303419248833)) (node (node (lf 120407060603027) (lf 139650460008506) (lf 120407060603027) (lf 120407060603027)) (lf 35738356244511) (lf 9445746397716005126304) (lf 3522857)) (node (node (lf 123708011454609) (lf 125359358771296) (lf 123708011454609) (lf 123708011454609)) (lf 6912925767) (lf 68726792429613) (lf 3318163))) (node (node (node (lf 92368641532038) (lf 14362001415) (lf 92368641532038) (lf 92368641532038)) (lf 11068532857727317475340) (lf 120960776315076) (lf 17249018073)) (node (node (lf 117108525703317) (lf 125355600674856) (lf 117108525703317) (lf 117108525703317)) (lf 12416639145) (lf 139103322218709) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 14362001475) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200686117051) (lf 15839568068) (lf 3506487)) (node (node (lf 55528088969221) (lf 138554572243056) (lf 55528088969221) (lf 55528088969221)) (lf 876635) (lf 139104127590605) (lf 3359079))) (node (node (node (lf 1433745) (lf 85772107743256) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 119311441764505) (lf 208915598770268)) (node (node (lf 100615985504407) (lf 125355869110316) (lf 100615985504407) (lf 100615985504407)) (lf 1531963) (lf 52232909938719) (lf 3522835)) (node (node (lf 10671579287) (lf 14228774996) (lf 10671579287) (lf 10671579287)) (lf 1441187619047604256) (lf 57731273498665) (lf 3342663)) (node (lf 100617059377319) (lf 100344827939109294114897932) (lf 69826438291503) (lf 3441009)))) (node (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (lf 101166882300070) (lf 5436448785) (lf 141303419363565)) (node (node (lf 14027071633) (lf 94568469331996) (lf 14027071633) (lf 14027071633)) (lf 132504104607919) (lf 104576584825608357357961242) (lf 141304358969537)) (node (node (lf 7969822190145161576596) (lf 105565599039546) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1581213) (lf 1585320401323032608) (lf 3359011)) (node (node (lf 87045020344130017658339344) (lf 126458065109076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 6778691653) (lf 62129722712165) (lf 3490133))) (node (node (node (lf 1122313) (lf 12214255623) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 5839151123) (lf 679987)) (node (node (lf 46730922074131) (lf 139648446742556) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 68725987057693) (lf 3227907)) (node (node (lf 981871590655615122) (lf 13893107776) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956087) (lf 7181475939) (lf 3326251)) (node (node (lf 2885984291) (lf 138553498501216) (lf 2885984291) (lf 2885984291)) (lf 5436399685) (lf 132507057873125) (lf 3440993))) (node (node (node (lf 24740957888517) (lf 15301640199) (lf 24740957888517) (lf 24740957888517)) (lf 3288719399) (lf 990910679573102740) (lf 8389615707)) (node (node (lf 30238247673875) (lf 138549740404776) (lf 30238247673875) (lf 30238247673875)) (lf 101717107875993) (lf 139103053717661) (lf 3326217)) (node (node (lf 4228128799) (lf 15301640259) (lf 4228128799) (lf 4228128799)) (lf 140200686117039) (lf 15839568068) (lf 3440955)) (node (node (lf 30239321546787) (lf 139654889193596) (lf 30239321546787) (lf 30239321546787)) (lf 1925325) (lf 9298240007368016167084) (lf 3506535))) (node (node (node (lf 1433759) (lf 102264782405656) (lf 1433759) (lf 1433759)) (lf 26941189365801) (lf 136904298930389) (lf 69826438225983)) (node (node (lf 1253401) (lf 138550008840236) (lf 1253401) (lf 1253401)) (lf 11585104749883086422042) (lf 105785658223678075989245982) (lf 3277079)) (node (node (lf 1318945) (lf 15034081376) (lf 1318945) (lf 1318945)) (lf 12953575585) (lf 7584161893) (lf 3457353)) (node (lf 1384489) (lf 14832738501) (lf 140203907735787) (lf 3539313)))) (node (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (lf 101166882300040) (lf 6510223377) (lf 132507057660081)) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 1810525) (lf 141304224751857)) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (lf 1417373) (lf 123710025179345) (lf 3227943)) (node (node (lf 123705863954585) (lf 139652204838996) (lf 123705863954585) (lf 123705863954585)) (lf 46734412128261) (lf 68726792478765) (lf 3424599))) (node (node (node (lf 2751537157) (lf 12885426183) (lf 2751537157) (lf 2751537157)) (lf 59926403964965) (lf 1531274456545771588) (lf 2040023)) (node (node (lf 46730922074117) (lf 105564391079976) (lf 46730922074117) (lf 46730922074117)) (lf 1396149973036711974) (lf 68725718491165) (lf 3293443)) (node (node (lf 18143888187405) (lf 125357211287616) (lf 18143888187405) (lf 18143888187405)) (lf 34638576148511) (lf 106993846205060452603936802) (lf 3522861)) (node (node (lf 3422904355) (lf 16644866148) (lf 3422904355) (lf 3422904355)) (lf 7047094281) (lf 130307900350637) (lf 3539297))) (node (node (node (lf 112161729937549) (lf 16107044871) (lf 112161729937549) (lf 112161729937549)) (lf 4228243495) (lf 1540282755446358086) (lf 8523833403)) (node (node (lf 47832447000599) (lf 105564659515436) (lf 47832447000599) (lf 47832447000599)) (lf 16711688377) (lf 9298167940976408625308) (lf 3211535)) (node (node (lf 6375596059) (lf 16107724912) (lf 6375596059) (lf 6375596059)) (lf 7084410014100092207262) (lf 13208364209916567371846) (lf 3408193)) (node (lf 56628540153895) (lf 1925339) (lf 1957999) (lf 3309933))) (node (node (node (lf 5435957261) (lf 10201194520) (lf 5435957261) (lf 5435957261)) (lf 35737416605737) (lf 1117015867454570708) (lf 1720444884026638398)) (node (node (lf 18143619751945) (lf 12214362166) (lf 18143619751945) (lf 18143619751945)) (lf 12550758555) (lf 123710025162911) (lf 3424537)) (node (node (lf 53328528793625) (lf 15436734566) (lf 53328528793625) (lf 53328528793625)) (lf 12953460897) (lf 1925227) (lf 3244363)) (node (lf 26940786663433) (lf 15906480269) (lf 8855513644349823500462) (lf 3506547))))) (node (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 10920940892388331929636) (lf 1712335) (lf 62129856913457)) (node (node (lf 5436088337) (lf 125354526933016) (lf 5436088337) (lf 5436088337)) (lf 62125695672337) (lf 1794139) (lf 1153061708313116862)) (node (node (lf 1261025489527668744) (lf 123157516910646) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16980123835) (lf 1843297) (lf 3244315)) (node (node (lf 35736342732817) (lf 16912449615) (lf 35736342732817) (lf 35736342732817)) (lf 680003) (lf 7181459499) (lf 3490125))) (node (node (node (lf 188423) (lf 10201653272) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 132506252353681) (lf 1153054011731607728)) (node (node (lf 82814444134824463330082835) (lf 117658213859356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 51133398294557) (lf 141303956250849)) (node (node (lf 10404368998033204142098) (lf 131953878499386) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1564735) (lf 9445746397716005191888) (lf 3424553)) (node (node (lf 106113677861009) (lf 16644751446) (lf 106113677861009) (lf 106113677861009)) (lf 116561924366530) (lf 68727060930605) (lf 3277149))) (node (node (node (lf 79790579942186610048679940) (lf 1695879) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11068262641749675245580) (lf 121510599237781) (lf 1892567)) (node (node (lf 10537312403) (lf 116559507521576) (lf 10537312403) (lf 10537312403)) (lf 105015642742935) (lf 139103053766869) (lf 3424517)) (node (node (lf 10478164982626875768844) (lf 139650862661696) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 69823216672799) (lf 13134550210374361710628) (lf 3408183)) (node (node (lf 55528357404707) (lf 138553901154406) (lf 55528357404707) (lf 55528357404707)) (lf 647245) (lf 139104396091597) (lf 3457381))) (node (node (node (lf 9961593105864873607174) (lf 16912539772) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 999917878962077846) (lf 208915598884972)) (node (node (lf 84023517546408279781031942) (lf 116559775957036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136902151184553) (lf 53332690001951) (lf 3440913)) (node (node (lf 10805829783) (lf 17046683715) (lf 10805829783) (lf 10805829783)) (lf 1441187619047604256) (lf 130857387475110) (lf 3547567)) (node (lf 96218610196643) (lf 5167947789) (lf 62129856897071) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (lf 10920940892388331913224) (lf 1712209) (lf 13577312605488510795824)) (node (node (lf 11879456905) (lf 138548666662936) (lf 11879456905) (lf 11879456905)) (lf 91882494582086001678942224) (lf 6376087635) (lf 141304359002305)) (node (node (lf 119307280490633) (lf 16644489270) (lf 119307280490633) (lf 119307280490633)) (lf 12550774941) (lf 1585320401457348640) (lf 3440925)) (node (node (lf 53328528744465) (lf 117661971955796) (lf 53328528744465) (lf 53328528744465)) (lf 1613893) (lf 16040943787) (lf 3391829))) (node (node (node (lf 1237127) (lf 11275395112) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 6107603027) (lf 1007667)) (node (node (lf 84672462880915) (lf 131951865233436) (lf 84672462880915) (lf 84672462880915)) (lf 3959840787) (lf 53332555767837) (lf 9482770506747171700928)) (node (node (lf 120409073901723) (lf 12885450816) (lf 120409073901723) (lf 120409073901723)) (lf 69823350956091) (lf 9445746397715736690848) (lf 3195179)) (node (node (lf 7084274890716363292816) (lf 126458870415456) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 98531217821735768159698950) (lf 59930162339885) (lf 3342687))) (node (node (node (lf 92369178402950) (lf 14362402902) (lf 92369178402950) (lf 92369178402950)) (lf 11068532859376786243596) (lf 120960776315028) (lf 140754200232120)) (node (node (lf 14295441557) (lf 126455112319016) (lf 14295441557) (lf 14295441557)) (lf 12416639129) (lf 123709890928797) (lf 3522821)) (node (node (lf 1302559) (lf 14362894422) (lf 1302559) (lf 1302559)) (lf 106115691372719) (lf 1933541) (lf 3522871)) (node (node (lf 55528357404677) (lf 139654083887216) (lf 55528357404677) (lf 55528357404677)) (lf 12175328519692063703106) (lf 139104127590573) (lf 3408231))) (node (node (node (lf 1695889) (lf 92369177608216) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 136904298930391) (lf 17249050861)) (node (node (lf 118209782161559) (lf 126455380754476) (lf 118209782161559) (lf 118209782161559)) (lf 11585104751532957909034) (lf 69825364418591) (lf 3195157)) (node (node (lf 12819095707) (lf 14362001487) (lf 12819095707) (lf 12819095707)) (lf 1441187619047604256) (lf 7584161895) (lf 3375433)) (node (lf 127005875314855) (lf 14027432133) (lf 110620845065368920025317422) (lf 3457393)))) (node (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (lf 96768366002312) (lf 62128917192781) (lf 132507192107217)) (node (node (lf 14027202705) (lf 100066027552796) (lf 14027202705) (lf 14027202705)) (lf 106114751766697) (lf 14967087323) (lf 141304358904033)) (node (node (lf 7969822186296669536392) (lf 12482797626) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 2072769) (lf 123710025212121) (lf 3391779)) (node (node (lf 87046200935750735069642768) (lf 131955623329876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 5704818693) (lf 68727060930667) (lf 3539285))) (node (node (node (lf 1140924421) (lf 12214919222) (lf 1140924421) (lf 1140924421)) (lf 26941055131685) (lf 102157552558725185994768402) (lf 1666398938913718322)) (node (node (lf 46731190509587) (lf 94569274638376) (lf 46731190509587) (lf 46731190509587)) (lf 34638307680295) (lf 68725718556749) (lf 3252619)) (node (node (lf 1286173) (lf 116561118134336) (lf 1286173) (lf 1286173)) (lf 69823350956079) (lf 6778806307) (lf 3375405)) (node (node (lf 2886000675) (lf 139653010145376) (lf 2886000675) (lf 2886000675)) (lf 4765294601) (lf 139104396091627) (lf 3473761))) (node (node (node (lf 42334217805837) (lf 15301927012) (lf 42334217805837) (lf 42334217805837)) (lf 4228259887) (lf 1761367) (lf 8389615675)) (node (node (lf 47830433718291) (lf 139649252048936) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297257) (lf 9298167940976811344028) (lf 3178765)) (node (node (lf 6375612447) (lf 15302418532) (lf 6375612447) (lf 6375612447)) (lf 140200686117023) (lf 1892455) (lf 3522875)) (node (lf 56627600613411) (lf 1794255) (lf 9298240007368015970476) (lf 3539303))) (node (node (node (lf 1695919) (lf 105563317338136) (lf 1695919) (lf 1695919)) (lf 35737416622125) (lf 123709622493337) (lf 1720444884832075870)) (node (node (lf 18143619768341) (lf 139649520484396) (lf 18143619768341) (lf 18143619768341)) (lf 94905178124557991190806554) (lf 140202833862875) (lf 3326231)) (node (node (lf 18144022470681) (lf 15301640271) (lf 18144022470681) (lf 18144022470681)) (lf 141300197744817) (lf 62129454227497) (lf 3490121)) (node (lf 26940786663461) (lf 15906480325) (lf 140203907735783) (lf 3359091)))) (node (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (lf 1400875) (lf 7583965201) (lf 1153054011731837136)) (node (node (lf 1812111379) (lf 13087506460) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 53332555817045) (lf 141304224751841)) (node (node (lf 32437673631771) (lf 117660227125306) (lf 32437673631771) (lf 32437673631771)) (lf 2072749) (lf 123710025179297) (lf 3309863)) (node (node (lf 123708011454623) (lf 123159664394326) (lf 123708011454623) (lf 123708011454623)) (lf 55530505150469) (lf 68727060930661) (lf 3473751))) (node (node (node (lf 22541666230281) (lf 12886007872) (lf 22541666230281) (lf 22541666230281)) (lf 26941055082509) (lf 1531274456545771540) (lf 2039991)) (node (node (lf 46731190509573) (lf 11274838056) (lf 46731190509573) (lf 46731190509573)) (lf 1396149973036711958) (lf 105180088500219139439820828) (lf 3326211)) (node (node (lf 51129505521685) (lf 126456722931776) (lf 51129505521685) (lf 51129505521685)) (lf 69823216705591) (lf 1876069) (lf 3359023)) (node (node (lf 87650737709102135901454371) (lf 138553766936676) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1477237857751449668) (lf 139104127639725) (lf 3309923))) (node (node (node (lf 112161730035853) (lf 16107233392) (lf 112161730035853) (lf 112161730035853)) (lf 7449468967) (lf 1540282755446358038) (lf 8255266875)) (node (node (lf 47832446984211) (lf 11543273516) (lf 47832446984211) (lf 47832446984211)) (lf 12416524441) (lf 1826911) (lf 3244303)) (node (node (lf 4228112407) (lf 2031683) (lf 4228112407) (lf 4228112407)) (lf 9371810785588751483038) (lf 13208364209916567371814) (lf 3440961)) (node (lf 56628540137507) (lf 1053962173398220994) (lf 62129856929895) (lf 3211631))) (node (node (node (lf 2214731785) (lf 13892780056) (lf 2214731785) (lf 2214731785)) (lf 26941055115281) (lf 1008925627905638552) (lf 14093884496544365527102)) (node (node (lf 10330320810210796666888) (lf 12214460470) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104466155389082) (lf 140202833862815) (lf 3473689)) (node (node (lf 53330676293663) (lf 16107044943) (lf 53330676293663) (lf 53330676293663)) (lf 17248559265) (lf 7449976939) (lf 3260747)) (node (lf 57727649128487) (lf 663631) (lf 9372026984762365821102) (lf 3539315))))) (node (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (lf 89464347790445215167578120) (lf 1695943) (lf 62129856716849)) (node (node (lf 5436219409) (lf 126454038577176) (lf 5436219409) (lf 5436219409)) (lf 35737416572945) (lf 6376104027) (lf 141304359002361)) (node (node (lf 88520954929289) (lf 125356540198966) (lf 88520954929289) (lf 88520954929289)) (lf 1532077) (lf 53332690051153) (lf 3277083)) (node (node (lf 53328528777233) (lf 16913129596) (lf 53328528777233) (lf 53328528777233)) (lf 811075) (lf 109412288176133265261609002) (lf 3178833))) (node (node (node (lf 319495) (lf 10469212167) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 1008921229322190992) (lf 1153054011597390000)) (node (node (lf 10134659219) (lf 123155772080156) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 68725718605853) (lf 141303956250817)) (node (node (lf 10404369013426501148690) (lf 16644522042) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356244535) (lf 8302034753247350751392) (lf 3457321)) (node (node (lf 123705863905425) (lf 138552827412566) (lf 123705863905425) (lf 123705863905425)) (lf 125358017388738) (lf 62129722466349) (lf 3211615))) (node (node (node (lf 92919001391241) (lf 14227767303) (lf 92919001391241) (lf 92919001391241)) (lf 11068532859376786292772) (lf 119311307415701) (lf 1892535)) (node (node (lf 14295408787) (lf 117659019165736) (lf 14295408787) (lf 14295408787)) (lf 855785096552431766) (lf 121510733455517) (lf 3449251)) (node (node (lf 10805813403) (lf 14227767363) (lf 10805813403) (lf 10805813403)) (lf 106115691405487) (lf 13134568224772871192612) (lf 3424567)) (node (node (lf 24741763391493) (lf 139653412798566) (lf 24741763391493) (lf 24741763391493)) (lf 745551) (lf 139104396091565) (lf 3506533))) (node (node (node (lf 1187975) (lf 17046683655) (lf 1187975) (lf 1187975)) (lf 12819226795) (lf 123709622509781) (lf 208915598884956)) (node (node (lf 100615582834835) (lf 117659287601196) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184537) (lf 69825498701855) (lf 3457297)) (node (node (lf 12819112095) (lf 17047249022) (lf 12819112095) (lf 12819112095)) (lf 175926223028272) (lf 62129454243941) (lf 3227973)) (node (lf 100616656707747) (lf 7315628109) (lf 69826572574767) (lf 3375473)))) (node (node (node (node (lf 106663500726406) (lf 3473789) (lf 106663500726406) (lf 106663500726406)) (lf 97318121824393) (lf 6510223437) (lf 13577312605488242360368)) (node (node (lf 14026940553) (lf 139648178307096) (lf 14026940553) (lf 14026940553)) (lf 106114751783081) (lf 6376087579) (lf 141304358969585)) (node (node (lf 119307817394313) (lf 138550679928886) (lf 119307817394313) (lf 119307817394313)) (lf 16980074669) (lf 12986944728738600452128) (lf 3522845)) (node (node (lf 53330676293657) (lf 123159530176596) (lf 53330676293657) (lf 53330676293657)) (lf 5704884293) (lf 130857723322538) (lf 3424597))) (node (node (node (lf 1368199) (lf 11543085063) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 5704933395) (lf 811091)) (node (node (lf 1220629) (lf 16644276252) (lf 1220629) (lf 1220629)) (lf 1515669) (lf 68725987057741) (lf 9482770506746634698944)) (node (node (lf 120409073868947) (lf 13087801408) (lf 120409073868947) (lf 120409073868947)) (lf 35738356211759) (lf 9445746396616225063072) (lf 3244331)) (node (node (lf 1335331) (lf 131956428636256) (lf 1335331) (lf 1335331)) (lf 963883583311200390) (lf 68726792233005) (lf 3375457))) (node (node (node (lf 24740957921293) (lf 15033171975) (lf 24740957921293) (lf 24740957921293)) (lf 15906250925) (lf 118761551593620) (lf 8523849851)) (node (node (lf 14295474325) (lf 131952670539816) (lf 14295474325) (lf 14295474325)) (lf 16711622839) (lf 139103322218701) (lf 3547567)) (node (node (lf 2214846491) (lf 15033172035) (lf 2214846491) (lf 2214846491)) (lf 106115691372703) (lf 15839568068) (lf 3359035)) (node (node (lf 10773096719422698307588) (lf 16913465468) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1695949) (lf 130307497500845) (lf 3424615))) (node (node (node (lf 1302663) (lf 94568200896536) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 123709622509721) (lf 140754468831452)) (node (node (lf 7895918115861830975622) (lf 131952938975276) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11585104751532957909018) (lf 105784551419033653416149022) (lf 3211543)) (node (node (lf 14966579351) (lf 14362992726) (lf 14966579351) (lf 14966579351)) (lf 175926222913568) (lf 62129454243881) (lf 3408201)) (node (lf 100617059360931) (lf 14832771277) (lf 110621361578709332567638062) (lf 3482023)))) (node (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (lf 101166412513416) (lf 53331750395921) (lf 132507192107185)) (node (node (lf 7674638256168252833928) (lf 102265050841116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 14832853147) (lf 141304358904001)) (node (node (lf 7969822190145161576584) (lf 12482895930) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953428125) (lf 123710025212113) (lf 3309861)) (node (node (lf 123705863954589) (lf 16644735060) (lf 123705863954589) (lf 123705863954589)) (lf 6778560517) (lf 68726792478821) (lf 3359063))) (node (node (node (lf 22541666164741) (lf 12482723847) (lf 22541666164741) (lf 22541666164741)) (lf 59926672416811) (lf 1744981) (lf 2089209)) (node (node (lf 15944596496389) (lf 100066832859176) (lf 15944596496389) (lf 15944596496389)) (lf 30239992635415) (lf 51132995575837) (lf 3260675)) (node (node (lf 18143888236565) (lf 117660629778496) (lf 18143888236565) (lf 18143888236565)) (lf 69823350956063) (lf 7181492323) (lf 3391789)) (node (node (lf 3422871587) (lf 126459138850916) (lf 3422871587) (lf 3422871587)) (lf 5436399625) (lf 132507057873069) (lf 3490145))) (node (node (node (lf 9887797112474236461060) (lf 15435874311) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449485359) (lf 52232641470487) (lf 8523833451)) (node (node (lf 30238650343447) (lf 100067101294636) (lf 30238650343447) (lf 30238650343447)) (lf 12953526441) (lf 9298167940976811278492) (lf 3195149)) (node (node (lf 2080595991) (lf 15435874371) (lf 2080595991) (lf 2080595991)) (lf 140200551866543) (lf 61029808365607) (lf 3350935)) (node (lf 30239724216359) (lf 1925327) (lf 9298226494919463764140) (lf 3359083))) (node (node (node (lf 927837191354318982) (lf 10201096216) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622121) (lf 136903762026649) (lf 1720444884832075838)) (node (node (lf 13745439023113) (lf 102266795671606) (lf 13745439023113) (lf 13745439023113)) (lf 12819325099) (lf 123710025195679) (lf 3375385)) (node (node (lf 35736342749213) (lf 15302516836) (lf 35736342749213) (lf 35736342749213)) (lf 12953526449) (lf 7047258153) (lf 3539273)) (node (lf 22542605918217) (lf 13758931085) (lf 132507192058031) (lf 3391859)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506559) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 32438747504683) (lf 62128917192721) (lf 1153054011731837104)) (node (node (lf 5570207763) (lf 10469629980) (lf 5570207763) (lf 5570207763)) (lf 132503030800529) (lf 68725987057755) (lf 141304224751809)) (node (node (lf 32437539397651) (lf 123157785346106) (lf 32437539397651) (lf 32437539397651)) (lf 2072733) (lf 123709890961617) (lf 3326247)) (node (node (lf 106113677893785) (lf 125358687682646) (lf 106113677893785) (lf 106113677893785)) (lf 55531042021381) (lf 62129722662989) (lf 3490135))) (node (node (node (lf 1677860873) (lf 1105987) (lf 1677860873) (lf 1677860873)) (lf 59926672416805) (lf 1531270608053633044) (lf 2089191)) (node (node (lf 10182728842672787832836) (lf 13087604776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1396146124410372118) (lf 123709890978005) (lf 3350935)) (node (node (lf 51129237020685) (lf 131954281152576) (lf 51129237020685) (lf 51129237020685)) (lf 69823216705583) (lf 59930162274341) (lf 3178801)) (node (node (lf 11409866915) (lf 139653278580836) (lf 11409866915) (lf 11409866915)) (lf 1477237857080344584) (lf 139104396091621) (lf 3375461))) (node (node (node (lf 647185) (lf 2031623) (lf 647185) (lf 647185)) (lf 7449600047) (lf 1540278906820018198) (lf 8255135803)) (node (node (lf 47832447049751) (lf 13087637548) (lf 47832447049751) (lf 47832447049751)) (lf 16711622825) (lf 53332690034775) (lf 3260687)) (node (node (lf 6375596055) (lf 2031811) (lf 6375596055) (lf 6375596055)) (lf 9371806279240076607646) (lf 13208337187768711561254) (lf 3473729)) (node (lf 56628540203047) (lf 6241787981) (lf 69826572574827) (lf 3244399))) (node (node (node (lf 3288473609) (lf 116558433779736) (lf 3288473609) (lf 3288473609)) (lf 62125695672361) (lf 1117012018962530456) (lf 17114718399)) (node (node (lf 1261025489527685140) (lf 13893025846) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1581243) (lf 9371954918371161129118) (lf 3490073)) (node (node (lf 18143888220177) (lf 16107823216) (lf 18143888220177) (lf 18143888220177)) (lf 9445602264933327044768) (lf 7315742763) (lf 3293515)) (node (lf 57727112241161) (lf 647239) (lf 9372022478413690945710) (lf 3252619))))) (node (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (lf 10920940888539839889416) (lf 1827023) (lf 13577312605488510992464)) (node (node (lf 82209907429036952849055752) (lf 131951596797976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446953) (lf 6241869907) (lf 141304359002353)) (node (node (lf 119307280507017) (lf 126456051843126) (lf 119307280507017) (lf 119307280507017)) (lf 1532061) (lf 53332555735073) (lf 3326235)) (node (node (lf 53330676293661) (lf 17046683727) (lf 53330676293661) (lf 53330676293661)) (lf 1614019) (lf 16040960235) (lf 3277139))) (node (node (node (lf 581639) (lf 10470088732) (lf 581639) (lf 581639)) (lf 10994736881380318601250) (lf 1080978823360118928) (lf 1007715)) (node (node (lf 10403094675) (lf 125354795368476) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 53332555767885) (lf 141303956119745)) (node (node (lf 120407194837147) (lf 138550948364346) (lf 120407194837147) (lf 120407194837147)) (lf 35738356244527) (lf 9445746397716005191840) (lf 3506473)) (node (node (lf 123708011454617) (lf 139652339056726) (lf 123708011454617) (lf 123708011454617)) (lf 1630279) (lf 68726792429645) (lf 3277151))) (node (node (node (lf 83572548509830) (lf 14228185172) (lf 83572548509830) (lf 83572548509830)) (lf 11068532859376786292748) (lf 121510330671253) (lf 1761463)) (node (node (lf 10537345173) (lf 123156577386536) (lf 10537345173) (lf 10537345173)) (lf 12953526455) (lf 123709890928845) (lf 3482023)) (node (node (lf 121506572230805) (lf 14228676692) (lf 121506572230805) (lf 121506572230805)) (lf 106115691405471) (lf 13134568226422339960868) (lf 3473719)) (node (node (lf 55528357437477) (lf 16644964464) (lf 55528357437477) (lf 55528357437477)) (lf 876623) (lf 132507057627309) (lf 3539301))) (node (node (node (lf 1302673) (lf 17046757502) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 136903762043093) (lf 1711436586065690716)) (node (node (lf 118207768879251) (lf 123156845821996) (lf 118207768879251) (lf 118207768879251)) (lf 136901614182553) (lf 69825364451415) (lf 3490065)) (node (node (lf 14966595743) (lf 14227767375) (lf 14966595743) (lf 14966595743)) (lf 175926223028256) (lf 7047274597) (lf 3227975)) (node (lf 127004935774371) (lf 7315496973) (lf 69826438324327) (lf 3408241)))) (node (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (lf 828759099802173576) (lf 7583965261) (lf 13577312604388730732592)) (node (node (lf 11879587985) (lf 92369446043676) (lf 11879587985) (lf 11879587985)) (lf 132503030849705) (lf 6107586587) (lf 141304358969569)) (node (node (lf 6789122479188201341064) (lf 139650191573046) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1581229) (lf 1585320401457250336) (lf 3178785)) (node (node (lf 53330676293649) (lf 125358553464916) (lf 53330676293649) (lf 53330676293649)) (lf 6778626117) (lf 1941613) (lf 3473749))) (node (node (node (lf 1630343) (lf 11543830572) (lf 1630343) (lf 1630343)) (lf 837765199746654370) (lf 6107619411) (lf 811059)) (node (node (lf 15944596496403) (lf 138548935098396) (lf 15944596496403) (lf 15944596496403)) (lf 1507476) (lf 53332555702301) (lf 3195139)) (node (node (lf 837756402579759250) (lf 12885549120) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356211743) (lf 6913040483) (lf 3309867)) (node (node (lf 2617548835) (lf 16644833376) (lf 2617548835) (lf 2617548835)) (lf 1035941177349128326) (lf 110016382146554406048989228) (lf 3408225))) (node (node (node (lf 42333143965709) (lf 15033491552) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 120960574849172) (lf 8389615723)) (node (node (lf 1237015) (lf 16644374568) (lf 1237015) (lf 1237015)) (lf 106115288719529) (lf 139103322218653) (lf 3293449)) (node (node (lf 2214846487) (lf 15033983072) (lf 2214846487) (lf 2214846487)) (lf 140200686117047) (lf 1876164) (lf 3391803)) (node (node (lf 1368103) (lf 17047683198) (lf 1368103) (lf 1368103)) (lf 1794253) (lf 139104127393965) (lf 3457383))) (node (node (node (lf 1433735) (lf 100065759117336) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 136903762043033) (lf 2089087)) (node (node (lf 7896026205551422750854) (lf 16644407340) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11585104751532957843482) (lf 105785658228184424664121374) (lf 3227927)) (node (node (lf 8191210140627843104918) (lf 15033172047) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953575601) (lf 7047274537) (lf 3424585)) (node (lf 8486322024707362447494) (lf 15906513101) (lf 132507192090855) (lf 3506545)))) (node (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (lf 828759099802173576) (lf 7584096337) (lf 141303419347121)) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 122060556427418) (lf 141304358772929)) (node (node (lf 7969822190145161560200) (lf 13893058618) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16980123805) (lf 123710025212065) (lf 3211559)) (node (node (lf 106113677910169) (lf 138552693194836) (lf 106113677910169) (lf 106113677910169)) (lf 55531042086981) (lf 59930565189677) (lf 3408215))) (node (node (node (lf 1677795333) (lf 12483354682) (lf 1677795333) (lf 1677795333)) (lf 24741897609229) (lf 46734814781461) (lf 2040039)) (node (node (lf 46731190542357) (lf 102265856147496) (lf 46731190542357) (lf 46731190542357)) (lf 34638307581975) (lf 68725718556701) (lf 3285391)) (node (node (lf 51129237069845) (lf 123158187999296) (lf 51129237069845) (lf 51129237069845)) (lf 34638576148527) (lf 6913024035) (lf 3457325)) (node (node (lf 6644097059) (lf 131956697071716) (lf 6644097059) (lf 6644097059)) (lf 5436383241) (lf 139104127639781) (lf 3514795))) (node (node (node (lf 9887797121270329483268) (lf 15436144742) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468971) (lf 52232641372183) (lf 8523833435)) (node (node (lf 47830836387863) (lf 102266124582956) (lf 47830836387863) (lf 47830836387863)) (lf 12953526425) (lf 9298154428528259072156) (lf 3162383)) (node (node (lf 4228112411) (lf 16107044931) (lf 4228112411) (lf 4228112411)) (lf 140200551866527) (lf 61029808136231) (lf 3375425)) (node (lf 56628003282983) (lf 1925315) (lf 9298240007367613317292) (lf 3539307))) (node (node (node (lf 1187857) (lf 13087473688) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 136904298930329) (lf 1720444884831944766)) (node (node (lf 18143619768329) (lf 105565330604086) (lf 18143619768329) (lf 18143619768329)) (lf 12819325083) (lf 140202833862871) (lf 3408153)) (node (node (lf 35736342749209) (lf 15435874383) (lf 35736342749209) (lf 35736342749209)) (lf 12953526433) (lf 7584161833) (lf 3195211)) (node (lf 57727112241189) (lf 15906611405) (lf 140203907735727) (lf 3424627)))) (node (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 32438613270563) (lf 101553901350691461298487312) (lf 1085498367919390896)) (node (node (lf 1812127763) (lf 13892812828) (lf 1812127763) (lf 1812127763)) (lf 132504104607889) (lf 53332555816989) (lf 141304224686305)) (node (node (lf 50031738724379) (lf 125356808634426) (lf 50031738724379) (lf 50031738724379)) (lf 16979959965) (lf 123709890961569) (lf 3375401)) (node (node (lf 123705863938201) (lf 126458199326806) (lf 123705863938201) (lf 123705863938201)) (lf 97926681115943859833552900) (lf 62129722662957) (lf 3539287))) (node (node (node (lf 2751602697) (lf 1597575) (lf 2751602697) (lf 2751602697)) (lf 59926672416781) (lf 12544200348022960848916) (lf 2089175)) (node (node (lf 10268876947) (lf 11274936360) (lf 10268876947) (lf 10268876947)) (lf 1396149973036613654) (lf 139103322218715) (lf 3391749)) (node (node (lf 10478164982626875818004) (lf 16644571200) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 69823216705567) (lf 13134568226422340206660) (lf 3211569)) (node (node (lf 24741763391523) (lf 131956831289446) (lf 24741763391523) (lf 24741763391523)) (lf 1477237857751449608) (lf 132507057823949) (lf 3391845))) (node (node (node (lf 647199) (lf 2031751) (lf 647199) (lf 647199)) (lf 91277957943850287122169894) (lf 1540282755446259734) (lf 2072701)) (node (node (lf 84022336846697872777953286) (lf 11543371820) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16711622809) (lf 69825498701915) (lf 3293455)) (node (node (lf 6375858207) (lf 16912449603) (lf 6375858207) (lf 6375858207)) (lf 1581121) (lf 13208364209916567142438) (lf 3506497)) (node (lf 88858040197222780681601030) (lf 5436448781) (lf 62129856929839) (lf 3285391))) (node (node (node (lf 5435957257) (lf 117657945423896) (lf 5435957257) (lf 5435957257)) (lf 35737416605713) (lf 1117015867454570648) (lf 17114587327)) (node (node (lf 1261021641035644936) (lf 116560447045686) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12953542829) (lf 9371954918370892693662) (lf 3522841)) (node (node (lf 35736342732825) (lf 2031695) (lf 35736342732825) (lf 35736342732825)) (lf 565315) (lf 7449960547) (lf 3342667)) (node (lf 26940786647049) (lf 778319) (lf 1974385) (lf 3449251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x274e24f84dd0a15 0x275622d86310575 0x275e06e84e3065e 0x178e0ee85e30ab5) (w 0x156c4ecc62f0571 0xe4421c49db83b2 0x1cf24eec91f1232 0x18c14586d71002)) (q (w 0x277e32986628e7b 0x1aee00086bd0d75 0x2786211829d0c45 0x19b24f1c58f0a95) (w 0x1ff43bc49e58992 0x279e00083cb0d62 0x1e2a4f4c5bd0a95 0x1b343b049eb9012))) (q (q (w 0x27b63f687c28ec3 0x4358c6b30d61 0x1abc40186d88d67 0x46c4f7c00100c6) (w 0x50c09f8051023a 0x27ce3ff875a93e3 0x1d024fac2cb055d 0x27e63ab89f7902a)) (q (w 0x9e40ec83630572 0x1f2640a87c893f7 0x11410c49fd8f7a 0x280606582ae93ff) (w 0x31c1574a038596 0x281e4048806940b 0x282e3328a098eb2 0x28241b34a0d86ce)))) (q (q (q (w 0x28360c68a0c941f 0xd9a364c6c90f21 0x17042a54a11831a 0x198c11a83649427) (w 0x163c3334a1585d6 0x2866258850a942f 0x1b8603186bd0dc1 0x126433447698ed2)) (q (w 0x10a425b843a9437 0x287e3f98632943b 0x112a510c4b70cc9 0x20544024a238182) (w 0x18cc33287f3144b 0x28a640486f6944f 0x1822515c8150ead 0x1ffc3cc4a2d93c6))) (q (q (w 0x1d12518c819145f 0x28ce40c87458ffe 0x206251ac4e10a15 0x204a51bc7cd0ffe) (w 0x61c2854a39902a 0x1b343a54a3b8956 0x1f363ff87cc8e97 0xdac409ca2b1025)) (q (w 0x28f640986749457 0x19cc51fca390fc9 0x281c3f34a418c12 0x291640487ae9487) (w 0x29262858a47900e 0x1d7c3dac7b70f69 0x2936504836c9497 0x11c4527c4c90895))))) (q (q (q (q (w 0x294e265844a94a3 0x1d5c1b34a5588e2 0xd9c4fc82ba94af 0x296e16682ae94b3) (w 0x1b6452ec8030eed 0x1bd252fc0630796 0x3f43a0c741102a 0x298e19d867694c3)) (q (w 0x1eb2532c9f70e3d 0x29a63398a679472 0x192a4fdc32513f5 0x28f41b24a6b85ba) (w 0x29b614d8622947b 0x29be16f82db119d 0x26344cc868f1329 0x29ce065811294e3))) (q (q (w 0x1d23e0c7ff0f81 0x192a53ac84712d2 0x1a6c3254a778d3a 0x29ee214863294f3) (w 0x125a4a3c9470019 0x200c3954a7d89ea 0xa4c16a820e8e57 0x1444522878a94ff)) (q (w 0x2ae06280aa948b 0x1c0239ac8090e69 0x2a0637687019006 0x1ec2541c4290879) (w 0x20243df46c58d8a 0x151c543c7e7150b 0xa3403a4a898c1e 0x20343f687369517)))) (q (q (q (w 0x1c36366870c8e6f 0x1d2546c34b0589 0x203a130c26102ca 0x7941624a8f8f6e) (w 0x2a360f48a8c9523 0x2a4e3e187ed0f1d 0x14421a3c34700e9 0x11dc08a4a958f5e)) (q (w 0xa4c10c4a97834e 0x2a6e3f6880c9533 0x1cde12587370cc5 0x199254ec6290cc9) (w 0x27f42ae4a9f8ca6 0x19342d486629543 0x2a9616d8a009547 0x19b2553c47714f1))) (q (q (w 0x862554c3f307e2 0x59c0d54aab852a 0x19b20d5c5230a5a 0x2abe2c78aad8932) (w 0x152a384c8090e11 0xa6c10c4ab18b96 0xd441a980749567 0x2ade51c8804956b)) (q (w 0x1b0454a4ab98cee 0x2aee06682ae952b 0xd1a55ec4e10ced 0x1af43bf4345868a) (w 0x324268844a868f 0x1af619d894289a3 0x2afe49c85bd1279 0x2b061aa835700e9)))))) (q (q (q (q (q (w 0x1b06360878b0879 0x2b0e151832505d9 0x183a562c7770795 0x17843034ac7950e) (w 0x2b2e31586649593 0x1e32566c33b0575 0x2b3e405878d8ffe 0x85e1358263042d)) (q (w 0xbaa568c62b0ced 0x1fc1dd4ad38cb2 0x10a422d407f877a 0x1f403d836a95ab) (w 0x2b5e326866280f7 0x1aba56cc41d0c1d 0x76c4f74adb9006 0xaec15c80db03ba))) (q (q (w 0x1784270867895bb 0x23c131807495bf 0xa7c148807495c3 0xa3e14780748523) (w 0x1d3214fc9f71009 0xcc41b24a25944a 0x17c42d9861a95c7 0x2b9e1d0844895cb)) (q (w 0x68c14c82e106f9 0x29c24a813095d3 0x1e5640a8794814f 0x2bae264847108a1) (w 0x2bb60c68a4d0cc5 0x2bbe0ec856f040d 0x80a51ec62b1479 0x198a578c56903b2)))) (q (q (q (w 0x201c579c5410c4e 0x2adc33247bf8f7e 0x2bde504836495eb 0x2be632983250cc6) (w 0x1a414b835d06f9 0x2ae655c8662852f 0x2be257dc6530676 0xae257ec2810b46)) (q (w 0x189c2a04aff83b2 0x27cc37c4b018cce 0x3f4582c3631607 0x2c263db86fc960f) (w 0x1dea585c54b1379 0x1e8c35bc3cb0d6e 0x1e8e0e2820a8ef7 0x1892082c105041d))) (q (q (w 0x1040814b0d8536 0x1102588c181161f 0xe445414b138722 0x150c316843c962b) (w 0x2c662558b12962f 0x151a58dc18d01f9 0x1fca58ec3910ae2 0x10f453d8789102a)) (q (w 0x14fa3f9c52f0852 0x2a143904a7b8a5e 0x1e2e514878a963f 0xf2a514c17f06cd) (w 0x105c28847798ef2 0x27ce4f987229643 0x2c961058b2386d6 0x76457f8a650411))))) (q (q (q (q (w 0x2c42593c2a3064a 0xfd42a84b29816e 0x1c8e3ff87228aa3 0x27ea595c9f30415) (w 0x2cb64e289fb8546 0x243a363c6c70e49 0x1d1457f4725965a 0xc8c1be4b2d8eb6)) (q (w 0x2cc62978558965f 0x1b640314b338752 0x1b3636686fe8db3 0x198a37cc7ff0df1) (w 0x2a3c37e46ff8b36 0x1f0e54d87c28dfb 0x11142a74a9b8cc2 0x2cde0c08510966b))) (q (q (w 0x157259cc7c30a7d 0x36415d4b3b8752 0x198c521860e967b 0x2d06567843a967f) (w 0xe4453d4b438cce 0x35406889ee94f7 0x2d1e314843a968b 0xa8c1b189f91679)) (q (w 0x12a421d4b49864a 0x14d429b89e69697 0x10f4549853e969b 0x15025a7c4290722) (w 0x18ac31786670f86 0x2d2c567866496a3 0x2d5620c83be96a7 0x1c925abc4c3092d)))) (q (q (q (w 0x1efa392c6370c76 0x2c7c2a047bf9012 0x2d66297856915e2 0x2d6e0808b0306d9) (w 0x2d7659e89f906cd 0x19923bfc77f0795 0x2d863298b5f8962 0x192a5b1c76106cd)) (q (w 0x1f244024b658d32 0x2da63a0810096cf 0x4260448109008d 0x201e20b8a95100d) (w 0x19b2546c2cf1519 0x1b143cc4a958b86 0x1daa3ccc50b0d8b 0xeec22c8b6b8f2a))) (q (q (w 0x2dbe06880fe96db 0x1d925b8c0d901fd 0x193433b47658ffa 0x10bc26e845896e7) (w 0x20de41b807496eb 0x134e26c83cf09a5 0x26da26cc4170c1d 0x11725bbc5a90b46)) (q (w 0x18a421c4b798852 0x19a25bec66516f7 0x188a3c8c791151e 0x2a2a547c4090806) (w 0xd2c03a4a8b8532 0x10a421d434d869a 0x18b421b854296ff 0x2e061c5854c886f))))))) (q (q (q (q (q (q (w 0x246a26bc13309ad 0x2e0e48e892909c2 0xae236ec7df0db9 0x19343324b85839e) (w 0x101c201852a970f 0x1a4033835c9713 0x1b5c400870e9717 0x64603181910e1f)) (q (w 0x2e3628483b108b1 0x10e2387c70f00c5 0x139c52f4b8f886e 0xfdc3104b9189d6) (w 0x245c41b4b9387da 0x2e560758462906f 0x1cc25a0cb410cc9 0xd1e11283cb068e))) (q (q (w 0x17ac3bb88030fb5 0x1ac438147778796 0x287a358c1230002 0x23c1304703902a) (w 0x1d3640a874c84c3 0x81a3a9c7630ea5 0xe441de4a1f83b2 0x1abe3578000972f)) (q (w 0x1e925ccc0d91235 0x297627683cb14ba 0x2b6e0008adb0dd9 0x116a36ec6dd00c5) (w 0x19925cdc42901b2 0x14bc2ad4b9d968e 0x29a5d0c5e1173f 0xa408440a7828e)))) (q (q (q (w 0x12e014804a8213 0x17f20a3c389075d 0xe241d643af8812 0xeb620384fe8713) (w 0x17ea27fc4070a01 0xe1c1d245018812 0x13f620384fc874b 0x7ba2fcc4090bf1)) (q (w 0xac07741ef805a 0x3b601580ec81df 0x109a212c4030849 0xa402344278806) (w 0x1260148048808f 0x2b821d1c3870745 0x8c07045fb8812 0x38e01180e281c3))) (q (q (w 0xeaa20fc3fb083d 0x8402143ab804e 0xe7e1bf839e8087 0x13b2277c3ff09dd) (w 0xffc27844ed87fe 0x17ae20085ea89e3 0x14e22f6c4010bd9 0xe0c2194539870a)) (q (w 0x78601281e08867 0x77a06fc02301bd 0xb9454b41df804a 0x2a5e1518acc8bfb) (w 0x2d32566c68715c9 0x10043bb4ae1870a 0xa5e03382968eef 0x1c92572c0231689))))) (q (q (q (q (w 0x1ad400047258c6a 0x635c80008d6b 0x7235cc6bf0039 0x1b2c00e46bf8d86) (w 0x1b0e36d8062803b 0x18a365c6d700c5 0x1b9c04340638dbe 0x1b6e37280868daf)) (q (w 0x28a043c6e3010d 0x1c4c0dd40a38dd2 0x6ee38881ba8dbf 0xf2a12fc73b04bd) (w 0x1e0c1f443cb8efa 0xfa63c083e88dc7 0x1242219c7870865 0x1eec29c44918f42))) (q (q (w 0x1b963eb85848a73 0x18ca2c2c7d50b09 0x1fdc31946e78fea 0x1c463fd86328dd3) (w 0x6ea319c7f90c65 0x205412f41bb902a 0x124640a849084bf 0x1dc22c2c8150b09)) (q (w 0x1fb43e747138fda 0x1dc63f687ea8e77 0xfa236dc7ed0db5 0x1edc3b943e98fda) (w 0x1df63db879c8ee7 0x1b8a36bc7b70dad 0x20243a746e38f6e 0x1ae640486b88e9f)))) (q (q (q (w 0x1b9a36fc8090dbd 0x1ffc3b746e79012 0x1afe3ff86be8edf 0x1ce2374c7ff0dd1) (w 0x1d8c39447398ec6 0x763b1801c8e53 0x1b2a051c7630145 0x200c36a46cb9002)) (q (w 0x1bae40186ea8dab 0x2b12357c8030d5d 0x1ff43b347639006 0x1bbe3fe86ee8ecf) (w 0x1ad238cc7fd0e31 0x1ea436746b58fbe 0x63d480008d9f 0xf2a031c7a900c5))) (q (q (w 0x1d5436843cb8f52 0x1bce3aa86f28da3 0x1c72383c7550e0d 0x1d54398471d8eaa) (w 0xe1e1c3800c8e63 0x321ebc3d70019 0x22f4006475591ba 0x1e0e4b2800c8f03)) (q (w 0x323c3c9530019 0x252c006479d9136 0x1ea6496800c8f43 0x323dbc95d0019) (w 0x258400647bb90ee 0x1f564a7800c8f9f 0xf6a006c9590019 0x2c1ed40098012)))))) (q (q (q (q (q (w 0xf6e41f83da8017 0xeae1fe83810755 0xe220a3c405028d 0x210c1ed4389880a) (w 0x1016417875487b7 0x1e0a3aac82b0f01 0x214c3c3478190ce 0x1e1e413879c8f07)) (q (w 0x251a3cec84b0f41 0x20ec3d447a1908e 0x1ede42f87b68f53 0x1f3a3ddc8230f75) (w 0x213c3ea47cf90c6 0x3642d800c8fab 0x2dca3ebc0090f51 0x14cc38147df89c2))) (q (q (w 0x1dfc35b84330d76 0x29f23f5c4df09c2 0x51a095c12b097a 0x297a3f6c4630c86) (w 0x27ba2c9c2770b26 0x1fd64a6896f109a 0x2a60b480a901dd 0x5a645f88bb13dd)) (q (w 0x1fde2588187027d 0x1fe615181d50571 0x1b5a3fdc1c70415 0x22123fec04d0832) (w 0x1be458747ff8c6e 0x18e446248018eb6 0x20261f983a29007 0x22a240ac54f0a96)))) (q (q (q (w 0x18e44cf48278c6e 0xa04307483f8c6e 0xff43b483aa9087 0x7440df82068ed3) (w 0x183c39187e8908f 0x21de13e860e909f 0x110244dc313124d 0x1d0454b48bd8726)) (q (w 0xc4c4e648dd81fe 0x2b924a3c93f125b 0x8744f7494b83a2 0x254e1898872929f) (w 0x256600580090f6d 0x250a3fcc3370ff1 0x10446e495d8c6a 0x252e0ea894a92c3))) (q (q (w 0xe4c01c81c50d71 0x110235cc0bb00a2 0x243c34965876e 0x20045144a7d8016) (w 0xd1a400c0b702fe 0x192a562c1d1023e 0x9e41b24b4585b2 0x43978224969b)) (q (w 0x2e5e2ba8b969747 0x1bea209c41314bd 0x1f842f546fb8e26 0x2c725d2c58100c6) (w 0x30c3db4ba78b3e 0x24c400587d68187 0x2ea618e88968faf 0x1e0a5d5c42d0875))))) (q (q (q (q (w 0x1341254bad8012 0x14dc0dd4baf84f6 0x15dc1054bb1843e 0x139452f4bb38082) (w 0x48c1794bb589be 0x1b743978705044a 0x3644b0472f80c6 0x2ede31c89a492c3)) (q (w 0xc444574bb989c2 0x15d41c88b169777 0x2efe297855c977b 0x1dbc3f44bc183b2) (w 0x2f162f086749787 0x2f1e3b884170c19 0x2f2620c840d1769 0x2f125e5c63b10dd))) (q (q (w 0x196419583651026 0x126c253877e979b 0x2f461c88542979f 0x2a225e9c2630bf1) (w 0x2a2613e859f082e 0x2f563398a3108b1 0x2f125ebcabd1201 0x71c4724bd98cb2)) (q (w 0x196455e4bdb933a 0x2f7e5158bd897bb 0x2f8605b84ab0875 0x18223f7c7b50fdd) (w 0x18ec47b4a87950e 0x2f963ca86f497c7 0x2f9e0c6817f1149 0x17e2076c0a501d9)))) (q (q (q (w 0x71c2a04be98b0e 0x19641958abc97d7 0x1bdc4f58b1297db 0x2fc63e3854297df) (w 0x2ca25f9ca850ed9 0x2fbe05b84ab17de 0x1b0a5fac1f306d9 0x1aca5fbc333066a)) (q (w 0x18ec4874bf981a6 0x325fec63517f7 0x23525ffc0090016 0xcac5144c018c76) (w 0x301631d88fe9807 0x125a603ca3f0c11 0x22b2604c11909b6 0x17845204c0b863a))) (q (q (w 0xcac4004a418ada 0x303619f86769003 0x16462ee85910c11 0x303e215849b0875) (w 0xaba608c5e10ce5 0x18ec4e64c13815a 0x305e1958bd8982b 0x22ca60cc31d111d)) (q (w 0x206260dc2810636 0x179433a4c1d8dd2 0x1c0a60fc659067a 0x30860e08533086e) (w 0x308e32c84e51819 0x30961c183850e05 0x309e20083ff0ce5 0x30a60a881530ced)))))))) (q (q (q (q (q (q (q (w 0x303632c815d1819 0x124256dcadb01c5 0x30ae215849b09be 0xc9e13a832706c9) (w 0x30b60bb832906cd 0x1d8c21d83e10879 0xfec1ff850e87c3 0xc6c18e8890985f)) (q (w 0xfec200860c9863 0x2ea61898ba89867 0x8601180210201 0x2d3261ac49b0a15) (w 0x177c3bc4c378656 0x177e35786b30db2 0x4610180110411 0x150261cc18706cd))) (q (q (w 0xd0436c4c3b8382 0x2c5d64c3d8686 0x2eb64db89750b86 0x17245ffc97d17fd) (w 0x173c5ff4c3f8b7a 0x9ec10545c58b8a 0x2eb661f8bac8b9f 0x1f3a5ffc5bd0cd9)) (q (w 0x30fe4c2800b0012 0x892620c3390575 0x6bc1044c438b02 0x7241054c458416) (w 0xc644574c47806a 0x252c15d4c4991e2 0x7441014c4b8572 0xd43d14c4d837e)))) (q (q (q (w 0x313e62686b30f47 0x297a628c79508b9 0x314e4b9895110a2 0x30ea62ac31911c5) (w 0xcec15c4c3b8a66 0x316615481d118af 0x316e1c1837f0871 0x224262ec15505d9)) (q (w 0x12ea62fc311061e 0x177433a44bb8ef6 0x5e406a81008ef7 0x229418c88e698c3) (w 0x22ac18c88ec98c7 0xa140c4836c98cb 0x21944b18a5e98cf 0x31ae215843898d3))) (q (q (w 0xf2e2d783cb0fb1 0x2bfa2d7c33b0ce9 0x2b422047d98546 0x9d4199836498db) (w 0x31c62cc88d698df 0x9e4639c18d06d9 0x168c18788d698eb 0x1de429986b298ef)) (q (w 0x31ee18c88d898f3 0x310263ec62d0ab9 0x14fa620c2a301aa 0x9543bb4c7f8a62) (w 0x5360a682ec9903 0x80a641c6531441 0x1b9a642c25b04aa 0x2a7a643c2ab085a))))) (q (q (q (q (w 0x14cc3734a9f940e 0x1f6c2f54c898552 0x322e2a588828fb7 0x536194814d06cd) (w 0x32360a7815d0a15 0x2dca647c31110d1 0x14c45f54c9189b6 0x32561c5854e9927)) (q (w 0x9e45764c97887a 0x202c3c6843895db 0x202c3c684409933 0x30ae08f8c2a9937) (w 0xce619c83370d85 0xcec57f8a3317b1 0x12a45064c9d8546 0xf043b7880a941b))) (q (q (w 0x327e25484170cc2 0xa8c5ee8a331679 0xe4464f4ca18676 0x327e2cd85730082) (w 0x328e08d8173027d 0xff46198bc3077d 0x326c3304c3387f6 0x29a65348508994b)) (q (w 0x2cfa653c77d0e91 0x1992654c5a304fa 0x32ae21584a11932 0x32b605b817f161d) (w 0x15f409187070efd 0x27c657c2eb05da 0x18b421c4cb185da 0xe442ba8cb38a7e)))) (q (q (q (w 0x32de3c580fe996b 0x16a45f54cb9887a 0x192c31c847a97d7 0x71413d8ae49977) (w 0x2bbc42382bd0412 0x32f6020856f03b2 0x2dc25b8c9b1905 0x30840e486ba9937)) (q (w 0x18c421684370efe 0x32ac21c85a70b2a 0xe442ba8b13196a 0x202c3e0878d100a) (w 0x296a610c4a90cca 0x181a65fc103015a 0x19ca660c6631486 0x20343314cc389c2))) (q (q (w 0x2fac2d48cc593da 0x33262ec8558998f 0x15bc1d48b810779 0x332e37c87b09703) (w 0x333656b8a430c11 0x19cc667ca3f0c0d 0x14fc5f983c099a3 0x166c64f83910c4e)) (q (w 0x225264fc4170082 0x29343344cd38622 0x2bfc3188458949b 0x1f4c3e8874b0efa) (w 0x116266ac1d90aba 0x18bc3168aff194e 0x2d6266ac56f19aa 0xa9c3574cd7838e)))))) (q (q (q (q (q (w 0x167c5ac4cd9854a 0x27ba66dc1c704fa 0x1b0a06bc0d701a6 0x6f2274c77909d2) (w 0x1acc2744cdd845a 0x13a622e845f0862 0x337e217843113cd 0x19d2649c5971925)) (q (w 0x2d40814ce18c56 0x10842964ce3806a 0xe942244ce5898e 0x33a639d874699cf) (w 0x1b62675c0c90895 0x50c0ab80570daa 0x36407e4057827e 0x156430083ba8dab))) (q (q (w 0x1e243c787c90e26 0x14bc1d48b4f1506 0xdc4f746018722 0xa3e14e828e99db) (w 0xa7659e8ca71735 0x168c1b48a090cc5 0x1dc43ae4b9b8502 0x33be0bd8366994f)) (q (w 0x1ba44054cf1865e 0x2cae595836c99e7 0x33d606784db0fd9 0xe9267bc2dd16c9) (w 0xfc41d24aa99552 0x1c4c3d94cf98896 0x14443f7860e8f67 0x33ee16e82ae8fdf)))) (q (q (q (w 0x1f4267ec4770c95 0xea466a4cff8efa 0x340e0c080fc9a03 0x341622d8be501f9) (w 0x12ac20b81870fdd 0x341e65386088fdf 0x2b8a684c9e9123d 0x342e1438331165a)) (q (w 0x3641d48c510f11 0x23d4490887113ba 0x29e431d863708ee 0x277253cc6391236) (w 0x2b8a628c429086a 0xb4c47a4d0d850e 0x32b407e88b701b2 0x5fc54187930d9a))) (q (q (w 0xe4418e8895016e 0xb4c16f887085a7 0x3f2169c6391236 0x5fc21d878b8f16) (w 0xb4c5568a789a1f 0x1a6c31c891b0852 0x2e42169c435123e 0x156403f857b0bd2)) (q (w 0x14bc1d4853f08b2 0x1c4c3c487c90f2a 0x244253cc78f13da 0x2462169c54b05a6) (w 0xb4e34d82d313ca 0x3d4291847710e1 0xeec1de84db0816 0x1e543b9845d08b2))))) (q (q (q (q (w 0x2d3c29f87bd0f8a 0xea4214852f0722 0x34465498438955b 0xe4424c8d138a7e) (w 0x2ab62978429155a 0x341e2f08d0715c5 0x22da66bc27919ad 0x159c5564d1585ba)) (q (w 0x24a468388f4955b 0xa042b586350c76 0x16f42e5892311ae 0x163c4888aad123e) (w 0x1a6c31c891b05a6 0x172e21a881485a7 0xb4c556c6371241 0x192c1568a5085a7))) (q (q (w 0x1a6c169891908e2 0xb4c32f889a85a7 0x226e4f5879685a7 0x2946214843b08b2) (w 0x206422c86291985 0x15643e887cd0efa 0xef40fa855c9a0f 0x2a14389873b0a86)) (q (w 0x10ea0fac7970f36 0x11d46754d1793d6 0x6340c38871112a 0x3466065844a99d7) (w 0x1832304c59f0c11 0xdaa68dc4170aee 0xea42ac4a4b9496 0x183451f8ade9a3b)))) (q (q (q (w 0x23d448d85e10662 0x18d431d86391252 0x105c31b89210ad6 0xb4c48e83131222) (w 0x22540c3850c8c1b 0x163c336831f0932 0x183414088d71592 0x1dc440e87b51706)) (q (w 0x23d41988adf1036 0x24a418989110c76 0x246c31b89210c6a 0x15ac169891d0c72) (w 0x2484169891d082e 0x2abc53d431f8c6e 0x1e5c53c8a8513ba 0x10a45b68459081a))) (q (q (w 0x24a45c1891b0752 0x244c48a86350c72 0xb4c48e8435106a 0x14361c885670a76) (w 0x7d62b3852f03e9 0xc7c491850d1a11 0x183616f8b648a1b 0x248c286891908ea)) (q (w 0xafa18fcaad063e 0x18a455e450d93f2 0x1e5451c89dd88b6 0xeba51fca110eae) (w 0x98e312861b04c6 0x151253cc54907d6 0xcc451f4aaf8c5a 0x24a45c188f501b2))))))) (q (q (q (q (q (q (w 0x246c48e86350c76 0xc7c4388b6d8c72 0xc7e189891105a6 0x342659e863108b5) (w 0x15ac2ac4d1f81b2 0x17841d484590c5a 0x20743be881b0e76 0xcc448e892315be)) (q (w 0x23d4490891b1706 0x24a431d86370c72 0x104e20e841295bf 0x156220ec4c30895) (w 0x9bc1074d218c5a 0x349632b8a5e9a47 0x2b7a693c0cf0229 0x244418f86990d0a))) (q (q (w 0x247a169c2d30626 0x1f243b5431f8a96 0x34a6137821895bf 0x3492695c42908b1) (w 0x2940774d258caa 0x152696c115022e 0x277202ac6cb0da6 0x1d243a2877d1032)) (q (w 0x2f1431385588da7 0x152c2e483a293bb 0x33fc22f4d2f8a9e 0x2b5c1988a0e9a63) (w 0x163c2cd831e9a67 0x34d6518845e863f 0x2dca69bc1710229 0x3342254d359a6a)))) (q (q (q (w 0x2cce2f08b329a73 0x2cc25d0c5651741 0x2252598c5650bc2 0x1264258844b0192) (w 0x33c0188d369a77 0x34f65c684389a6f 0x1e543c68d3f8f6a 0x1994402880b101e)) (q (w 0x12a44948b830c9a 0x350648d8429123a 0x350e2b583a9077d 0x2b5a6a2c09901bd) (w 0x2d9e2cd8b3316ce 0x351e5e28a370abd 0x2cfa523ca470cd1 0x1eba6a4c59b0ae2))) (q (q (w 0x1a8c4914d179a2e 0x35365e28b831a97 0x31de1698c77124d 0x2b226a7c1811431) (w 0x4026a8c4170ad6 0x2dca6a9c3671606 0x29243324d559472 0x10a42548b529493)) (q (w 0x17942ee8a5e96a7 0x2e0c3268c109aaf 0x198a6acc6911252 0x9dc2c98a5f0c9e) (w 0xccc19a8a5e8b27 0x357639d878e9ab7 0x14ec2978c510aba 0x116431a8b8298a3))))) (q (q (q (q (w 0x114c3c487951abf 0x297a6b0c4290752 0x1e5a26ec4e309ba 0x11643308d63940e) (w 0x18d42a48b830b1e 0x249c39d855d0c4e 0x23d40ec845305a6 0x35961d4856f0c76)) (q (w 0x357e6b2879b1abd 0x358421c838b08a6 0xea42548c51123e 0x15bc31d88f503b2) (w 0x246421482d3124e 0x359623b891d08ea 0x358421c838b1abd 0x140c2548c51123e))) (q (q (w 0x76422982d3124e 0xea42b7863b11ea 0x1a9c3254c518852 0x3594628891d1abf) (w 0xef45b5845e98a3 0x45c0888031019e 0x2dac0b88a4896d7 0x2e0c326844d0716)) (q (w 0x114c16989271252 0x357c31a891d0752 0x15bc6b28c511232 0x34ec62889190196) (w 0x314448c8d5f123a 0x2dae16989271aca 0xea42298b8319a9 0x28f2628c3310cde)))) (q (q (q (w 0xcc468585e1050e 0x3356351864a947b 0x24a2685ca3d1246 0x17846a34d618c6a) (w 0x18ec68588f49a8f 0x18ec47a8c5108ee 0x2dae6b08b6b1222 0x3146142818f06d9)) (q (w 0x192a5b5cb6b1559 0x290c5644d0b88de 0x246a6b2c64d0cc2 0x21c45b58d678c72) (w 0x35066a0891896d7 0x35a63e589eb0871 0x2dae43882df16d5 0x12142bd83e50efd))) (q (q (w 0x2dcc33a8ad70cca 0x281c3ab8a390c9a 0x12743bc4d6b8eb2 0x35b6332866307ca) (w 0x35026b7c6510cc9 0x11bc23b84750c6a 0xb9c16989270c96 0x67406481109ae3)) (q (w 0xb4c18f89269ae7 0x246423a8d3a9aeb 0x248c6ba86690952 0x249c347868d123a) (w 0x2e0a69dcd7105a6 0x352a6b8c46f08ee 0x18e44908b830bc2 0x19d46b8864b0c6e)))))) (q (q (q (q (q (w 0x24a4326833116e6 0x23d416989271a76 0x2b2269dc2e70c76 0x247420b856b18ee) (w 0x192c35286a71246 0x34f26a5c6371242 0x247448c84a90852 0x11dc23a8d711236)) (q (w 0x249c4948d4b08de 0x244431a82e705a6 0x281c3b887b51a76 0x1d7c3ca8a3913d6) (w 0x22dc3ab87590eba 0x350269dc87116d6 0x249c237847708ea 0x73c1084d3d85a6))) (q (q (w 0x20343b88d4a9a83 0x248c352864a9a97 0xb9c3254d7198ee 0x12a467589189aeb) (w 0x2bd416989270932 0x248c351891d157a 0x35d431c891b063e 0x35c4488833106ce)) (q (w 0x249c326863b11ea 0x24a469e82e705a6 0x18e46a68920863f 0xcc45b9864b0c6e) (w 0x20146a58a391222 0x193469e831f15ae 0x23d416989271252 0xc7e31a82e70c76)))) (q (q (q (w 0x19445ba8d630cc9 0x14fc5f983ba99d7 0x22dc69d831e97e7 0x2f1218fc87116d6) (w 0x34ee3318b6b956e 0x301a69eca070e41 0xaf26a5cbc50bc2 0x2b9436c8d4d99b2)) (q (w 0x8240e481c1050a 0xcb43a58729040e 0x2bc3594d63865e 0x183c5e183c09ae3) (w 0x2c405c86ae9787 0x35826bbc0ff1aeb 0x299415f4d798662 0x2a1429f4d7b8412))) (q (q (w 0x301c33a4d7d902e 0x35fe06c8d66980f 0x2de2529c0cd14a5 0xafa6c0c0d90752) (w 0x279a6c1c6751466 0x142a6c2c5950382 0x1172533c67714ce 0x1b3440f4d878c62)) (q (w 0x36260c68abd0202 0x20743a5877d1a11 0x24745c18abd103e 0x23d418f80d908a6) (w 0x249c326866f0c76 0x12a42854d0985a6 0x18bc2ae4d8b831a 0x1e6c3a5873b057a))))) (q (q (q (q (w 0x33a42ae4d8d8f3e 0x18c431682bd1b1f 0xea46c6845d1b23 0x15bc6b38d9381b2) (w 0x18ec47a831f03b2 0x249c3538d589b2b 0x6046694d5985a6 0x36566ca8aac9b2f)) (q (w 0x36660ea81d113dd 0x117a6cdc7411679 0x18dc4908d9d8752 0x27dc3ca8b3d02be) (w 0x18ec47a831f01aa 0x3540a881009b3f 0x368631d88f5063e 0x24626afc2e31abd))) (q (q (w 0x225414e8a5594aa 0x5e40b98153123a 0x368407f8101015a 0xc7c06a8d9f0dea) (w 0x24420bcc63b11ea 0xc7c0bb817319a6 0x116c2758d6082e7 0x5cc08086f50f2a)) (q (w 0x5e4318831f01aa 0x34520b9c63b11ea 0x5cc6b341799b2a 0x34562f38a5e82e7) (w 0x330c0c5849d095a 0x281c40c81010cca 0x1e7c3cb8a2f0d9a 0x367e32683a908be)))) (q (q (q (w 0x2ab26d0c069008d 0x2e0c68482531b3e 0x20d448989151252 0x3640b982d3124e) (w 0xc7c48d863b11ea 0x367e31c86350a06 0x2252648ca391921 0x19940bf84991a72)) (q (w 0x249c3ab880506ce 0xafa69cc31f05a6 0xcc469c89f71a82 0x11c41378d95116e) (w 0x36416989270c9a 0x24740bc86391236 0x18ec47a831f1232 0x365445b8d5f1222))) (q (q (w 0x24a448c891d08e2 0x34e66cf863502f3 0x27ba6a0c17f1aa5 0x2c405c82a504a2) (w 0x3fc15d82bf0312 0x1d84366874b06ce 0x18dc4908d810f3e 0x245431a89290662)) (q (w 0x3640b988351226 0x34e418f863b11ea 0xc7c05b8cd282e7 0x2dfc25b8cd293df) (w 0x32dc4f782d3124e 0x3640b9891113de 0x34e418f863b11ea 0x12a454e8b4a82e7))))))))) (q (q (q (q (q (q (q (q (w 0x359a54eca0713d6 0x1f0c56b417382e6 0x246c2358d5e996f 0x34e62b28d4a99a7) (w 0x2ab631c8d591559 0x62c2838d570c15 0x18e45cc81008a0f 0x245424e84ad0a0e)) (q (w 0x18ec47a88351226 0x20443668173063e 0x1934331880d0ee2 0x201a283c2d3124e) (w 0x198c18f85071b2e 0x141e16989270c9a 0x404191817106f9 0x18e448d80d91a12))) (q (q (w 0x141c49186a50536 0x18ec47a850318c2 0x365445b82e3063e 0x193433188110d9a) (w 0x2462283c2d3124e 0x192c23880ff13de 0xc7c31d88f501b2 0x1b346ca88b705c6)) (q (w 0x249c32686631022 0x141c48e86a705a6 0x22dc283891d19a6 0x1e546c045079b2a) (w 0x18dc07f89210dea 0x246c48c80d913de 0x23d46af846b08e2 0x365445b831f0c76)))) (q (q (q (w 0x155c2b189208c17 0xe9c2ec82bd039e 0x116c22f8cc30c62 0x201e4fb87951472) (w 0x12b418a8c7114bd 0x19940c58895093a 0x1eb440281011a9e 0xd0c1a088070dea)) (q (w 0x246c5c180d91a12 0x23d441a8913122a 0x1934337831f0c76 0x182c48e82d3124e) (w 0xc566b086390a0e 0xc7c18a8b6d1221 0x1d6c6bc83648683 0x5cc31d88f50df2))) (q (q (w 0x2cf2283c3151222 0x1d5c35d89f7054a 0x24a419883651ad6 0x245405880b90c6a) (w 0x5cc18f88351226 0xb4c49383151222 0x2b452a863b11ea 0x5fc44a850701fe)) (q (w 0xc54488817316b6 0x23d418f80d90682 0x198a0b9cd670c76 0x112a18ac64f0b32) (w 0x73c10a434188ce 0x17842b58ccc8a0f 0x9bc14d892318ee 0x18dc49082d3124e))))) (q (q (q (q (w 0x22dc10c8d95116e 0x35840b980311b2a 0x1d5c6948ae28c17 0x5cc0188d95116e) (w 0x18ec47a860b1222 0xa5430e48079ac2 0x16a42cd88d71246 0x17642c7854b123e)) (q (w 0xcc44038a390cea 0x18ec47a860b1222 0x358416989270c9a 0x2b8a48dcd95116e) (w 0xafc3b081cf1a46 0x34cc33180f71022 0xcc440389f71236 0x22dc18f860b1222))) (q (q (w 0x19340b980311b2a 0x23d46b082d3124e 0x2ab449140f78c76 0x23d457189110d4a) (w 0x1d844028a390c76 0x358432686631022 0x34a4169892701ee 0x365445b81730062)) (q (w 0xc7c6bf82be8c17 0x27dc283863b11ea 0x5cc0188d95116e 0x358431d88f50662) (w 0x1a8c2c989228a0f 0x5e40bb83e50942 0x1ec1b38665123a 0x1d5c4028ae31422)))) (q (q (q (w 0x244c48a83310a0e 0xc7c31d88f5106a 0x3584326866f02e6 0x182c07b82d3124e) (w 0x168c54c88d680f7 0x1ec48886a51246 0x22dc16989270c16 0x3dc0b980311b2a)) (q (w 0x1ee6ca88b705ba 0x10e407bc6290ccd 0x11620b9ca0713d6 0xb54108417998fa) (w 0x1abc39f42d38536 0x954128855a863f 0x45c0b181128a0f 0xb44074811482c7))) (q (q (w 0x182e2528d6e8b27 0x142a39fc53118f1 0x14fa24fc49f09be 0x198a403c43d0c5a) (w 0x198241ac64f0b2a 0xfe42a848b7968e 0x99413481bc87f3 0x170c2d989588aa3)) (q (w 0x132467349139302 0x1a84536491588ca 0x189c3168bd49237 0x27be1d484e11a0e) (w 0x1df422c86290ce5 0x1f463e688190fa2 0x106c51c8b910ced 0x198c6a48805081e)))))) (q (q (q (q (q (w 0x15c460385dd0bca 0x29f252ac64d0b36 0x19345af489f913e 0x29f62588a4894db) (w 0x22e108808b0429 0x199254cc0490229 0x2ab61518aff053e 0x268a5afc18d161d)) (q (w 0x190432389cf09c2 0x2494195893e96db 0xbb25c1c3090626 0x1c1452f81230cb6) (w 0x15942ad4b998dba 0xcec1604c618a5e 0x281c5514c718546 0x9ac2c383ae98ef))) (q (q (w 0x2af263cc6250c46 0x36419d8c711466 0x24cc352899299a7 0x24dc35289ac9a0f) (w 0x1a4435289ca9a13 0x345e68b850a9a47 0x34a629785650a81 0x1a940064d598b36)) (q (w 0x169c3bf4d5f8f52 0x2f626b0c6e10b2a 0x1a944d04d678676 0x1a9c49e4d6b926a) (w 0x1a3449e4d6f8d46 0x25026bccd231286 0x27226bfc93d0d32 0x35fe6bf86a50d3a)))) (q (q (q (w 0x32de2cd8cb71ab1 0x365649c828111d1 0x365e49d828111d5 0x367e499828111c5) (w 0x1a16478868511e5 0x368e4d886991359 0x30726d2c31d1125 0x307632c8bed0546)) (q (w 0x1ec5f6832b1455 0x12dc5a04da78612 0x1e4421d4da9816e 0x33323c8c0b7096e) (w 0xcec5ee4dab8b36 0x36be182807a9b5b 0x34e6326859b1a71 0x345e0c384ab1a2d))) (q (q (w 0x19d26d8c3f30c49 0x2b5a6d9c3330bd2 0x31f422e4db58b46 0x166c6628d589b6f) (w 0x1e346098b129ab3 0x36ee06282ae9b73 0x12c4523ca470a21 0x33e42264dbd8302)) (q (w 0x36fe3e1866899f3 0x2df64f58a0716f9 0x291e2588187148d 0x37062548dbf14f5) (w 0x202c3c687c11965 0x105c6de4dc38cce 0x36469885589b7b 0x363c1604d318752))))) (q (q (q (q (w 0x37163be87c49b1f 0x10a425b80b71685 0x37263be86329b8f 0x1b7c3e54dcb88ba) (w 0x76c10f81c30aba 0x86236fc2a30a5e 0xa6c63c8423008e 0x10926e6c29b0422)) (q (w 0x187431183ef0122 0x184c63c82109b9f 0x3746046821898f3 0xebc1e88dd3884a) (w 0x375e13582109bab 0x31e663c86251baa 0x187431183ef1ba5 0x193453e4c7998f2))) (q (q (w 0x375602382149ba7 0x138455e862908b1 0x36046e285429bb3 0x376e29785670722) (w 0x37761c7839513cd 0x377e10c86170a95 0x281c6f0c9e315ad 0x379641a8d6c9bc7)) (q (w 0x2cee2b3852f1675 0x14426f3c4190a1d 0x37526f4c419031e 0x37560f2808b8116) (w 0x113a6f5ca070ccd 0x88c2c24ded874a 0x2efe2b38bbe8b0b 0x2f6263bcc77102d)))) (q (q (q (w 0x2dc58c4def956e 0x6042558a451be3 0x152c2228808948b 0x20265358cfb0a9e) (w 0x29ae2b585e113dd 0x325a1c4c02f0711 0x28c46614c978c5a 0x1f24690845c9be7)) (q (w 0x15ac1d48d218f2a 0x14bc2b385409beb 0x37e62b58d929bef 0x37ee6c981cf0115) (w 0x18dc4e28bfd0ad6 0x3c431a8639134e 0x11c432586a31396 0x15bc6c94dfd8c6a))) (q (q (w 0x44c04480489bff 0x3bc08a40498222 0x37fa700c067008a 0x234c4468dff83b2) (w 0x2ff4701c2dd05be 0x18e44d38637138a 0x37fc5fe4e058c6a 0x18dc4e28639134e)) (q (w 0x38260658cf89c0f 0x22346fe8dff11a5 0x2ff470282af0196 0x18e44d38637138a) (w 0x2c0c07e4dfd8c6a 0x32c44680d91452 0x61c19282af015a 0xc3c18289431252))))))) (q (q (q (q (q (q (w 0x18d431c89a717fa 0x31cc11f86689607 0x27c419b82ba9c0b 0x250c17e89290546) (w 0x1d6c0a1804d1c0a 0x1be44fb8709140e 0x258c07e86f50dee 0x604258898710ca)) (q (w 0x38162d18dbc92c7 0x22340d680d912c5 0x2b406280cb0f02 0x2ff458188f3055e) (w 0x37f44d98639134e 0x272a4b1c6351162 0x2d24137828118f2 0x18dc3248475111a))) (q (q (w 0x234c31c89a717fa 0x2232581c6350e4a 0x272c1408b491402 0x1c944698b0319ee) (w 0x23cc4a18929030e 0x274418d83130612 0x18e44d38bfd12c6 0x18d44588dfd1366)) (q (w 0x18dc4e28bfd1c06 0x1c9631a8639134e 0x258e32983251559 0x1d1c22e873b18f9) (w 0xeea556c2bd1b1a 0x340a581c4170ad6 0x16c42a54c7981b2 0x33ec066872498fb)))) (q (q (q (w 0x340e0668cfa99ef 0x18d467b8e0711a5 0x32416f82ae99ef 0x18d43928cf7111a) (w 0x33de3e48bbe8e4b 0x337a0b1c16301dd 0x11742ed83bb081e 0x1f143ca8df50ee6)) (q (w 0x4026fec3a90f7a 0x62c1df86fb8df6 0x16a45854e038832 0x194c25b8b430b1e) (w 0xc410a88d29617 0x2efc1de81cf03b2 0x1e243c787c90e26 0x26f42b38391087a))) (q (q (w 0x2ff415780ad102a 0x27141d482df0852 0x269c39289990c6e 0x44a5dfc6350c72) (w 0x10f40678031015a 0x1dcc364845d077a 0x150c3de87c50f2a 0x10a429785670722)) (q (w 0x2efc4464e078752 0x357421e4bbf8c6a 0xea41c8855d1abb 0x349a705c52f0852) (w 0x12dc6874d278062 0x269c6ff8bbe9a1f 0x18dc4e28bfd0c72 0x366c07e4e0d8c6a))))) (q (q (q (q (w 0x24a40bf82a3064a 0xc4c18488b11286 0x26f26cdc0d9063a 0x27ac373852f192e) (w 0xc943298b3d0e86 0x22c418389290546 0x10a431b89c51a1e 0x2b46cd89d101b2)) (q (w 0x2efc70688d319f6 0x26645fe8639134e 0x22c264bc6350e4a 0xc4449488f31616) (w 0x274421482fd061e 0x234c67d80ad1b36 0x2efc39289991c1a 0x18d45fe8639134e))) (q (q (w 0x1c9464b89428e4b 0x1d2c38847258c6a 0x1632585cb3d11a7 0xbca5dfc26504da) (w 0x2492179c653043e 0xbc0a3492580f6 0x25664c08958828f 0x15222ddc5bb0b89)) (q (w 0x35bc68445c58b7a 0x2db631d8b6c97fb 0x29ea3b4c0270ed1 0xaa45d84a7b8ace) (w 0x30ae32e8c2a9763 0x2cca64bc6511955 0xaa41794b338aca 0x5a6414816885e7)))) (q (q (q (w 0x31a23fec1850ff9 0x15ac3004c69930e 0x32ae1c18cde8c03 0x2ed2669c65919a5) (w 0xffc5c84bb587fe 0x35e01180d69723 0x137266fc0251b31 0xfec20944dd87fe)) (q (w 0x34262008d568827 0x2f226abc5671b81 0xdfc6ee4bc987fe 0x2a262bb8a889adf) (w 0x177a51fc4e1147d 0x1aa46e645df8802 0x366e2b58dfc9b33 0x175a3f5c3ff0fd5))) (q (q (w 0x2e322e8c5d107a2 0x1e3421c880f0f6a 0x1e5421484e11016 0x12a43268665100a) (w 0x327e2b88c9e8baf 0x2a226e0c03d1c05 0x16fc53c4a89838e 0x343e05b8d0e94f3)) (q (w 0x43a3f5cc250fd5 0xbea6e6c2e1008a 0xb9c66a4ddd8b12 0x16d461f4dfd88ee) (w 0x9d45724e038b8e 0x82415281c9050a 0x1ca457f82bf15de 0x358c0ec80410e96)))))) (q (q (q (q (q (w 0x1fea6b1c1d90082 0x2b4457f47fb8aea 0x1f343a588191c1b 0x7642b4855d0fa6) (w 0x1d0415d47cd8a5e 0x64e38781928e83 0x1c3e2df85b1187d 0x383e25b84291681)) (q (w 0x12c40c384e114cd 0x169c24e8a5e9c23 0x193441a8ad70cca 0x385625686689c27) (w 0x35565088d550ead 0x385e4de83311209 0x386636e86f101c5 0x386e4f58a07116d))) (q (q (w 0x16a46e1c3911b85 0x387e1728cfc9c3b 0x62e0c5803b0201 0x19ce33b825d0ce5) (w 0x38862d481c70e6d 0x1872711c4a90881 0x2a22712c62307de 0x17845434a898722)) (q (w 0x2eae0588baa950f 0x271a713c03f16a9 0x1a4e4e789af0d26 0x38a64a1868f126d) (w 0x26da715c59b0a8d 0x232a716c5770aea 0x38be46488cd0aca 0x38c62b48573137d)))) (q (q (q (w 0x38c44da856d136d 0x2f5c4814e2f9c5e 0xea406c8d3497af 0x22d4465886b09c2) (w 0x34d646388c511a2 0x24f44a18a6b1275 0xa1c4d64e31926e 0x166c4e64e33918e)) (q (w 0x36aa71ac9b9138e 0x3642764e378bc2 0x2a1e5438d289c73 0x34a61b28a091545) (w 0x2b1e2b88417158d 0xbac71dc74f0e85 0x38fe0c68d329c7b 0x39065718a0915ad))) (q (q (w 0xb7410886171011 0x61c2588a4c9c87 0x391e1728d0a9c8b 0x392620184091235) (w 0x369a725c17f1691 0x21ec6fe8971030e 0x18e4137896d1c96 0x1c9431d8a8f11fa)) (q (w 0xf4c1ea831d113e 0x19ac4c08e4d879a 0xc2448b8e491262 0x390c4c0466b92fa) (w 0x19ac1ea83cd0baa 0x32c023466b92fa 0x1a8c4b885d712d2 0x100c204820d0c46))))) (q (q (q (q (w 0x390e31c896d00d6 0xabc7218ddf1011 0x197c2ea86351312 0x377e16e83d5079a) (w 0x24c41848e4d122d 0x377c4c286991236 0x19ac4be84030812 0x246e13f8a5e8cd7)) (q (w 0x19ae460866b1301 0x30e26efc0990579 0xc6448b889f0656 0xf4c1ea83cd060a) (w 0x26243518971113f 0x2a3c35289310d1a 0x2b5c4088761052a 0x2604547868d1312))) (q (q (w 0x19ac2dd8e03052a 0x163c4be83d31182 0x1a9444f89308cd7 0x2b5c4088761151e) (w 0x25c43518622913f 0x227e2018409113e 0x227c4c4868d0c45 0x163c2018409049a)) (q (w 0x29ea44fc3d31c06 0x380e2548a8f9536 0x14bc1d48aa114f5 0x390e31b89789543) (w 0x25f41e985bb113d 0x188c18982a08b77 0x1cc03584030812 0xf342ea869903e2)))) (q (q (q (w 0x29ea035c53b07aa 0x16ec0354073950a 0x3902035c66b12fa 0x37fc43d42a184f2) (w 0x16ea44fc4750b77 0x25a42eb89711c3e 0x192c31c896d113e 0xa8449886a505b2)) (q (w 0x18d44c4863712f2 0x1c3c470863b11fa 0x1ac4ba8bad0b82 0x163c4be83d307aa) (w 0x69c5c4406b8cd6 0x16ee264852287a7 0x315a035c06b1301 0x13846ce466b8546))) (q (q (w 0x2e260ec82be913f 0x35525d6c06b0a95 0xcac6aa4c578662 0x392631d89809b3b) (w 0x186a726c0cf08bd 0x1ac4be84030812 0x13841d487cc9c9f 0x394e31c896c9ca3)) (q (w 0x2eb44ba89811ca2 0x18dc4c04e518662 0x395472889789cab 0x1a8c34689711312) (w 0x25f472488fd1c9e 0x23f2727c8c11302 0x26242d48e410c76 0x1a6434688e1130a)))))))) (q (q (q (q (q (q (q (w 0x187c30d826f052a 0x25f420184091c9e 0x2eb44ba898100d6 0x24c4352861a8c3f) (w 0x1024201806b0c3e 0xf4a035c97d1302 0x29ac72143d388ee 0x2b3c330440980d6)) (q (w 0xe442cd861f8872 0x25b4204872492fb 0xf4e1e989711c8e 0x3284204c2fd1249) (w 0x23f46ff8e429313 0x21ec31c896d0c76 0x28f44bc43d387a6 0x18ec47e87250c6e))) (q (q (w 0xf4e03583d31262 0x25e43928a3d00d5 0x2b3e31d88fd0c6e 0x24c43538a6b12e1) (w 0x18e44bc896d159e 0xf4c03586370e4a 0x25b62d18ccc87a7 0x2b3e2f0856d04fa)) (q (w 0x26025d6c4171951 0xc4c4c243d387a6 0x39462d186629c9f 0x19a272bc3dd14bd) (w 0xd9272cc5a10972 0x174c2a54e5b850e 0x394272fc30f1cbb 0x6bc15e4e518ca6)))) (q (q (q (w 0x398e23784629cc3 0x25b2732c3a908b1 0x399e2f0896d8502 0x39721e9c3d31181) (w 0x1ac2ff83d5079a 0x8441518b849183 0xc14126874b122e 0xcc45e288c1103e)) (q (w 0xb742a589790c9a 0x1ac32f86370e4a 0x26041e98e4911fa 0x1c945e289789183) (w 0x7325c2c06b0c6e 0x2e120e6c0010e2a 0x194c33188051472 0x166c1828917064a))) (q (q (w 0x23f4460897500d6 0x1c9238ac9811c92 0x39544bc85651c6e 0xa044c088c112ea) (w 0x1c56035871511c2 0x17fc1ea83cd1cbd 0x1c54498865f00d6 0x2b5c19d8b6a879b)) (q (w 0x245a1eac6530b36 0x25e447e83d505fa 0x25d431b87250c76 0x1c54498806b079a) (w 0x15ac2548d64879b 0xf344c043d5882e 0x2c0a38ace4f079b 0x1c645fb48c18752))))) (q (q (q (q (w 0x1c94535806a91c3 0x138436949179ca6 0x245e48b8e428da7 0x26141e982e7154d) (w 0x18bc2ac43d3879a 0x1e6c3a5873b167a 0x15ac1988d810f3e 0x24c431d88fd0752)) (q (w 0x17841e9887b0e2a 0x245c4b8806b0e4a 0x1ae31b89791ca6 0x1ac4b484710b75) (w 0x101c48b89710d36 0x26041e689850806 0x142c1ee850e80d7 0xf4e58f8542879b))) (q (q (w 0x27c0918a8101c5 0x100e4f6853e87bb 0x12ea203caa90891 0x6f43db45bb8b4e) (w 0x1d603580748e2b 0xa421a2c06b0689 0x1ac55a429180d6 0x23f60358ac090f7)) (q (w 0xd32130c06b04c1 0x1ac005434d80d6 0x2603580088017 0x2a2a147c06b051d) (w 0x159c465406b80d6 0x15f41e549178aea 0x24c61408c728797 0x25a60e783230589)))) (q (q (q (w 0x1a444d94971819e 0x56c08049758d4e 0x26064ba8e2892f3 0x2616015802d0589) (w 0xf6c004800b070d 0x2c3ce4a818742 0x2a042a74a8b8012 0x2ad60f480749553)) (q (w 0x2e1a1eec15507b9 0x281c5c34ac19932 0x112c06488ac9607 0x1a0a5b5c4990962) (w 0xc8c5c2c5d909b6 0x38a626389589acb 0x26b2049c0930c39 0xd9271bc68d0d1e))) (q (q (w 0x1eea721c32d04ee 0xb9c6854e498012 0x17342dc89589c9f 0x16fc2d889588b73) (w 0x171c2da89588b9b 0x65c03a45b591de 0x2c72445c78346 0xef403f80429c93)) (q (w 0x317662e8cb09ca7 0x32c661c881317d9 0x1df469f4e558656 0x10a440b881d13d6) (w 0x31bc4f98c849a7f 0x175c4614c858eee 0x321433a4e5d918a 0x383e3268e0e990b)))))) (q (q (q (q (q (w 0x2b5272fc7c30a8d 0x2b562708bdd1462 0x265c708c64d1c21 0x374e0c38dd29cd3) (w 0x175c4a04e6b89c2 0x2c865258b209cdb 0x24fc0c389c7050e 0x1eda737c9af0956)) (q (w 0x28ac5f64e71817e 0xc24477892504f2 0x1712739cb830636 0x5ec2854e758746) (w 0x27ac5c78b129cef 0x249a589c391150a 0x39d25c7c9a517da 0x9d41b543f187e2))) (q (q (w 0x1aca73ac6c317ee 0x2c4c05980bb0382 0x39e625589eb1632 0x22564518bed1129) (w 0x1e541c08dd91291 0x13846954e7b9472 0x33be19a8cee9a57 0x39f60ba81830d85)) (q (w 0x379a73fc28517ed 0x13844d24de7830a 0x3a0633a86790c9a 0x3a0e1848bdd1221) (w 0x64a742c3a91151 0x3a1e1b28367050a 0x142461480830321 0x262a041c6730a16)))) (q (q (q (w 0x22820c8c9a308ea 0x7d2284c8ad08ea 0x191c4d146738722 0x22b40c38e731d13) (w 0x175c4e64e8b863a 0x39ca747ce891d1b 0xc644724e73830e 0x2632749c8a31d23)) (q (w 0x34442a14e959402 0x2ed2688c52f0722 0x3a5e33a8db30bce 0x26164c28ab50589) (w 0x157255ac3a90779 0x18a4316867712d2 0x25a63ca87c908b2 0x345a74cc5d7115d))) (q (q (w 0x3a3274dc8af1826 0x28e44b44e8d863a 0x204139819292d3 0x2cca74ec36706ca) (w 0x357621483911aba 0x3a7e218809908b9 0x1d4256fcadf0779 0x137c61a4ea18dd2)) (q (w 0x3a8e73989a2986b 0x2652745ce8b119d 0x2faa745ce8b1d1e 0x3a2a747c52f0ad2) (w 0x297a745c2cb1402 0x24fa1e6c3cd13a6 0x39fc1b64e8b9d16 0x39fe6378e7d06ce))))) (q (q (q (q (w 0x19e2745ce8b135d 0x3a347444ea58bb2 0x3a9e32289c09d1b 0x1522754c21b0379) (w 0x23b255fc939157e 0x2f32755c8e514d6 0x29ac4554ead850e 0x3ab44d04eaf9152)) (q (w 0x39344b44eb1933e 0x3a1469549698f2a 0x14bc6634e4d9142 0x267c4ce88e51d0b) (w 0x269432689a5118a 0x3a2e31d8e8a9d67 0x345a75ac0290225 0x22b41578429015a))) (q (q (w 0x138416889951d1a 0x3a360568b149a2f 0x191c4d78d171345 0x3a2c1688a011d16) (w 0x18ec4e7863b127e 0x1b7414280109a2f 0x3ade18c88d49d17 0xcc4195830711e9)) (q (w 0xcc419588f49d73 0x3aee18e88d091eb 0x38364fb8a391c19 0x150a75ec39111d1) (w 0x336415c4ebf873a 0x282a0fcc03903f2 0x23bc32c8b4d0952 0xc7418c8925139a)))) (q (q (q (w 0x3212505c995060e 0x150c253849b0c4e 0x28e45428b131926 0x2a241b287570eb2) (w 0x15d41c88279038e 0x32160e78562894f 0x36c66f4ec18bb2 0x100a761c2b90576)) (q (w 0x23c2201c78f0c4e 0x34fc3ef44a7894e 0x1aba762c4e10952 0x38437686f11d16) (w 0xa94153815d0bd2 0x2bfc7068b8913b6 0x1f244fb833103b2 0x3b1e2b789c09d17))) (q (q (w 0x31563b08b4d18a9 0x282a764c7611699 0x24fc505cd171d72 0x175c4864ecb919e) (w 0x11bc47f8901063a 0x3b2676488109d9b 0x12a418c866511ca 0x3b3e4c589a50c9a)) (q (w 0x20544dd8319094d 0x13847628d0112be 0x207a253c3311d9e 0x265c3ef8c5598aa) (w 0xcc418e8ecf094e 0x24e2253c46f1d9a 0x27ac40a84390722 0x12a469f80830f5e))))))) (q (q (q (q (q (q (w 0x138418e89410c9a 0x20e449989350852 0x345c07884a7125e 0x20e765846f0266) (w 0x23141988ec51d75 0x20c45c88b51186 0x20e765846f1a2e 0x34a4253c8151351)) (q (w 0xc744d88c6304f2 0x240c46389370662 0x20e0998d170106 0x268a75dc4751215) (w 0x271a765c46908ea 0x384a686ca131a1a 0x3b363fc8ae3050a 0x3b34768c3051249))) (q (q (w 0x275c4778d0d1372 0x1d2c503877d169a 0x207c40b881d0ec2 0x256c42e89cd0fbe) (w 0x3aec1988ecb12fe 0x345c18e88cf08ea 0x11d449f808308ea 0x20c23a89af0106)) (q (w 0x3aee18d88d48107 0xafa765cd171215 0x19d2769c023004a 0xc144774b7b96f6) (w 0x15d40e38b129dab 0x265425589e91372 0x3b5e50988ee9627 0x15f413a81d504bd)))) (q (q (q (w 0x32d436187790af6 0x3b5c4dc85751cf2 0x37a4272840d1626 0x1ed424f8a3b0a22) (w 0x1d643af89eb150a 0x25fc1988c390eae 0x2654255885d12b6 0x3b2c1988e6f030e)) (q (w 0x97e04188ad132a 0x61c507ca0f170d 0x273445684ab0662 0x345c12f89951216) (w 0x3404413425f8106 0x224c451833109c2 0xe346404ed988de 0x10e41d48c81850e))) (q (q (w 0x27ac695867906d6 0x195c3ca8a390ec2 0x1eb43dc87af0caa 0x1384214850b14ce) (w 0x23e447f89010956 0x15bc7454edb830e 0x30bc31b899f1dbb 0x1ed47698a3b09c2)) (q (w 0x1d7c4fb8e7b0e46 0x3c461c87570eb6 0x7242a14e7b830e 0x143c76186270762) (w 0x2af46ec8ad11bce 0x28e454287b513ae 0x1d643af89f70f2a 0x263c2ba8c390eae))))) (q (q (q (q (w 0x259c4c584e1102a 0x3b6c0c38e7b128a 0x376618488f493af 0x275e2378ed913ae) (w 0x22bc45183311d89 0x10e26f3c8930a12 0x27ac33c836b1902 0x195432b8a390ec2)) (q (w 0x299c3d687b90f5e 0x13842148a3b1a02 0x12ac507895f134a 0x39a44c54c81830e) (w 0x2402640cedb1902 0x39a647f890d0bae 0x379c73483311901 0x345c12f846f13ae))) (q (q (w 0xc2403d425f8106 0x2344640c65913af 0x23142708ec514ce 0x12ac0c388cf08de) (w 0x22d4461888f0662 0x97e0418d1704be 0x39b26f3c8151271 0xcec4888e698612)) (q (w 0x34fc74189409cdb 0x39b427084ab1d8a 0x225c49f846f126a 0x345c12f88f71266) (w 0x60c1b5425f8106 0x97c4d74e7b850a 0x3b664fc866a9d07 0xc6c48e88e7169a)))) (q (q (q (w 0x3b6e0ec83310612 0x26aa76fc1370871 0x3b6e76d8ee18c6e 0x1aca771c903118e) (w 0x1d847618e7f054a 0x204405d80b313ee 0x383c0c18175100a 0x26c425b8a0f170e)) (q (w 0x21344a6896f1dc6 0x231c4818331131a 0x2294741846f1336 0x20c68b825f126e) (w 0x383e184890c84bf 0x20c21a8ea30a11 0x3a0e12f847508d2 0x3a0c4d18e111399))) (q (q (w 0x11d4284890b0662 0x20c12f843508d2 0x97c23a88cf1a2e 0x14260ec8b3a8107) (w 0x97c23a8083127d 0x20e12f8475135e 0x27f412fc1c91d7d 0x1bb41d38cd90aba)) (q (w 0xa9c06780e108c6 0x7642298aff1712 0xdaa1d3c52f0ad2 0x282c46749fd84fe) (w 0x28245364a0b915a 0x2d3455888ee9d07 0x27345898e6e9563 0x12ac3ac8331141e)))))) (q (q (q (q (q (w 0x23ba589c995030e 0x2c4e5898e6f8636 0x61c50789cd1562 0x3b2c19889950956) (w 0x138451d4ab19416 0x10e41cb87769d47 0x28e470689eb0cf2 0x1ebc31486550cae)) (q (w 0x61c51d8a670f5a 0xa1c13a84ab0662 0xe9c73c87429d7f 0x7e41de43a78ad2) (w 0x39e41c887430eda 0x1b641d387690aea 0x3afc26d84e51cea 0x25fc73d836b04ea))) (q (q (w 0xcc40c3885d12b6 0x273458989a3132a 0x12ac1988187141e 0x20c76580f1132a) (w 0x7e655889b91416 0x13847518ebf1495 0x265455889b903f2 0x61c765833112b6)) (q (w 0x338415c41f99416 0x7e60fc88ce874f 0x24fa3b4c1d90cd5 0x7645cf41f983f2) (w 0x2dcc58188169417 0xc744868a4b8952 0x2402558cd171d72 0x2e7e2708b138c72)))) (q (q (q (w 0x23fc4498ab11a2e 0x1ea558c1f91a2e 0x28cc33b4e75860e 0x39d473cc6590cd6) (w 0x7e273ac33103b2 0x18dc4e14ea38c72 0x7e473a8a4b1d73 0x292e18e8ab10662)) (q (w 0x3b3a73ac2a701c1 0x7e452584e10c72 0x292e18e8ab10662 0x262a62ac33118a9) (w 0x31543ef8ebf8c72 0x7e418e8a4b132e 0x3402525cab10662 0x18e445188270662))) (q (q (w 0x2ac65258ab103f2 0x315627086391145 0x292e0fc8a4b1562 0xa1c2f08a2b0cf1) (w 0x2d944844a2b830e 0x241a515c2df1456 0x28ae6ec8a2b0c6e 0x20c5158dd31219)) (q (w 0x104c2884a2b9a2e 0x1ed433a8c1f0bba 0xda43ab875f1472 0x2ac632c88f91062) (w 0x7e468b8b9f1455 0xb7c3254a2b9496 0x76473c89d6973f 0x320433b4dd38662))))) (q (q (q (q (w 0xa1c1b587571472 0x26fa6ecc331030e 0x374c6ec8ec38c6e 0x3b6461c460d8c1a) (w 0x764184807b1ba7 0x1834270883f0662 0x38343d68a3a8c1b 0x283c75c8bb90662)) (q (w 0x28ee19881870956 0xd9a5dcca0714d9 0x28ec4cb8dd99d06 0x61c51583310c1a) (w 0x18360fc80831496 0x28ae214842d01c1 0x1fa51dc60d1831 0x349433a4a4b8ede))) (q (q (w 0x18e472e4c199a12 0x7e451d8d2591a2 0x32045334a3b8c1a 0xcc4640c4ab030e) (w 0x204c5ec4e5d9186 0x138440148139872 0x22d451d8d251cba 0x18360fc8d170c1a)) (q (w 0x24d431b85ff1c61 0x35fc32548038c72 0x18e449a4a3b85be 0x20c4018a3a9a4b) (w 0x200e0fc865f0c1a 0x25047518ec51269 0x200e30689331006 0x24cc0fc8e691a49)))) (q (q (q (w 0x23dc401833b1222 0x2a020fcc60d1a2e 0xc2449244c38986 0x2492401c9fb0c1b) (w 0x200c47783051ba6 0x61c485833103b2 0x190c4e04a3b915a 0x20c68b84d11476)) (q (w 0x3762268c8cf03f2 0x3b244774a3b830e 0x2dac1988319170e 0x27341988a3b115a) (w 0x33d45b94b6b9216 0x374e4fb8a390576 0x7e40418d1716d5 0x1b82041c8cf09a2))) (q (q (w 0x17ac3bb87e3082a 0x39cc45644d18826 0x233c04189a3063a 0x24946778ecc96d7) (w 0x25fc68689b9060a 0x2d34477885d12b6 0x1d843a58a070662 0xcc43ef881f102e)) (q (w 0x233c48589cd1346 0x20e68b808316d6 0x7e45b5c2df1401 0x33d433b40838106) (w 0x24fa677c659152e 0xea40bc40838106 0x2dac04141798ade 0x2b2c57f408383f2)))))))))) (q (q (q (q (q (w 0x383440f88050e96 0x5e20fcc4e10fbe 0x207440d877d0e76 0x34363948e8a99eb) (w 0x24726ecc083135d 0x1bbc0704e31860a 0x345c76d89029cbb 0x20c6ec8937118e)) (q (w 0x12dc18388a49cd3 0x281c3358b87123a 0x2d343ab875913ee 0x39ce4d8833111ce) (w 0x318c25b89631c61 0x26c40ec8e730462 0x26346ec8e691dc2 0x24dc4638d171206))) (q (q (w 0x31bc3bb4dd98106 0xa1c2cd8e409c63 0x37645b589ae9cd3 0x2b1c5d340838106) (w 0x2402563c59f0502 0x37662378c8109c2 0x28e46158c231561 0x12ac0c383690eae)) (q (w 0x2ac41408eba9563 0x23d46ec8b651212 0xb9c1848da500f6 0x345c47b88ff1d96) (w 0x9bc1094ab18106 0x10041ff86789bb3 0x96c00c8b7a8cf3 0x1bc437586dd017a)))) (q (q (q (w 0x19e404c80e10dda 0x1bc412d86dc817b 0x10ec3148a2b0cea 0x2c8205ec679017a) (w 0x88c5e446eb8502 0xdac04285109643 0x139473b4b7b831e 0xae405e82ba9ce7)) (q (w 0xcc13f86da817b 0x1abc36e8053082a 0x38437686f10ec6 0x47410e821f0446) (w 0x2a5c1768ad31846 0x27dc3a68a391856 0x32c461c87570eba 0x23bc0c386590546))) (q (q (w 0x256c42e88ad124a 0xc74184831b12fe 0x24fc558833101e2 0x105c4214415932a) (w 0x393236dc5710b3e 0x225440e877d0c6e 0x11bc18e83091146 0x393631c84149087)) (q (w 0xc7473bceaf1145 0x210c5b286371c9a 0x210e041841505ce 0x2b4c2888db31641) (w 0x36e43a887b11032 0x1a6441f8809133a 0x196415186eb1342 0x1ec47288491292))))) (w 0x3204184831b09c2 0x61c25582e708de 0x6eb8662 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853459),(5,128657491853475),(6,131952268165232),(8,10920940892388331929605),(14,130868728892618215167950853),(16,153933775577095),(33,9740061028098951421956),(35,10201727113),(36,7969822194543208087700),(37,11275534473),(42,1582216129874555527191914881269764),(43,25942680003083386629978382538154258800297690316804),(49,14942214005766452543494),(53,869292046204256390),(57,1878060425154437205),(58,95668115996806),(61,16711630906),(63,1477237857080344593),(65,9371954901325375021183),(67,126940162754778232313184264),(69,101166412513432),(73,9445818464107209826449),(81,130869245464505973024653331),(83,121506639339669),(84,117659959255191),(85,117108324352147),(94,2341907632966115184996107841725612735099565642521216417798),(97,136350314766485),(107,1764762774112797123438590556241924),(111,10256632915856673923090),(112,10256777031044749778962),(113,10256777044239291965458),(118,963857191877664917),(119,963870386419851410),(123,1711436585126035539),(130,55617081717386495095152791),(132,10805747849),(149,1013430326977323167),(163,1884359),(166,96725650673923516201844767),(177,4381530368342877960579801465110664),(180,415961757322706005379592093700),(185,15385147566806989971524),(188,108211478892378172973981734),(197,10330613552982870114321),(200,977398777151930452),(201,1947304454500553425822304321011718),(213,5192853998051396058752934149816464),(221,124825206662251983023669283),(230,163421384845592134983488684036),(239,10846928735012546469922),(240,10847144907794660253730),(247,1035927981531660455),(250,12654930360856406949929),(252,2576175535807002426716025231171625),(267,1076461477756739720),(303,107598235323386772274356229),(304,105015240040582),(305,77380624486822979907141840),(327,1085464828318040198),(328,1085473624947933318),(331,5192925790412318415673821322543249),(334,28412966877252667945926681),(335,3121463),(336,38388006945207401260097577),(361,132504104542374),(377,94905288805022433112514586),(394,208915598762029),(399,11252811141231138619396),(403,1441187618846269481),(412,119686534117683002794442758),(416,1121517267924459668),(418,869299743993495686),(419,2150158270771006118235230364327970),(422,869299743725060230),(451,108312768168070),(452,1753287),(463,11953940565911115702276),(465,14228750533),(466,15302492357),(467,115463853326540416083222566),(469,179227241136199),(470,1144037465621446814),(471,1144045712696983726),(485,2271899776764017556003574046359595),(486,32154218092820564882544938410919758646215176224774),(489,10957834409676634619940),(490,38388006967749042118598741),(491,129203489095814),(493,128657491853447),(494,3320801272524366372887),(496,7971828805501675551770195547144212),(500,128452353245149422426816524),(504,9335137994716143583429),(508,15369609357),(513,12581233460404688822340),(514,94568872820780),(515,9445872501804106449109),(516,1581114),(521,2292174757820739162940200003551238),(522,5152358511949068602422415881920609),(526,1139531116745236628),(527,12396716473473078755344),(530,123159329734800),(531,131955422757008),(537,14757800630218742456338),(539,107598235323379625314517013),(584,124826092304153396034289690),(591,12987079838376621506589),(595,123159530209376),(605,2150173130585465956269840052797468),(609,9335106469518751998149),(616,151102985252886795056965713345359145844742),(617,1135030266232471708),(619,9298154428528259072029),(620,13577312604388730871856),(622,2150175607069896720337866078683142),(628,31240779555874797202712214339394358102521114836996),(630,12913153249393756520478),(631,12913288357932669026334),(632,12913288357382577635358),(638,1144037465621479582),(639,1144036915530088606),(640,1144046262788374702),(643,13208337187768711389231),(644,13208332683068834242601),(646,1445689568937689110),(668,14905446649199623692322),(680,12819226787),(706,1022575348745992497062811754541),(712,111225861386506195044180016),(713,65288746528717261757423752),(727,14093884496544365240375),(730,1117025214645616684),(732,1117023015085490349),(733,170159296342097312103119500359980041125916),(738,139104396026052),(739,869290396399902854),(741,1876053),(742,1117025214645706970),(743,89464347776934416151093256),(744,1135039063399366828),(747,572025878663061589),(751,153826074712310752356334116195437035700228),(753,108203030288100962167349295),(757,13503521126143666995246),(758,13503584177088541573166),(764,1080995317913796782),(765,1076457628526428294),(766,9187491964736656031880),(768,4169428086951154196500),(772,111225344864159682825420845),(773,208915598630941),(774,2072634),(783,37783433354950489835978820),(793,1927607717301207090),(821,1396185707433091110),(825,12654930360857413599273),(828,210015244378174),(834,9482747944760381505580),(841,1157561452132696160),(855,14499438098204019703812),(856,1825580282690812405835944039596036),(857,14647012050793696116740),(858,14794586003383372529668),(859,14794766178158820032578),(860,15384967388183855865861),(861,15089733908562725355524),(862,9371810715761507786807),(863,127241951433774327643832325),(864,1878047779361161236),(865,14610172612439680614406),(866,2892119),(867,3481897),(868,3514709),(869,14351918195407746891782),(870,3547417),(871,3318025),(872,3350793),(873,11474446824332170084374),(874,10330568524683647590420),(875,129660245848911147956273160),(876,14462598659850004201478),(877,13577312600539970150445),(878,14794640053176776130566),(879,257522661737771761182796259363),(880,15089787958356128956422),(881,129661279064764051601522700),(882,130568490019389275818967082),(883,1878068121400131634),(884,1896082519909613618),(885,344407131947059884503268684395355709038621),(887,3252503),(889,3350807),(892,3449113),(893,1481701871268839432),(894,3121433),(895,1711436586065731685),(896,3219739),(897,1860053722890649650),(899,3350811),(900,3416349),(902,3547421),(903,9298244510967307911292),(904,1945622115810689074),(905,3481929),(906,136350851711122),(908,3252519),(910,3350823),(913,3449129),(914,2039934),(916,3547433),(917,3219755),(919,15768827496442123310264593983873584913044992463107832351424518),(920,3350827),(922,3416365),(923,37783433354926297895436300),(924,3547437),(925,3481959),(926,2271823009066154195719340926566406),(927,2048768509300306193827614299308036),(928,1265545583842967574),(930,3449143),(933,3547447),(934,3383611),(935,3416379),(937,3547451),(938,92369849565224),(944,3547457),(945,14499618272979467206722),(946,3252549),(947,3252551),(948,11437553339481406758953),(951,3449161),(952,3481969),(953,3514697),(955,277332120402588647808542720046),(956,14610298737421724516418),(957,14093884496544566960190),(958,3514711),(959,15053020595190753755202),(960,139648849559678),(961,125355198398564),(963,89070912028700),(965,1535745066797285396),(966,3449173),(968,4612172453921891262489),(970,3383639),(972,1544788004811014176),(974,117658617004118),(976,116559105376340),(977,89464347790447414392070149),(980,105563989098560),(985,2892105),(986,3514721),(987,16644325522),(989,89070643593240),(991,15385147566807795408932),(992,3449189),(993,3121509),(996,3383655),(998,314467903545007346266996662313),(999,138549337931900),(1000,13245334262555582586950),(1002,123156175143008),(1003,1053962173263904832),(1004,11437445230550361497641),(1005,14462751817976563679278),(1007,14093884498192760496190),(1013,37726427276999447647827781619569840230965583069188),(1014,999917878961684614),(1015,279807093712985200343967465501),(1017,302088503152122026567353647124),(1018,554626153516774707917492453380),(1019,85838345315541998721253396),(1020,1396148323769245737),(1021,10920927381589718278152),(1022,129660873038216801711955976),(1023,136899399041048),(1024,38386531012023421044498457),(1025,76468358412668694836879392),(1027,881516070650823149021578166292),(1028,140754200338601),(1033,314470925933356867184874709021),(1034,1876180),(1043,136899667476508),(1050,208915598762085),(1051,837765198806908986),(1055,16710942806),(1057,42208120870462020589841916192497344540),(1059,89464347821972611783745544),(1063,10957874945921974403120),(1083,111225344855152482161369129),(1085,1148524020670529670),(1098,945850874408271339471099142172),(1101,2810197),(1103,12618144960201368461334),(1115,114860497212369227316109332),(1118,1531274456545263621),(1120,12101573075742717829188),(1129,1400686560898859058),(1134,38385571736276898901295112),(1136,89162965020890133151481862),(1146,837769594772398143),(1150,1148522920890466438),(1161,1139547061341757658),(1162,9335079445721561866444),(1163,126455112343653),(1165,144294678971646624732516993322805295824902),(1170,1523770),(1174,16644579452),(1176,11806425167262682292249),(1187,16644014144),(1189,1582191373794258791633498526580740),(1191,106179065807071620372715647736749119029252),(1193,139098421985304),(1196,136355147104460),(1198,136902083592256),(1200,38386604771975919095193620),(1201,37782732306603249683062825),(1202,12544200348022893346825),(1204,8377090783555639093826377032065094),(1206,38388006967750141697073197),(1208,828762940978290711),(1210,1157562006384918624),(1212,10330460425648139870216),(1214,37783433377473436244942930),(1216,1157562001888378944),(1218,57430765657765662059315344),(1220,7121015222936715845657),(1257,12986944727088997072925),(1258,103374594981762692249214998),(1259,16980582458),(1260,1396170314471628838),(1261,886458763938104537795170590761),(1262,7748766872050630666602952947974206),(1263,208915598770235),(1264,9445818464106471301265),(1265,1876077),(1266,1153060608667295957),(1267,2150158270771006118228631549427716),(1268,16980517093),(1269,3416405),(1270,3481957),(1271,4685968447862754517079),(1272,25942680003081725013854013281011702741382419578886),(1273,2629929),(1274,12282175636),(1275,3383607),(1276,2629943),(1277,31132238197548901095252000),(1278,11806208975237772738577),(1279,828759099802067089),(1280,14295695513),(1281,14295687321),(1282,12349317273),(1283,3416445),(1284,3121473),(1285,108202919607636520111366185),(1286,37783433305407044301864985),(1287,4686035995257544884256),(1288,1441205211435089945),(1289,16175112365),(1290,63144820948320800601846590331817443373),(1291,1711498158918287452),(1292,12987070831177568092189),(1293,208922041360492),(1294,12544348967910376710164),(1295,89464348038150891455676424),(1296,1711436586065502237),(1297,990910679572750483),(1298,3121467),(1299,4612235511464171552818),(1300,1441187619047448601),(1301,10256772556582583205911),(1302,13577835024694687629360),(1303,3449175),(1304,3137879),(1305,3137847),(1306,12987079838376689066016),(1307,3137895),(1308,3383679),(1309,4686035998006323953693),(1310,4685981958109330333737),(1311,38386973832963681820024854),(1312,314473646385435442063478226985),(1313,3121521),(1314,3726679198787797491737),(1315,4612172460518827106333),(1316,4612235510914550038560),(1317,1896072622425800721),(1318,4612172457769041264672),(1319,1139534415280119956),(1320,3468402264857574424596),(1321,123709555384477),(1322,21104030014090973406676927886666366982),(1323,226503757905952),(1324,2398355982999064150038),(1325,16711606420),(1326,2150173131189928875084353894891550),(1327,2150158270771006118235229424582662),(1328,1400637077976170516),(1329,14093884496543291498551),(1330,2548009),(1331,38387896215219308503482400),(1332,38387896273767753061204048),(1333,572019281996030039),(1334,1711437685778554909),(1335,12416393256),(1336,1157541660923265108),(1337,7969952807728494854280),(1338,954858789118541908),(1339,1139547609419489464),(1340,77380624486821880127070413),(1341,1603340847884836949),(1342,4612235510914549547037),(1343,869289847181066376),(1344,1053968221517553861),(1345,1531271707766587412),(1346,3416421),(1347,314470926117855854012699901988),(1348,4169419077552741654569),(1349,1053962173935091798),(1350,869295345141883030),(1351,37783433354956538223755349),(1352,7010591510957722460310),(1353,2924885),(1354,1153060609002799309),(1355,1396185707433091094),(1356,65288783417701809146478736),(1357,1607853794636169308),(1358,1878069770600488980),(1359,229256563753019),(1360,32644834516288612099334182),(1361,1711437685778587693),(1362,14295572633),(1363,1139547610023395481),(1364,128658230165717),(1365,1085468676877262984),(1366,257522661221262924919569956886),(1367,13134568224771864559652),(1368,5152358504695070872783437035216950),(1369,1085473625417785480),(1370,12101532543345400250376),(1371,3137917),(1372,4686036011753105244222),(1373,14295695517),(1374,14093884496543493054526),(1375,9334935312384631013440),(1376,4686035995258887225412),(1377,11585104753182225391642),(1378,9683318179836781399130804282615724925999397445659),(1379,34155881083312060976439332),(1380,111225861386506744800010320),(1381,208915598639155),(1382,1148557009375551696),(1383,4686036006804966973481),(1384,1720444882952634419),(1385,11585127269531094761514),(1386,38386973832974676936581142),(1387,208915733127276),(1388,111225344855152483302244369),(1389,1744450650320982405170890815881220),(1390,3456755716564354659121853755961995210138894340),(1391,1616849445528829960),(1392,255045572327589054522597621764),(1393,1441221704109449264),(1394,1582191373794443236556237485244420),(1395,1031445275444158669),(1396,9445602264932320223377),(1397,9335174021313602289812),(1398,309521886043776919736875819033),(1399,10920936392636995239944),(1400,89464311135655545251635236),(1401,114861087508179586827198500),(1402,210564866326620),(1403,209461327675440),(1404,4612172442925231693872),(1405,4686036004055584038967),(1406,4612194960923368546349),(1407,11437445230550093021225),(1408,940942028867007175288410570788),(1409,229256698241116),(1410,1265547233580154912),(1411,19647332181193240051105812),(1412,3514649),(1413,302086991478316143573624832025),(1414,9445818463005819019433),(1415,1261030437799796756),(1416,10330613552983138574356),(1417,136901412175926),(1418,1531279404482338836),(1419,881516070503235676835785506836),(1420,12544240887016877957140),(1421,10330613566177009647636),(1422,13134590746619500208164),(1423,2924841),(1424,21103462062050184341684463836409978886),(1425,1337604827618082848),(1426,257511175503540295367609548808),(1427,257522660409556646080314417160),(1428,10330613577173199724569),(1429,31434469602905265302405128),(1430,11843273600171703156777),(1431,9445602261634255159359),(1432,13208440776058035019846),(1433,13208440776058035019863),(1434,125908645748885),(1435,12986944727638283100185),(1436,14056905430107817787460),(1437,1612345298226176038),(1438,11437373172956055093273),(1439,37783433377477285340905520),(1440,4612235508165166907412),(1441,37783433354950489835978772),(1442,140754200232129),(1443,1531291499445788692),(1444,26296534919090384597680153),(1445,12544348973407935283220),(1446,1441187619047579689),(1447,32644834507279763577151508),(1448,37782916828106975730884644),(1449,4612235510914080219156),(1450,12101532540045724098568),(1451,1139532766214004890),(1452,32644797613767974040444964),(1453,2398292919958219440136),(1454,26296534932601183614009369),(1455,10330613566178083414036),(1456,1711436584387567645),(1457,238048629997600),(1458,1139547611097399480),(1459,38388006967746843095375959),(1460,1400637077976170504),(1461,16711852185),(1462,12281716831),(1463,10330424393002091962376),(1464,10330568524683177787400),(1465,1720444885033271358),(1466,1540284404982276166),(1467,1080989263283986477),(1468,1540278907021344790),(1469,106397278479194287239577617),(1470,1878069770264944708),(1471,1531274456680013844),(1472,99140625102983328589750280),(1473,139104864952383),(1474,1153061705090981983),(1475,208915733127260),(1476,11437445230550092947478),(1477,1144019321196298385),(1478,871613154393576503571420692549),(1479,945862360236710454566627057729),(1480,2576128491667288936085706539925510),(1481,9445818464106203160752),(1482,8191327264457341984921),(1483,12101519022649772417032),(1484,234970917046957106232311787439121556788302328103043078),(1485,37783433377453643022049312),(1486,14021056788618216644628),(1487,140754200232089),(1488,13208440776058035019814),(1489,2150098839976533167854894152990724),(1490,2271904729128194741340886767108102),(1491,13134590742770135441444),(1492,16979066908),(1493,1531274456545304595),(1494,37783433377475085847601193),(1495,90673421170501635002310673),(1496,124825391170226766032961571),(1497,10920981424784978247705),(1498,2576128492272046993798200480104454),(1499,138555176222806),(1500,1878070871991263261),(1501,138551418126364),(1502,107606942186582413404307476),(1503,129758144225455),(1504,108202698242202934377373737),(1505,34156139369251541724037128),(1506,14093884496544566927422),(1507,15680241429891131383856),(1508,314468810091802614296410963974),(1509,136899398647832),(1510,4685981958109330366512),(1511,123314344747336099095494722),(1512,13134550210374361849892),(1513,1080995317913796785),(1514,38387896273766103323918406),(1515,945853897755955137763760128054),(1516,14093884491596093177915),(1517,8412679162495584509989),(1518,14093884482798926413883),(1519,314470925933212750347329994784),(1520,12544222866021097381913),(1521,136902083084342),(1522,2810137),(1523,1008892082800304153),(1524,1080995318115123374),(1525,107599010100150317097525289),(1526,14093884482798926438459),(1527,3726679198785180246041),(1528,15938455309578213556260),(1529,32644834507279763107266628),(1530,11806208963692498034720),(1531,119688341966159519812812806),(1532,982950687764291910316884803588),(1533,139654687866934),(1534,1157562000948854848),(1535,1153060609002873052),(1536,136900740825132),(1537,11806488200064876650521),(1538,136903425425462),(1539,314473646385444452012183240752),(1540,120960976674843),(1541,16980574236),(1542,1720444880603570199),(1543,1531277205727518740),(1544,14093884496544566927454),(1545,1507349),(1546,16912932988),(1547,14093884491596093202491),(1548,4259615215138915907240645093822309400890703878),(1549,9334809168161200807976),(1550,314466392240127356790731399223),(1551,1720444884227678255),(1552,2535603288355000432249021820903430),(1553,1720444883153936415),(1554,227057338966066),(1555,210015244730447),(1556,1720444884831445023),(1557,124826276785104381853261853),(1558,1441187618846138393),(1559,193520556695584),(1560,16978903068),(1561,508963937799503880),(1562,12987079838376621940768),(1563,11806488200064876781609),(1564,1441205211435089949),(1565,13134568226422339739683),(1566,118479416146543790589607942),(1567,1135035763589218428),(1568,1396148323769114649),(1569,10994759392781251469346),(1570,10920940892388331905032),(1571,89464348029139843910148101),(1572,138546786959388),(1573,51509167028041400470556865141441429508),(1574,89464347821974261319671843),(1575,540417582215828345356596821566431277760518),(1576,1441205211434917905),(1577,564532698138107373520033136656),(1578,9187181180074725203996),(1579,38388006895683748948795417),(1580,11437553315291882397731),(1581,186923151433795),(1582,3501383072076922303766703468608220092350824471),(1583,12952371228),(1584,13208377724013984391206),(1585,123151745122332),(1586,131948911886364),(1587,1441187617638129681),(1588,628911625031406149845175746576),(1589,1531274456948449348),(1590,1531305793096949828),(1591,1441221704109383721),(1592,11437553315291882373142),(1593,1441205211434975257),(1594,11806353092075116109849),(1595,1724948484660699181),(1596,84628386433217747979804692),(1597,105563652882476),(1598,16175161573),(1599,13134568228071808999492),(1600,5132066162250410601135428868751389),(1601,1711436583582261277),(1602,130857387474983),(1603,15385134050510079746067),(1604,15385134052159145861155),(1605,129752573444120),(1606,1585320401322631191),(1607,106113072857112),(1608,1860109250174361662),(1609,13134563722822712401961),(1610,1876037),(1611,68725584339012),(1612,1715922041267961924),(1613,4612068861783069401113),(1614,4685981958108927680553),(1615,37783101282034714451189785),(1616,4685909891718796730393),(1617,85837127659277656353087508),(1618,37783433354950489835864084),(1619,3023169),(1620,37783433377475084706750505),(1621,262469585527588075253608267780),(1622,10330559522982555000857),(1623,28683330126454147512456834814838538996538088325138),(1624,38386973832963681820303389),(1625,881516070650823149022048067652),(1626,107606942218116410311876649),(1627,4686036006804967432228),(1628,25692699239097478362071048),(1629,9445854485206036578456),(1630,421999318507089064353437917760836690321433),(1631,10331298178192025788424),(1632,37783433377478385121165392),(1633,14093884496544365551703),(1634,196271215165548),(1635,37783433336941040000933929),(1636,13208945174268498165830),(1637,2892057),(1638,38388006967750141965828144),(1639,14130714927699797540944),(1640,314473646385444452012183502928),(1641,38386973832960382815485977),(1642,1121528813467664568),(1643,32644797613773472068378665),(1644,14499438109751106387972),(1645,4169428086949006385193),(1646,129205166981283),(1647,1582191373794258791636246970105860),(1648,1720444884026376243),(1649,10330361346456203501573),(1650,77380144799408472895103136),(1651,1026941675816788172),(1652,2941239),(1653,4612122918174885339206),(1654,12961311711837531361699053304958492678),(1655,7748648056709222000412131206848567),(1656,1441205211435032607),(1657,1715938534814793778),(1658,14130669882906021011494),(1659,1860043277731414054),(1660,125358822826132),(1661,16711491732),(1662,1153058408905506969),(1663,2941271),(1664,3800452665382057467945),(1665,136903493230749),(1666,28412966863725374375903252),(1667,9482747966749674209344),(1668,2576145827663652890332513010057222),(1669,1153058408234418329),(1670,39556493337031781246649029696317645714274755215366),(1671,37782068178780597851987990),(1672,31435871794173688314216484),(1673,267426484283635825972804730948),(1674,172881887523589297107181947861687311925254),(1675,1144037463540818073),(1676,120960776315033),(1677,13577312605487772336169),(1678,13208364209916567371863),(1679,103374594981762692249215001),(1680,124825649627337670324174870),(1681,1157562006384918640),(1682,136902083264576),(1683,7969822190145160536073),(1684,38388006913682204338290733),(1685,12618144956902162473030),(1686,534854781291855223646099546248),(1687,16980418772),(1688,272378244514564324466885058585),(1689,4686036004053637849120),(1690,41875347376095511727238707221363146792),(1691,7969822186288816775177),(1692,38388006967746293205024816),(1693,38388007008284187879596094),(1694,3121449),(1695,14130642861308592709717),(1696,2398355968703735185416),(1697,12101573075742046683144),(1698,10256632915856673923093),(1699,314473646385417427663358246950),(1700,4612235519711112724528),(1701,314473646385435442613838135344),(1702,973114565064546966433114931204),(1703,12987070831177568067609),(1704,13577375657532561612897),(1705,2398355970353002627080),(1706,38388006895683748948852761),(1707,4612172463818771538005),(1708,4612235519711247114276),(1709,21103644591356310488466182758950109190),(1710,38387564200851427451117588),(1711,9482747939264165445696),(1712,20771398466877200190775678618201882630),(1713,589386341560348899265459015512916360372230),(1714,1153061699789250623),(1715,14093884491596093153335),(1716,1616842849465811012),(1717,9482747967849185853504),(1718,980563363679120083354257047618),(1719,262473817026211139639362863110),(1720,982944339723124794798035222532),(1721,65289853441461269392728214),(1722,118780098020886115820675078),(1723,7971680246349215079729945590693894),(1724,1157562001888510016),(1725,257510268550921167363928932360),(1726,14130692406402655993924),(1727,1157562001754292288),(1728,12618036865013412978713),(1729,38387896273748508990029846),(1730,1393944954803470532306562123364968728857985028),(1731,1540278906014556182),(1732,2576168106353008928520021565685768),(1733,106390084249006641368277017),(1734,103669226418631031535222806),(1735,2109625644049131916409294293352470),(1736,31435871713096798380015638),(1737,3837386685925653004313),(1738,8412580083305594781745),(1739,8486367059600433004593),(1740,628946386224120650994304753816),(1741,485941997397844202081923952457252782260228),(1742,38388006895683748948828185),(1743,7822284272946888998961),(1744,11745296521),(1745,9482747973347549511776),(1746,139100435169308),(1747,626472920196583321484281643040),(1748,4612235504316674449433),(1749,38388006967750141697368112),(1750,14093884482798926389303),(1751,16711524410),(1752,9445818447612454936752),(1753,14093884496543895527471),(1754,1711437685778685997),(1755,886468435123296013548869959702),(1757,14295695507),(1758,4612194984565418467353),(1759,196271215050844),(1760,3837359654980026548241),(1761,37783433354957087979569237),(1762,2924887),(1763,37783433354947741056475161),(1764,1544801748974714930),(1765,36875853451942889156657174),(1766,58336906516562834594365585),(1767,9445818464106404249761),(1768,941353489002733713),(1769,8377170021389818273092919817068594),(1770,828762948092846232),(1771,1076461477823897769),(1772,92919873732657),(1773,31133566489239491094806553),(1774,1067482317055287450),(1775,11437229051169768382483),(1776,208922578247805),(1777,229263543361661),(1778,980563363679120080605477978178),(1779,116561118265408),(1780,1585320401322909713),(1781,1878069772278399068),(1782,1026941675615387796),(1783,14056991003448674074683),(1784,12544240887016877957145),(1785,12655038458795020525655),(1786,15237519572122034954262),(1787,1603340847884836900),(1788,4169428079252424933401),(1789,455613017181177288645147025433),(1790,1121528813467279513),(1791,463918594066292761),(1792,4381530368342878032642343640907921),(1793,37783433354956538223796309),(1794,4612194978514614853657),(1795,534845713204154164546376474660),(1796,125358822826137),(1797,31435871794170939534786580),(1798,124826276812127627341389865),(1799,102816552026166),(1800,38388006895679900658155549),(1801,517250301749810843667535316035428029693958),(1802,1711436585126076493),(1803,9371972910221762240575),(1804,1744480360882367976155257424183302),(1805,15385147566806989971476),(1806,37783433336941039598608429),(1807,1153058408905580697),(1808,37783433323401100503883788),(1809,12544348973407935168532),(1810,1153054011731583152),(1811,12101532540045724295185),(1812,9150639026582633267413),(1813,107599010140684363212816420),(1814,131956697014313),(1815,1080990369708310633),(1816,435582533425139049110608048297327223906345),(1817,8855446054062535483441),(1818,1135043461647204461),(1819,1157565308677783648),(1820,866587045224723671739441291287),(1821,2580791),(1822,11474424287090700599338),(1823,38388006945224994117312537),(1824,4686036004053637849136),(1825,1441214007528054831),(1826,4612172460517820334109),(1827,1153058408234492057),(1828,1053962173263577112),(1829,26296534919090384597655577),(1831,1153058408234295449),(1832,1711436585461309485),(1833,812168458712542082550938664964),(1834,4685909891719199416349),(1835,17614157431096965618529854730591666182),(1836,1711436585461456925),(1837,1441214007528112169),(1838,14647102120587623063570),(1839,14056905430107817541668),(1840,11437229051169701388310),(1841,9187478466035421749398),(1842,1540287703718486098),(1843,38388006967746843095081005),(1844,38388006967745191277420585),(1845,4686035998007800373277),(1846,475407362059419000238334533687),(1847,16980574252),(1848,136350314733717),(1849,12987079838376688885791),(1850,84023517550923424750305303),(1851,72544035643007747563986972),(1852,4685896367176019271718),(1853,11806208975237504278545),(1854,119686534126683053747314694),(1855,980545229865414659284123492358),(1856,115461713896050382426873918),(1858,37783433336942139713888297),(1859,435577381976939552253579224846621923803142),(1860,16644497494),(1861,37728311696774038557440643815903342010556739682310),(1862,1531305793700946005),(1863,13134644787066249257001),(1864,117658280968236),(1865,117653515894812),(1866,1008907481869189204),(1867,4259615216634561120870987181995129912927846406),(1868,76168082591883120215760924),(1869,5111622829207360161177534590500929),(1870,53171067135856878937199985573459329030),(1871,1540278906014310419),(1872,1418700959408341042),(1874,1720506457818644542),(1875,16644497510),(1876,11141406763),(1877,72543445158030259979558956),(1878,4685981958109330366505),(1880,594280739987388841112851931177),(1881,5111736741454959920970074975699030),(1882,7969822186296669536391),(1883,100066094661676),(1884,138555176222822),(1885,139100435169324),(1886,1026915278745280556),(1887,136903425441876),(1888,127006881472551),(1889,136905304703078),(1891,136354877743145),(1892,1715907196317179945),(1896,1417274),(1897,170428463505415),(1898,16644530220),(1899,136355616956460),(1902,4605506798922591804091845309069564009697705990),(1903,102761830983068565259902997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa043d8c59f1a95 0x267c1408bde9a97 0x138403d88e51342 0x18e464083090636) (w 0x61c3758b650c6e 0x20c20a82e71086 0x2f72375cab10662 0x24442558e6d1a7e)) (q (w 0x24d427083091752 0x1bac20a8ab108de 0x11041cc86b29087 0x61409a8bb50d86) (w 0x104c2558a690a22 0x88c08d811d023e 0x2b4c176821d043e 0x20743a989eb0f6a))) (q (q (w 0xa8c5e2881f102e 0x244446c86590676 0xc2418d8ba90bc2 0x2d9449e86371276) (w 0x24bc49588391086 0x20c1738ab10dd6 0x46c1e64413882a 0x1ed456982ed0446)) (q (w 0x207413f82730ea6 0xa8c5f68da7103e 0x1ec47181870cb2 0xc74184831b1142) (w 0x2114237898b09c2 0xf361988967128a 0x1ec6cf818717bd 0xc74184831b1142)))) (q (q (q (w 0x2d944c986371322 0x20c20a82e7079a 0x2ac420989330662 0x1e345578438879b) (w 0x6421c44138f82 0x1b643188cd91696 0x2b8c5bd8255017a 0x20443b089f71da6)) (q (w 0x201451c86750cf2 0x1e3462d83310c9a 0x203c3da8e731016 0x202a05ec4a9170e) (w 0x175c05e44138826 0x242c20ac3311476 0x345c49f80f1139a 0x175c58946eb879a))) (q (q (w 0x2f241ccd17121a 0x3a6a05ec3311476 0x10a427082e7060e 0x25163838bce9087) (w 0xbb42c18a698246 0x1d4c255849b15a6 0x207c69f80db01ba 0x19641518ad5183a)) (q (w 0xcc4421807b171e 0x10a4270898312be 0x20e431c8083134a 0xf340788839082a) (w 0x175c69244158dd6 0xf3437584151282 0x2a8c40a898e882b 0x3844450831911c6))))) (q (q (q (q (w 0x262c3ef8817140e 0xf344cb89950c72 0x24cc68b88ff0662 0x29ac48043cd882a) (w 0x20a20ac9071212 0x28021e6c3cd154a 0xb6c157458385ce 0x20e61e689ae8dd7)) (q (w 0x368c4d582811799 0x210e32f88090c6e 0x1db406e807f15b9 0x2abe6e580bb0e86) (w 0x159c29787f30dce 0xe4431b89ab0752 0x25344b788431352 0x26342148331109a))) (q (q (w 0xaba421c2a30cb2 0x210c47340bf817e 0x247418e831b114a 0x20e4237899b0612) (w 0x24dc68b89030106 0x352c4734843879a 0x247418d89a90cb2 0x26ac2b583091a5e)) (q (w 0xb9c5b289ad0c6e 0xcc404188431072 0xf3449b8d171206 0x1f2451c89dc9073) (w 0x2a9441c48438bc2 0x155437348398106 0x24743ac82a30cd6 0x229463183071d3a)))) (q (q (q (w 0xcc4426896f01e2 0x2a8c2a589a88aab 0x2b5c25b858f18c6 0x336456e49dd970e) (w 0xe6405d843e9563 0x1b6452f8ab10733 0xd9c2aa8081096e 0x21344a6896f15c6)) (q (w 0x179c214864d0662 0x13ac31b89ab1b66 0x1e345b9867509ce 0x202c4fb8a390ec2) (w 0x266c4ee88051022 0xcc44c689af0c72 0x193449b8d171206 0xf361e688391362))) (q (q (w 0xf322aac5a91a65 0x273a1e6c083154a 0xf361e688398e4a 0x195e32b84df0ced) (w 0x34224eec4e515a1 0xfc42e24ad589ca 0xd408143f197fe 0x2b7625b8a0e806b)) (q (w 0x246a589c8a517ce 0x2b5433b491b862a 0x16044a24ad58cea 0x9642ad41238246) (w 0xcac184887084b3 0x2dee1e68888928b 0x21b24ebc32b13ad 0x2e3e18d836504f2)))))) (q (q (q (q (q (w 0x320431c84e110fd 0x2dec4eb831d10d2 0x15a5dac3cd1102 0x319c00a83e304f2) (w 0x11041b6836718de 0x1c244f5875b0286 0x2f7605b86f70df2 0x1fea5efca1311c9)) (q (w 0x3c02a4c1d84f2 0x312e66c8c4a9903 0x27ac37c89650205 0x63428887590eb6) (w 0x30e44b2c75f0f6a 0x34be25580b71a2f 0x2ed418e88ad1706 0x28e431c88949a97))) (q (q (w 0xcac0c683670eae 0x225618e830900f6 0x12ac05b832b1a2d 0x1ec44ac8951a2f) (w 0x352e5da83091a96 0xa9433a825b0fe9 0x3cc15d82bf0c56 0x26ba3fac0b90162)) (q (w 0x2f9407f4da39a96 0xc744524be596f2 0x1b544cd4da79a96 0xd9c3ad86f90c72) (w 0x2dc0bf863b1206 0x352c6d18da713ae 0x193450646d5976a 0xe44209866093af)))) (q (q (q (w 0x22244eb89cc8827 0x29245b6890a976b 0x6344e6864d0952 0x1b545da83311112) (w 0x3b244364b6d879a 0x21a44458319170e 0xf3444584a91476 0xd605c8034976b)) (q (w 0x308a6a5c307115d 0x2b42519cc411466 0x9546c14da39462 0x2f45e54d8384a2) (w 0x2db41e689d70bae 0x31ca4ebc66f06be 0x1eba6d3c6651412 0x3b42581c4a91606))) (q (q (w 0x18e44724db98656 0x362c2708db91c9b 0x166411082489b73 0x35d42068bc91902) (w 0x38c58d8101016e 0x2eac5fb86d90dde 0x1ce43c6802118b6 0x1994408880b0d9a)) (q (w 0xccc198864d1b72 0x6342888c2f066a 0x866c584e10952 0x144401080851b4d) (w 0x12a4326818d1606 0x19bc1af8b6d13ae 0xf344eb83311796 0x86337835f16da))))) (q (q (q (q (w 0x2432110c0231c31 0x275e19882498c76 0x275c5fbcd2f1a95 0x2db401083cd1116) (w 0x275e337835f0daa 0xa8c335825b1731 0x2594058863b121a 0x21842888de9081a)) (q (w 0x27dc68b898312be 0x1ed461a8c230e9a 0x28e433a818d0ebe 0xcac32c8a110eae) (w 0x3441118a6892cb 0xa8c54b82eb05da 0x308c61a89650492 0x27dc3a68a390f6a))) (q (q (w 0x23c450887570ebe 0x345c19588af0632 0x257c4eb807b0cb2 0x2db4445818d1306) (w 0xd7c36a8021079a 0xccc1b440218cde 0x50c382823b0dba 0x10b40c387f7024a)) (q (w 0xc1c5a5886d10d2 0xba415780ad060a 0x1c343b088791042 0x39cc405878d1022) (w 0x12a45c3880f0f6a 0x95c2c087768477 0xe345698ad51d2e 0x1d345a584410c62)))) (q (q (q (w 0x1ed46f4880b0f1a 0xcac33a84df101e 0x2e1c4028a390c9a 0x1ec1958b730952) (w 0x296c0568c0f0476 0x1ed46f480bd10de 0x202c4078a390f1a 0x21d42eb8b87100a)) (q (w 0x19bc1af83cd1042 0x88205ec4a90042 0x10b46398b1b010a 0x2a745a087590dee) (w 0x362c28880ad09c2 0xcd458182af185e 0x12a432683310666 0x2f411dca0d031a))) (q (q (w 0x19bc5bd40bd8c9a 0x2f605e87f786be 0x22b211dc64d0475 0x8ec05e49d78616) (w 0x21bc1988bb4817b 0xf3416e82cd10d6 0x2f432f835f0cde 0x19bc1af83cd1112)) (q (w 0x7fc11081008477 0x1e346338c731756 0x204440587610d9a 0x63425485d7170e) (w 0xcd447d88b503ff 0xb3450683310666 0x233a534c64d05ba 0x242c4bf82c903fe))))))) (q (q (q (q (q (q (w 0xcd4199833114d2 0x29a618c889283ff 0x7fc0104a9d91aa 0x8ec506823b017a) (w 0xc2412440218c9a 0x2f6198832b00f6 0x24940ffc3091399 0x1ed4617423b8656)) (q (w 0x8405e823a8493 0xc245fb888a817b 0x841af866f079a 0x18e443f423b817a) (w 0xc744348cb115ab 0x3440914b039116 0x2a5c56982ed0cea 0x126c4fb874d1472))) (q (q (w 0x28cc50889650eae 0x260c31d890d0546 0x225468b865912be 0xd7c33783cd1606) (w 0x8405e823b00f6 0x22b211dc7f70247 0x844e6831d1a5e 0x8611d8123017a)) (q (w 0x1abc385878d1755 0x9cc13f86d913e2 0x48e1518924817b 0x27c2c0848d0e5d) (w 0xbb45b9867518ce 0x2a5c3fc8c4115a6 0x27dc3a68a390ec2 0xa8c32688051022)))) (q (q (q (w 0x1d3462e8a968477 0x316224dc75713ee 0x8ee402823b13ee 0xc6c18c8b131361) (w 0x1cbe0c486d88e17 0xd9a3fbc1cf0cd5 0xcac48e489597ce 0x266a385c3050e16)) (q (w 0x202c3c68b7f0c8e 0x193425b80b70cca 0xc2418389b1114a 0xcac198891d1206) (w 0x2b4c11a866292cb 0x8d6326874f140e 0x13b424584a11681 0x205c59e8b730fea))) (q (q (w 0x1b843d582350e86 0xd9c616827304fe 0x239c426896f06ca 0x2474151864d0e16) (w 0x22044b28b13060e 0x84337835f079a 0x12242598cae8917 0xbb4332866301a2)) (q (w 0x1d345038a971882 0x122c3ab875913ee 0x19344a6896f0546 0x2c4c183891d0266) (w 0xd7c1e6888112ca 0x246a245c0210cde 0x18ec4d7470b84e6 0x122e010848b1206))))) (q (q (q (q (w 0xd7c24586d51361 0x23d2010c0210cde 0x492245c3311c1e 0x2a1a36ac48f085a) (w 0x157a3fac1c70b3e 0x246e1d48b7919fe 0x168c48ec5e11999 0x17842b28daa92cb)) (q (w 0x2a1e2b38e0a9467 0x2c0e436831910d1 0x3992589c4a10cc9 0xc644564b1b8852) (w 0x23a25b6c8ef1697 0x2e664538b7b8632 0x22b25d5c31911dd 0x15bc4674bb5940a))) (q (q (w 0x303e27389a297ef 0xea442187e51459 0x2fdc74485e104f2 0x28b618d88ef119e) (w 0xfc03f876f010d 0x39f40278411071a 0x1bc437787630dba 0x13ac06f85e70dda)) (q (w 0x117433a8db309ce 0xac43ca8a3912d2 0x271a027c3a90852 0x37e516808793d2) (w 0x1e240ef8a391b65 0x39c458a8a87035a 0x10464dc82af015a 0x27f2516c6590c19)))) (q (q (q (w 0xe5c21c49fd8306 0x33147154c23896a 0x2882617c3910b36 0x397a61ac4b71932) (w 0x316655185a9038e 0x3a9a640c13b0871 0x12cc5c84c998c76 0x3514360876c9963)) (q (w 0x1d8c5c886ed00fe 0x1b0627584e70852 0xe8c1e8842104c5 0x271c34f85bd0b8a) (w 0x27042b3856b1372 0x182614086088747 0x1f9a662c045022d 0x1ce304859f00e6))) (q (q (w 0x33fe40587c114f5 0x1fca68bcaa30b52 0x34be05686590546 0x150a6a2c4291869) (w 0xbb211cca7b0472 0x201c317862d1dbe 0x193461a4d4b8a7e 0x1acc73e8b9a9b17)) (q (w 0x10fc05d80b3039a 0x1f0429f862d0a66 0x12dc4058c2f0f1a 0x15c42cd83911442) (w 0x106c2078d089737 0x19dc307811f02b2 0x1d3451c877105da 0x196460387570eba)))))) (q (q (q (q (q (w 0xabc697807a980f 0x4f421c4d2f8612 0x2a1411c82ea9b4f 0x8e61c8852f0e9e) (w 0x202c3c687c1100d 0x201e2cd83910cc6 0x201a617c571185d 0x36ae2b882af015a)) (q (w 0x202c3c68c950881 0x30c4568a21096e 0x2b4078808b03ca 0x745f840c3855e) (w 0x7602881cb006e 0x188c31285b3075d 0x238647081de97e3 0x36e618283071121))) (q (q (w 0x26da3fac56d0fe9 0x2b72705ce2f1d0a 0xf45ad4e0f82fe 0x1bf407e4e198312) (w 0x23547568dae8dfb 0x28f42b685e112da 0x38be18c88a89b5f 0x168c50388eb1442)) (q (w 0x19345718e410eb2 0x36be6d78907050e 0x2e245e084571d15 0x1f2470687231ccb) (w 0xcc43ab875b13ee 0xd9c0a98e869cdb 0x3b245104e7398de 0xc1c18288ab11da)))) (q (q (q (w 0x12dc3ab8e729d07 0x39e4335896313ee 0x842818e8300f6 0xcc44bd88590c9a) (w 0x5346574e8383b2 0x3192743c64d15ae 0x3a0c707864d1c16 0x2b5a705c331137e)) (q (w 0x2d3432682eb0796 0x12843a78a070eae 0xa8c3a189f70966 0xc1c03d866b12c6) (w 0x383c4558e0b0a76 0x242419881d91d06 0x36bc4bd8957137e 0xc6445943cb8c76))) (q (q (w 0x281c6da8a21111e 0x232c1988bc5102e 0x19341e588b5119a 0x28f448643cb8c76) (w 0xf2c46889c91386 0x128452e43cb8c76 0x36406a85e70966 0x281c5c486750cca)) (q (w 0x1d644fb8a391c1a 0x2d0206ac64d0eae 0x20144fb8b8901e6 0x3ce250842b0cca) (w 0x27dc7068e391711 0x1cec2b789da94bb 0x19d440f881b0e96 0x19942598a5f0af6))))) (q (q (q (q (w 0x3cc52e880515ae 0x319c0bb86e10f56 0x140c06a8c6f06ce 0x356198864d0042) (w 0xf2a079c0410411 0xc1c45343cb8c6e 0x163c2cd8c8a94bb 0xd943ac8a0715ae)) (q (w 0xa240c94c8b850e 0xd941b385e502a6 0x28e43b0867516e6 0x36be32688051022) (w 0x22ca705c30511d1 0x6cc0f04e0d860a 0x7cc2a34e3985d6 0x202c4fb87c10cd6))) (q (q (w 0x19343318af9100a 0x2dcc24687769d07 0x28e43fc82ed0cea 0xa8c32689f70e9a) (w 0x12dc5ee8cac9d17 0x15fc2a24bdd82fe 0x1f8c1ce81c90bd6 0x1b8436c8c4b0cea)) (q (w 0x9d44fb8a390f82 0x201440581770312 0x19343318d331c82 0x103c2ef45458662) (w 0x2c7430781c90836 0x16742cf83468bbf 0x3034246809f0bbe 0xbb433a867703a2)))) (q (q (q (w 0x19ac3fc8a9705d6 0x28e454287710b22 0x1d643ae89f70e9a 0x196414383650eae) (w 0x32541de43478546 0x16761c88d448b23 0x177e23b82df19a9 0x84198863b10de)) (q (w 0xa140a98192963b 0xd9c6378d450f9a 0x39b41c883a906ca 0x21bc441887f0ad2) (w 0x2214410887510f2 0x54e32680210a06 0x1676480859d1125 0x1f364028d0d1021))) (q (q (w 0x54a2cec59d1209 0x84351863919fa 0x33f61e5863b163a 0x53c40f874b1711) (w 0x2884739819316e6 0xd9c63782850f9a 0x15a42298e6d06ca 0x21e4437888302a6)) (q (w 0xb7c442882110ea 0x1934010850319fa 0x18dc1e5863b163a 0x1f244ec855c829f) (w 0x21b20a9c75713ee 0x20540a747cd9426 0x1bf4510414f886a 0x395a37ec17f016e)))))))) (q (q (q (q (q (q (q (w 0x31bc1e08b87106a 0x1dac4028c67185a 0x29a258ec0410eae 0x33f61c889011a8a) (w 0x2404424894901a9 0x2352686c99f12d6 0x31643268dff19fa 0x1ca43884cfd8722)) (q (w 0x74415281c1040e 0x2e43bc873f0d66 0x32e42d385950162 0x255448380d90a8a) (w 0x325c67e885512ee 0x10a432680410722 0xc1447547119a1a 0x1c4648b871099fb))) (q (q (w 0x26746a2cdff1209 0x352388c711136a 0x224c412889d1132 0x2b7e56f8bc09caf) (w 0x1c4258ece8b1639 0xf2c31d85ff0c72 0x35c6bb4711829e 0x1ca46338c450db2)) (q (w 0x2b5a6bbc7610d9a 0x20445c08e738b1e 0x1e8c6bb4b818eea 0x2e0446a872904f2) (w 0x23e42b780411426 0xcd448388fb1062 0x3ada3d1c3310666 0x37fc5c08761169a)))) (q (q (q (w 0x10a46d48e570082 0x7545c84b818c9a 0x27dc3ca82bf13aa 0x38643ab85ad0b32) (w 0x23ac13c8b4d1c82 0x255448380d91426 0x34343d18b8110aa 0xf2c388863b0c72)) (q (w 0x316454e4711829e 0x20c42ba839117ba 0x19bc1988e1711f6 0x2e0612d87768f47) (w 0xc542d682bf09ce 0x390406c89d50cea 0x27dc3ca8a39140e 0x1d644a88905133a))) (q (q (w 0x9e45a68d290eae 0x234c15f49d58c9a 0x1aec39f81d1054a 0x32e43bf80b10172) (w 0x169c2ca8c9717bb 0x3642a280410722 0x227444c88a70852 0x1934451859d104a)) (q (w 0x16545ee4c599c1e 0x151421480d90b4e 0x239446f882d11b6 0x325c020864d11aa) (w 0x383c53448df8722 0x1d84718867494d3 0xef43b587751472 0x16543bc87670756))))) (q (q (q (q (w 0x21244a485450b4e 0x325c020864d12d6 0xe1465743ab8722 0xffc275874f0dce) (w 0x2a5c14e85a70e86 0xc2c03d82a31d06 0x10a406c8cb90162 0x325c46f8a690756)) (q (w 0x154c32680410722 0x1e8c62c89d51c1e 0xc2e2a98435102a 0x1d3c3ab84b31d0d) (w 0x27dc5c380b109ce 0x8ec46e829d0e86 0x382c03d82a3152e 0x24144ce804101b2))) (q (q (w 0x383c4b9885112a2 0x8ec2ba830a8477 0x20542a987a313aa 0x17fc31d8639086a) (w 0xef422b8b728477 0x310a185c775103e 0x1ac439682ef04ae 0x2e4422d43ab8d66)) (q (w 0x53c11d871088af 0x15ec658414f8796 0x2dcc33a8db30102 0xd941b38ad7170e) (w 0x28bc3b08a071032 0x19346c0879f0f2e 0xa940f040818662 0x27dc38c8b3d057e)))) (q (q (q (w 0x360c13f88050d86 0xcc43268d291546 0x18dc465423b81b2 0x18e44628081054b) (w 0x22ec414863b116a 0x53c01085df10d6 0x62439e414f8796 0x1ac61e88a7888b7)) (q (w 0xf2a388cc13150d 0x3ae21e5c0210bbe 0x18ec486872d9bfe 0x2edc1e5888b11a2) (w 0xd1c438414f829e 0x21bc44189450612 0x221c410887510f2 0xb7c55343479c5a))) (q (q (w 0x18ec010814f068e 0x21bc51e8884868f 0x16944f343cb910e 0x1d642bb8c070d72) (w 0x28e432c86750bba 0x20541a345a58eae 0xf4c5784347886a 0xf4e2978279038e)) (q (w 0xe4431d886f0ffe 0xc6c43688830aea 0xd1c0a789e9029e 0x381c0e38eba8d73) (w 0x241416f86391202 0x23923b3c63b08ee 0x1c4616f86390e22 0x15f40e080271745)))))) (q (q (q (q (q (w 0xe0c5e08a0b04ae 0xbac53d854304be 0x2a143738c870e76 0x19ac3a187470e9e) (w 0xc3403d86590546 0xe4429783d30e22 0xc362b781d90662 0x2c9c0b88d271559)) (q (w 0x9e40ec89fb0546 0xc2418d807b11d2 0xb7c31c899d0752 0x84186856f08ee) (w 0x82a186c0210ece 0x1ca415d83631a6e 0x1e4c15189f70ec2 0xc2421c807b0f12))) (q (q (w 0x15f616f866d0932 0x1b241b18c811629 0x151c3e387c50ec2 0x9e40e3857d0b1e) (w 0x15f621483910aea 0x22a42be831b11d5 0xb7c198883f140a 0x18ec18689b5120e)) (q (w 0x8423b86370d36 0x53c35c89e9029e 0x7cc1b1430d868e 0x2a143ad866b177a) (w 0x1bdc37c89f713d6 0x5fc05b8cad0dea 0xc7445541f38662 0x2c5c31c8bda868f)))) (q (q (q (w 0x1bdc4f58a85162a 0xe442ba80b7195a 0x15f431d88928afb 0x2c122bec31d0636) (w 0x23a40bf8cad04f2 0x1ae618e831b114e 0xf4c413457d8afa 0x7cc2ba831d1862)) (q (w 0xcac2be86b90722 0xc340a7830900f6 0x22ac75688a883e7 0xc74184807b1002) (w 0x7cc1e9c9e90c6e 0x23120f9c30d029e 0x22d416f86391a5e 0x18dc46583910c76))) (q (q (w 0x7cc0a7886b1192 0x2f1451b8b32861b 0x76c06881688afb 0x19ac54b827f04e6) (w 0x1d643a183631882 0x19641c8801d0472 0xa8c05b817f0656 0x245c18d88b30a5e)) (q (w 0x18ec31b88b51196 0xc2403d831d111e 0xc340f988c9029e 0x232c60d8bcc82d3) (w 0xc2403d88cd0c6e 0x1ae63a58b3c861b 0x27a40f9830d029d 0x36aa0a7c14f02d2))))) (q (q (q (q (w 0x15ac03941698c9a 0x28842cd8cfe80e7 0x178403988f10c9a 0x26ec4b688e883e7) (w 0x7ce2f0856b03e6 0xc364e18e41120d 0x22bc4538d171121 0x326418641f383e6)) (q (w 0x270c4da8d970b36 0x23b2388c35f03e6 0x27244db89bf1a2e 0xc1418386370e22) (w 0x2a5c72e8e7c8e23 0xd9c486827702ea 0xc6431d88af179a 0x15f453d859b11e2))) (q (q (w 0x207c3a587610656 0x17842b28609150a 0x1cec59883fd0ee2 0x196460b88171036) (w 0x14bc6308c87004a 0x1cec40b85e10cb2 0x2e623b3cc171036 0x1d9c4dd8db51906)) (q (w 0x1d9e60b8817140e 0x2b5c13b8b9b1b5d 0x255464c859b061a 0x18dc4e1897710aa) (w 0x53c0f880210a06 0x1dd63b3832b0cb2 0x1dd43d1c6371369 0x1cf41b247678ece)))) (q (q (q (w 0x1d840c181751b66 0x20144088a0f1472 0xc644558c83096e 0x18dc4df8d1711da) (w 0x272442c897b136e 0x1ec32c832b0ece 0x1c460a781f10e22 0x7ce182830703e5)) (q (w 0x7cc75c82dd02d1 0xdb40bf8a5c82d3 0x36546da88110ec2 0xc140b489bb11d2) (w 0x1bfc624416986be 0x281c3b88c030c12 0x207c40b881b0ec2 0x19642f08c170aca))) (q (q (w 0x3e41e041f380f6 0x180c3028391100e 0x1dbc33a836506ce 0x20444058a390ec2) (w 0xcac32c86ff100a 0x3e60f98eb900f6 0x18ec4828afd16f5 0x3e44dd8e0f114e)) (q (w 0x53c0b4807b0656 0x345c76140f98e22 0x26dc18288ed02d3 0x383c0b48c6483e7) (w 0x26dc0f9807b0656 0x3e638880f91392 0x23820b4c71903bd 0x19d401281af0662))))))) (q (q (q (q (q (q (w 0xfec3e48a391742 0x3304402828904ee 0x193456b8cb71466 0x6be2b285e10b36) (w 0x2c0a0f9c1770e5d 0x10a41c88d17186a 0x18dc31c888510fe 0x53c010864d1bfa)) (q (w 0xc1468b88d484ef 0x3ada144c33111ea 0xfee326859d1a2e 0x3a4a2cec3191145) (w 0xfec2b38d171bf6 0x37f416e82891c1e 0x18e413b814f0042 0x34ca144c0f90c76))) (q (q (w 0x8ee2d4823b02ee 0x8ec1fdc31911d5 0x241c2148da91152 0x18dc41f897710aa) (w 0x9dc326814f03e2 0xd9c6c1845a84ef 0x116e198864d15c6 0x19d441a84b31701)) (q (w 0x28e45038b7d057e 0x116c3ab875913ee 0x9da22dc3310c9a 0x9de07c82890c76) (w 0x1e5c4f58e8d055d 0x18ec4e1890d1b02 0x222c5db82dd0c6e 0x53c07c82771bfa)))) (q (q (q (w 0x2044ce42778042 0x18ec31c89b5120a 0x254442889bb0c6e 0x3e46fe82771106) (w 0x239207cc021029e 0x26842f0831b00e6 0x17840398eba84ef 0xb7469740739212)) (q (w 0x53c31d839100e6 0x1fca039c0f904ee 0x19641518239155e 0xea403d886d10d2) (w 0xc7421485670722 0x21fc184831b128a 0x208443a887910de 0x18ec31c80731bfa))) (q (q (w 0x14bc01080f9029e 0xc2454b807a80e7 0x3646c0879f0e96 0x40c01e8ae484ef) (w 0x228c0bf80b7003a 0xaec15c81db03ba 0xa8c11c87430dee 0xcc4184807b0cb2)) (q (w 0x25ac4a4890111ca 0x159c31c863b0a5e 0xa2618e831b0722 0x2f2301c2a31615) (w 0x1c3424c83631946 0x1e4c0da866d0ec2 0x2a1c58a87f30b1e 0x5fc05b801d169e))))) (q (q (q (q (w 0x20c447c8da511aa 0x23d432c860311f6 0xa24214830900f6 0x1a6c31d852f0636) (w 0x1cc1c885670042 0x2b467d407381f2 0x2b8c3ac89eb162a 0x18ec483831b1b2e)) (q (w 0x18dc31c89bf133e 0x2c5205ec14f06be 0x22a40bf80b70f16 0x2214483831d01b2) (w 0x18ec6fe8637107e 0x3e40a78073017a 0x365457140738042 0x385c421831b0eae))) (q (q (w 0x19bc1af863b120a 0x15ac31c899d0752 0x267205ec07301f2 0x220c31c890504ee) (w 0x2f44db8dfd0c76 0x3e40398637136a 0x1ce2e5814f0042 0x2f62b5896d11a9)) (q (w 0x364c6a3864d1219 0x22a07cc56b0752 0xa7c54b414f85ba 0x9de34d8808836b) (w 0x2402144c6a31011 0x198214fc8c5147a 0x2732301c4b30b4e 0x3ab4492460580e6)))) (q (q (q (w 0x15b44b688ef060a 0x1cc46785e100e6 0x1cc4e68073138e 0xcc4322890a8c13) (w 0x1cbe6da8b6c8e23 0xd943ac8a071442 0x270438880730c9a 0x233c304828700e6)) (q (w 0x273403989c700e6 0x6c4123460980e6 0x2cc09c86b30e6e 0x19346c58b410032) (w 0x293439c8e7d096e 0x36d42d184b71022 0xc1c47788ad0502 0x191c4d18429060a))) (q (q (w 0x21744bf89251216 0xcc4195807312b6 0x6dc51340198666 0x19ac1518a2b03c2) (w 0x242c1828925152e 0x1b0c37787191932 0x1794140885d11de 0x309c5e2867506ca)) (q (w 0x5d44fb8a390ec2 0x283c40288110306 0x7c403984b71442 0xc1c45641398c9a) (w 0x25fc6d7872e836f 0x2bdc6da471190ba 0x4e4388472f8502 0x1cc01085030032)))))) (q (q (q (q (q (w 0xa0476a40198c12 0x2884408876106da 0x1cc49281b702fe 0x4e600c832b0c9a) (w 0x18265e2852f1af9 0x383c397807316d9 0x1cc4e380190272 0x3f209cc6050033)) (q (w 0x2e0a302c17f016e 0x4e2388c13900e6 0x1a9c70f47378612 0x1c3e2de870e8ecf) (w 0x282a3bac1a31b99 0x159c550478b8ad2 0xe161c2873e8fe7 0x2d9a39fc33b1cf1))) (q (q (w 0x127467548278ad6 0x134620084d090a3 0x358a00ec3950039 0x3b4c55848df8aea) (w 0x8e62b3823891c3 0x344248bc6791831 0x9f43fa49458ace 0x7605a801c8feb)) (q (w 0x39ba4a8c5ff0e6d 0x1c441b2828100e6 0x32624b6c5ff0272 0x1d5c51c8925182e) (w 0x1cde2ff873712da 0xe9a4b9c0731815 0x28e44fb85e503aa 0x256c42e85a4874f)))) (q (q (q (w 0x39bc0e882a312fe 0x2a5c04f866b0272 0x1d34176811f13ee 0xa1c1b287570546) (w 0x249432c85ff0e22 0x1cc39b890b12a2 0x12d405d81428b4b 0x1d8c73e822500a2)) (q (w 0x1c5c38c872b0d5e 0x27c2c0811f03c2 0x307c60b86750366 0x19ac54b82eb05da) (w 0x27dc3a68a390e12 0x16944b687570eb2 0x256c4bf82a30cb2 0x1cc485892510ba))) (q (q (w 0x254439b85ff0e22 0x196471c866a83c3 0x18ac15d42258546 0x17fc4b981388b4b) (w 0xcac306413983c2 0x28e46708b3c83c3 0x1d0430245e593ee 0x55404f82208e23)) (q (w 0x1cde40a89b88e57 0x10a421a8c350722 0x193432389a30e83 0x242c5c189cd12a3) (w 0x1cc0db80730662 0x25424b6c32b124a 0x254603981b700e6 0x7fa4b9c5531931))))) (q (q (q (q (w 0x14fa0ffc07312a2 0x1cc3a049518b4e 0x22241658bb48e83 0x196403989cd0e82) (w 0x345c39b4741924a 0x3a240ff874093ab 0xaac11c474180e6 0x37c5fb89b9009e)) (q (w 0xb2c4bf895b10ba 0x9e44d186591112 0x233c5a687590eae 0x1c64208404f80e6) (w 0xd941b382731cfa 0x37e039897f10ba 0x10e41f285970d81 0x2a146a58b791b66))) (q (q (w 0x1d343ca8a3913d6 0x222406f87570eb2 0x19644bf895b10ba 0x26e41c883a90852) (w 0x28c458d40df80e6 0x27a41d180df0cee 0x10d44d1804f03e2 0x4e44e380210cde)) (q (w 0x196444482cb0562 0x39bc32380731382 0x24944b987411816 0x13e039896d03fe) (w 0x10a447083991721 0x39d45c440df8db2 0x275439e41ff95fe 0x39f437780df03fe)))) (q (q (q (w 0x19dc6d98ae30bce 0x28e43b0878d0cea 0x2014408880b13ee 0x12dc51081750306) (w 0x217409c843515ba 0x1934039897f12b6 0x1cc4e081b701bf 0x10fc00a814083ff)) (q (w 0xa9c66c81250176 0x15fc2768429144e 0x1c143f085eb0792 0x1b7403186d90f4e) (w 0x19d433b8ae304aa 0x28e43b0870d0f1a 0x60c40288111016 0x2b7425b8a2102ea))) (q (q (w 0x193401085030272 0x21740ff8553036e 0xba4039897f12b6 0x1cc027890b12da) (w 0x2db421a89d48283 0x13c485896d01be 0x9445d240df80e6 0x19ac569867515c6)) (q (w 0x27dc3a68a390ec2 0x5d40c188051022 0x193409c8add1442 0x1d340a641ff8546) (w 0x8d440281930eb2 0x2a8c699827f04e6 0x20544dc85a91a52 0x10d406f81ff16da))))))))) (q (q (q (q (q (q (q (q (w 0x2174010850312da 0x242c151864d12fe 0x5044928073009e 0x29ec11e854281bf) (w 0x1bbc51587030f7a 0x2a5c6d98c291cfa 0x1d0c40b836706ca 0x8e42b383910eb2)) (q (w 0x21744f489b90a5e 0xc744568a2d12fe 0x2494151831b11de 0x1cc09c89c70612) (w 0x2ec0c181428283 0x12d402986b30dc2 0x17ac3bb87dd0fc6 0x7442c0811d023e))) (q (q (w 0xbb433a867702ba 0x2a5c33587f915a6 0x27dc3a68a390e12 0x4e461b87570eb2) (w 0x1c743f1414d8546 0x96c2c082250bd6 0x28e43358ad30cea 0x60e15189f70e9a)) (q (w 0x13b456984291d41 0x17ac1e485810afe 0x8920c9c6750cee 0x64c40f874b0ea6) (w 0x18c3d587e30e36 0xd940ba82730dc2 0x60c3ab89fd06ce 0x256c42e8503029a)))) (q (q (q (w 0xc744568a2d12fe 0x2494151831b11de 0x1cc01081390612 0x242c06f89cd0282) (w 0x86039896d009e 0x72c1ce80330d7d 0x1abc03180bb00a2 0x27dc11287170e36)) (q (w 0x87c10e87570eb6 0x1572019c2a315a6 0x399a013c027004a 0x2aec434404f8ada) (w 0x50631d888881bf 0xabc065863b1329 0x26520a0c1410042 0x15a4742414d9402))) (q (q (w 0x150c3e186648327 0x21fa0e8c5690a5e 0x11cc04141ff94d6 0x33541e540838cde) (w 0x8963ff84710aa6 0x119c43f84e11a01 0x33443442358662 0x7e424c84b10896)) (q (w 0xcc411a863910fe 0x1ffc112888110de 0x11c411a888083f3 0x154c1e586990c96) (w 0x1ffc0fc888b10de 0x21fc70880de83f3 0x37e238888108ce 0x21a41848e5510e1))))) (q (q (q (q (w 0x21fc06f888b063a 0xcc423884671102 0x15ac6a340df90de 0x21fc04581cf0752) (w 0x21ac31b88850c72 0x340c43442258c9a 0x1f7c40f87611872 0x335431c888110fe)) (q (w 0x21bc1988225110e 0x89606f81f910d6 0x18e4441857d10fd 0x18e40ff423584ee) (w 0x21c432c82351102 0x222c5b28309110e 0x37c31b8885044a 0x21bc19881f910d6))) (q (q (w 0x504010887d1112 0x28f42ef899281bf 0x23fc337835f079a 0x7e431b899083f3) (w 0x367c32c87b083f3 0xc2418d892511c6 0x26442b281af132e 0x205431b8993131e)) (q (w 0xf340fc88c31bfa 0x19bc1af88ff0662 0x280401080df0282 0x9e4694414181be) (w 0x82c1db860e83f3 0x2a1439187710a8e 0x71c3ac875b0eba 0x5040a641ff8b3e)))) (q (q (q (w 0x233a06fc0df0042 0x82e06581418dd6 0x89643783311915 0x1264182896310e1) (w 0xcc40fc886d0896 0xab431b88851106 0xb7c43782dd10d6 0x2d3211ac471059a)) (q (w 0x15bc509886d02a6 0x21fc44283a903b2 0x89444386390c6e 0xcc416e886b046a) (w 0x54e16682df10de 0x31446788c6f1c25 0x207c40b8761140e 0x8943ef8ad4844b))) (q (q (w 0xcc443c88751042 0x19a2112c88110de 0x18dc1e5423593c6 0x1f7c76e42558bfe) (w 0x1d5c3ad8a390e46 0x21e443a8821169a 0x220444287cd0662 0x220c12a88870c6e)) (q (w 0xb744358153044a 0x54e16682df10de 0xb3416e825510d5 0x15a4736422585be) (w 0x220c5c78637110a 0x21ac43c88751042 0xb34437833105ba 0x95616f81531116)))))) (q (q (q (q (q (w 0x95411289e9110d 0xb7c43e81531116 0x1264205852282a7 0xbb2112c6690c1e) (w 0xa8c33582eb158a 0x168c4778305124a 0x136c2ee82250b42 0x281c3b88b730cea)) (q (w 0x27dc3a68a39074e 0x2b8c3ab87590eba 0xa1c198897f12b6 0x19bc32f86ab0c9a) (w 0x149a112c35f0bfe 0x67c26587571922 0x1aac11288ad06ca 0xd7c1e683310cbe))) (q (q (w 0x15dc14385ff0cde 0x89452789cc844b 0xd7c48583cd0196 0x234c57f42258cde) (w 0x15a473242558a5e 0x1ca45b986750bd6 0x15e44fb87c91472 0x2e1c4ac88051022)) (q (w 0x346424c84bd098e 0x31bc0ba80630fc2 0x21744ad83671cf6 0x242c1e6833112fe) (w 0xb6c04182250cde 0x22241658a6f06be 0x37c0108153132a 0x126422540638c9a)))) (q (q (q (w 0x18c3ac8a070cca 0xd7c16d80830196 0x54c444864d132a 0x23bc5a5802101be) (w 0x242c1988a6f03f2 0x37c0a988890596 0x244c4f240638042 0x7ba156c41d0d3e)) (q (w 0x8b466e858d04d6 0xe6668c8994845b 0x7543bb8dd3181d 0x2b2c2d682b915fe) (w 0x281c5b986750cd2 0x1d5c3ac89f71472 0xcc442f895b169a 0x25642bc8ed70c9a))) (q (q (w 0xe6424c84bd098e 0x8944e382ad139a 0x20c337890b079a 0x26e44ca80cb06be) (w 0x271c15689cd00c6 0x29bc04183cd044a 0x222406582cb05b6 0x8406f8153132a)) (q (w 0x1de2010c66f06be 0x1324203406382d2 0x19c42ac40838d36 0x30606087b681bf) (w 0xafa0a9c4bd1c51 0x3644fb85e51d82 0x26446ff8ebe82d3 0x230c31d88ff0c6e))))) (q (q (q (q (w 0x53a112c02100e6 0x159c6c982ad839e 0x18e44c888ff1316 0x3c44c786370c76) (w 0x896010822500e6 0x36221ccc5a915d9 0x2fe21cec33101b2 0x2cec73f810103a6)) (q (w 0x20443e487610d9a 0x7445c38395100a 0x7460bf80410c9a 0x179c5c88d5b16e5) (w 0xe8e3e48a390ab2 0x40410381d301ad 0xe8c37a871f19c6 0xa140e884a50972))) (q (q (w 0x14bc0bf8b2b04ea 0x7461d480410ad2 0x20d430585a71ab5 0xe8e2ce8eb2840f) (w 0x2cea1d3c4e11aa9 0x20443e4876117ea 0x34c22e43c9900a 0x1de465581f50d66)) (q (w 0x20d4305853d0b4e 0x7240bf83c90cc6 0x198a0fac3a90382 0xa1437b8a07040e) (w 0x19346a98b5b0202 0x27cc1b3420782fe 0x24021e4c33115de 0x23ec47c883103a2)))) (q (q (q (w 0x7460bf80410792 0x1de415c82a70d65 0x16543ab860b13ee 0x34cc1b388110b4e) (w 0x212419888df03b2 0x7040e4817f1202 0x20c40fa41c183a2 0x74432681c11bfe)) (q (w 0x25ac69888fa8383 0x23e20e4c40107fe 0x15a41c0837f15be 0x37fc54e41d18082) (w 0x7240e881c10746 0x15a4297855303e2 0x18e4010864d0326 0x36410341c18c76))) (q (q (w 0x21544bb899f120e 0xcc406c8d5283a3 0x7420fac9091342 0x746020863712aa) (w 0x241c19881f907f5 0x7460e886371152 0x252447c839d1299 0xe0652988aa840f)) (q (w 0x8431d863903a1 0x39ac4d041c18382 0x1e5427441d1935a 0xdc01e83a38eae) (w 0x169c2ca81db03ba 0x34cc6c98d5306ce 0x22d406c83a90662 0x72441488bb118a))))))) (q (q (q (q (q (q (w 0xe8a1e4c52f0ace 0x169c2ca81db03ba 0xcc46998d9306ce 0xdc01e80d90752) (w 0x2684484895710b2 0x14bc2b381c903ea 0x72416e8cd48393 0x223a0e4c1af0792)) (q (w 0xe020fac47114a6 0x11c40fa82dd19aa 0x11c40d781c902fe 0x231c0c683c88393) (w 0x266c1988a3a83eb 0xc455543819202 0x155406c8d5311ce 0xe0473589030662))) (q (q (w 0x74616e817f03a2 0x240445185551d21 0x240c2aa8c628703 0x23d418388928747) (w 0xe9c1d143c98662 0x2a8a1c0c3c90702 0x318c06c8925036a 0x6344cd8903060e)) (q (w 0x840e8838117ce 0x6bc01081f5036b 0x38ba0d7c0210392 0x8ec69988eb02fe) (w 0x25dc4cf89070b36 0x335431b89bf10aa 0x726152847105ba 0x231445a84e118ad)))) (q (q (q (w 0x38fc4d541d1918e 0x6d42cd8637120e 0x6bc0e481d10042 0x18ec0e082250042) (w 0x1ecc1df41af8c72 0x12743cc41b58a1e 0x1041ce41c196ea 0x1e8a0e4c893114a)) (q (w 0x267431d89051bfe 0x361c59e41d18042 0x20743a5877d03eb 0x385c06c8bc5103e) (w 0x26d41d4863b120a 0x11c466a8637136e 0xb744ce864d0cde 0xc1c6ce8924854b))) (q (q (w 0x26a42708e6b114e 0x8940e888c9054a 0x6bc31c899d0042 0x74613c8b2a835f) (w 0x27dc3918c471895 0x38643ab875b03e6 0x35ec0ea83651aa6 0x402152c0410aea)) (q (w 0x1cb44d24381960a 0x8431d890d073b 0x18ac35c43a3835e 0xea4598857d0fa6) (w 0x335431b89c91386 0x28fc4d843bf88e2 0x243424580d9077e 0xe8c46882dd0c76))))) (q (q (q (q (w 0x26ec1128021134a 0x27dc67741af835e 0x18e40d742259472 0x20740c68248835f) (w 0x9263268c2712de 0xc321d1c815035d 0x13e14385a3009e 0x33f451e830511a9)) (q (w 0x5fc52b404f809e 0x364c31c89a0861b 0x26fc484856f03b2 0xa04706404f809e) (w 0x19d440f876115c6 0x232c45a85e10662 0x18dc326804f119a 0x1d6c3b78590809f))) (q (q (w 0x15bc1d4817f06da 0x241c48088930082 0x1de42b78c4e877f 0x3641f284851292) (w 0x179c15082a71596 0x1d645038aff1712 0x27dc769875b0e46 0x2b8c3ab8a390cf2)) (q (w 0x2d6a150c33104f2 0x22a406c804102fe 0x2dcc33a82a1107e 0xcc457187571472) (w 0xefe3268279077e 0x23ac46a8dff11c9 0x1e540fa43bf877e 0xd9c3ab81f593ee)))) (q (q (q (w 0xcc406c83a902fe 0x232c45a88c5111e 0x18e45098a53077e 0x18ec238804f0c6e) (w 0x13e1d181af0042 0x24246ff86391d61 0x284c52983be8797 0xf2a1dfc4710c72)) (q (w 0x2cf441f43cb9d5a 0xa1c571875713ee 0xf2c48389bf0546 0xefe31b832b077e) (w 0x294c4fb830d111d 0x11c431c88c5167a 0xcac1df88b50546 0x8402789250c76))) (q (q (w 0x2f2027c3a3035e 0xcc469d40bd8bc2 0x2c1a05ec64d017a 0x22a419880d902fe) (w 0x2f44838d97107e 0x298415f40bd86be 0x22ac19880d902fe 0x163c05e89091342)) (q (w 0x18e405680cd0a96 0xc140e782af0c6e 0x3c40a7828905ba 0x3640fa40bd8c76) (w 0x242407c890083eb 0x149426d873f120e 0x8640848047011a 0x153c2238321049a)))))) (q (q (q (q (q (w 0x18dc31c80cd0a96 0xa2416e81cf055e 0x11c431d80f1029e 0x18ec05e892511ea) (w 0x6bc010835f009e 0x14d42ac404f8746 0x103420c8d14817b 0x15bc0e081b513de)) (q (w 0x26aa0dac4e10752 0x7064cd89031bfe 0x1f244ed82a117bd 0x28446aa875713ee) (w 0xa7c4d0899f0ade 0x6d2126c901133e 0x240c4838041031a 0x22d447c88311202))) (q (q (w 0x92419883350666 0x34d412681c0836b 0x7041d380f1036a 0x18dc07881b51a6a) (w 0x6bc01086390c76 0x3143ea41b5809e 0x9362df85488493 0x143214fc3071129)) (q (w 0x3640a7829f039e 0x3c44cd89030662 0xa8659a82ae853f 0x19a450884b10791) (w 0x1bdc37c8a070eb6 0x185c10c80310206 0xabc056854b0b1e 0x63440482dd0d5a)))) (q (q (q (w 0xd7c31d866f053e 0x2aec452429f8c72 0x27dc16e87571806 0x266c48182a3167a) (w 0x1fdc0a7430d8656 0x1d5c27089f71202 0x3c41868a111aaa 0x249431d86390656)) (q (w 0xe8c02781b5053e 0x2342027c1af0042 0x18ec31c890d073a 0x3e20dac04f0042) (w 0x243419880f1055a 0xa244e440f98c76 0x269431b89c301f2 0x13c0d781b50042))) (q (q (w 0x73c15f40f98c72 0xcc406c86d3029e 0x3c44d2863b121a 0x3e40da86391362) (w 0x107a027c021009e 0x2d2a07cc6cb0f0a 0x6d647781af82fe 0x1d840698d6f0615)) (q (w 0x1042ba83671aa6 0x2a8c69e87fa853f 0x840208361036a 0xc2e0fc8ed4836b) (w 0x3b540e8c1c703a1 0x26e42ba89cd036a 0x13c01088cf0082 0x233c4dc89cd0616))))) (q (q (q (q (w 0x37c4b441b5809e 0x23bc55188050f92 0x14bc16483a9060a 0x3a2432289c10ace) (w 0x18a06fc04f139a 0x179c29f81c3071e 0x159c6d98b3b1bee 0x7ac2b140638a5e)) (q (w 0x139c2ec80631382 0x28e43e08b730cea 0x2a8c402880b0f92 0xe2418288ef0b52) (w 0x19344bf895b1346 0xac40f8804f139a 0x3146ea87b680c7 0x191c03141eb855e))) (q (q (w 0x6d402789b901be 0x15540bf81b680c7 0x27344dc8ed50042 0x37e02780631216) (w 0x121422a8c89053d 0x281c5b98835170e 0x354c3ab87591472 0x104195864d06ce)) (q (w 0x25fc42e80211346 0x23bc0d78647036b 0x26e44e6802103f2 0x13c06f89250656) (w 0x169c2ca8b1c836f 0xe4406a8545192e 0x35673485750656 0x7e447781af0369)))) (q (q (q (w 0x233c01089b90656 0x13c4e680df124a 0x1d5c60188ac83f3 0x11946e9829f94a6) (w 0xa8c06a899503f2 0x8446781b71216 0x217c4bf885d12b6 0xcac02789b9139a)) (q (w 0xeaa06ac0df124a 0x2a8c27580b10172 0x32245b986751506 0x1d3451c89eb140e) (w 0x10a432687570eb2 0x281c5518baa836f 0x28dc28341f98eb2 0x159c68b873d1b66))) (q (q (w 0xc2e09c864d0a5e 0xd9c1b281891d4e 0x25fc42e81f9185a 0x326c45681f10656) (w 0x13c4e680210722 0x8ec616845a83f3 0xcac06c8081036e 0xe4464b8c9b0272)) (q (w 0xd9c2d3849a836f 0xa8c195864d1a66 0x1e9c276873e8477 0x20d439e86b704a2) (w 0x60c4028aa30c06 0x4e4195864d0616 0x28e46d9818284a3 0x169c2ca875714be)))))))) (q (q (q (q (q (w 0x6241288e4115c6 0x242c0db823b02ee 0xe4464d8c9703f2 0x21744ad80210272) (w 0x2734195864d12fe 0x2a420dbc1f1009e 0x8a4033835b01da 0x79410781bd008e)) (q (w 0x3b615780c50f6e 0x9bc14a8a55138d 0x21744ad866f01da 0xc82076c9a312fe) (w 0xd7c16480ed1576 0x2734195802101e2 0x249406a81b7132a 0x13c4dc850301be))) (q (q (w 0x12342dd40ed8c8e 0x2b5c5c38c0316e6 0x1d5c40c82ed106a 0x27dc3a2874f140e) (w 0x7e6195864d0e86 0x268c2328225053d 0x242c15181f9167a 0x3540db899501da)) (q (w 0x140c06f89250656 0x217c4bf895b0042 0x35602789b9139a 0x23bc4d18e6b13ad) (w 0x3544d7864d0732 0x13c01089cd1372 0x37e02788cf0c8e 0x38e62e89dd01c5)))) (q (q (q (w 0x1bbc2d3849d0132 0x379456b8b8716be 0x1d3451c8a070df2 0x114c3ab87590eb6) (w 0x6d451d8a111aa6 0xac406f89250656 0x26e4326897f12b6 0x3544d7818d139a)) (q (w 0x13c01088cf0082 0xcc451d8b4a81bf 0xe6447780df1216 0x26e43268021119e) (w 0x13c06a89af139a 0x1934506802081bf 0x22b41648aba81db 0xcac07689951476))) (q (q (w 0x26bc4e68063124a 0x18e06f804f01aa 0x249411d84df1aa9 0xcc42aa8a3b1daa) (w 0x26bc0c680631216 0x256c01089b901aa 0x18e02789cd12fe 0x6fc10081b30485)) (q (w 0x16b409e877f0d76 0x2b5c5c383150c16 0x1c8c0818ce301ab 0x1d6c39a8a070df2) (w 0x2d6c1b680d30eb2 0x25fc42e895b02fe 0x844d18041139a 0x22b43238279009e))))) (w 0x13c18288ef060e 0x6fc04f119e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853459),(5,128657491853475),(6,131952268165232),(8,10920940892388331929605),(12,9298239946887560601665),(14,31435797993660752312082437),(16,8523358232),(19,1612345848116297735),(25,132067509583170145673071515024627125309753549278815292512293502982),(26,10330559509787811454981),(33,9740061028098951421956),(35,10201727113),(36,7969822194543208087700),(37,11275534473),(39,138555176247361),(42,1582216129874555527191914881269764),(43,25942680003083386629978382538154258800297690316804),(49,138553766961217),(53,869292046204256390),(57,136897721180225),(58,95668115996806),(61,16711630906),(63,1477237857080344593),(64,21104029989327941306759651145979994118),(65,9335174022963675201749),(67,139104865788016),(69,101166412513432),(73,9445818464107209826449),(81,130869245464505973024653331),(83,121506639339669),(84,117659959255191),(85,117108324352147),(94,13208364211565901963334),(95,12349284499),(96,1117009816449130645),(97,5030604613860946941085806540529689),(106,19084228491729646792612896938249883252259604625297167572058116),(107,1764762774112797123438590556241924),(111,9298001286896521568321),(112,10256777031044749778962),(113,1287466639425245623405592861647354564599620286226613772378754638864402),(119,963870386419851410),(121,10920940892388331929625),(123,1711436585126035539),(124,2271867584580155762065474714730502),(130,55617081717386495095152791),(132,10805747849),(145,12482699315),(149,1013430326977323167),(156,69826572361793),(160,136349710712872),(163,1884359),(166,136351791128660),(167,136900540416152),(169,1117021365549637845),(177,4381530368342877960579801465110664),(180,1022608295221289510076091392025),(185,15385147566806989971524),(188,108211478892378172973981734),(193,8376949639954488399999990738903080),(197,10330613552982870114321),(200,977398777151930452),(201,4612235514213554298921),(213,5192853998051396058752934149816464),(215,1116987819706032153),(221,124825206662251983023669283),(224,69521499733056581682929689),(228,37222075666801189198532569221998805017),(230,163421384845592134983488684036),(232,31435797845041965414219784),(239,10846928735012546469922),(240,139096744271935),(245,9150544428447919579288),(247,1035927981531660455),(249,118477608307068424572575750),(250,15237402456538739040281),(255,97020466456664539434164265),(259,4543789644565599132658183329488904),(261,136353737285672),(267,1076461477756739720),(272,212949262803023434589264822288),(274,1022603762376686800910435180599),(278,71335294362908495644524707),(282,208922578231388),(284,8458066893225898679792726897475629),(292,1008923425392205920),(294,132506520756420),(298,302088503152099495923960660009),(300,108202919607636519910105135),(303,107598235323386772274356229),(304,105015240040582),(305,77380624486822979907141840),(315,1139547610292166825),(324,1121528813736173737),(327,1085464828318040198),(328,1085473624947933318),(331,5192925790412318415673821322543249),(334,28412966877252667945926681),(336,125908645748920),(338,137487037547818026955461063007711600492550),(342,136900540301351),(361,132504104542374),(377,94905288805022433112514586),(394,208915598762029),(399,11252811141231138619396),(403,1441187618846269481),(412,119686534117683002794442758),(416,1121517267924459668),(418,869299743993495686),(419,139104327958556),(422,869299743725060230),(448,19647332181193240051105800),(450,250093812170447533423001124868),(451,108312768168070),(452,1753287),(460,309521885785522502704942096409),(463,11953940565911115702276),(466,15302492357),(470,1144037465621446814),(471,1144045712696983726),(486,139653010686105),(489,626472923959854219410339602457),(490,38388006967749042118598741),(491,129203489095814),(493,128657491853447),(494,3320801272524366372887),(496,7971828805501675551770195547144212),(500,128452353245149422426816524),(504,1153060609002873044),(508,15369609357),(513,12581233460404688822340),(514,94568872820780),(515,9445872501804106449109),(516,1581114),(521,37783433354955438108090404),(522,72544035643022041215148086),(530,123159329734800),(531,131955422757008),(537,14757800630218742456338),(539,107598235323379625314517013),(555,465527381592427747897075036471949531414534),(584,124826092304153396034289690),(591,12987079838376621506589),(595,123159530209376),(605,2150173130585465956269840052797468),(609,9335106469518751998149),(616,18445188629502782599727253331441336326),(617,1135030266232471708),(619,9298154428528259072029),(620,13577312604388730871856),(622,2150175607069896720337866078683142),(630,12913153249393756520478),(631,12913288357932669026334),(632,12913288357382577635358),(638,1144037465621479582),(639,1144036915530088606),(640,1144046262788374702),(643,13208337187768711389231),(644,13208332683068834242601),(668,14905446649199623692322),(680,12819226787),(705,136903493230745),(706,1022575348745992497062811754541),(713,65288746528717261757423752),(722,1396183508611162134),(727,14093884496544365240375),(730,1117025214645616684),(732,1117023015085490349),(738,139104396026052),(739,869290396399902854),(741,1876053),(742,1117025214645706970),(743,89464347776934416151093256),(744,1135039063399366828),(747,572025878663061589),(753,108203030288100962167349295),(757,13503521126143666995246),(758,13503584177088541573166),(764,1080995317913796782),(765,1076457628526428294),(766,9187491964736656031880),(768,4169428086951154196500),(770,10330559522981749661718),(772,2576168111189487145892564622147646),(774,2072634),(783,37783433354950489835978820),(793,1927607717301207090),(811,1720444883154198590),(821,1396185707433091110),(825,12654930360857413599273),(828,210015244378174),(834,9482747944760381505580),(841,1157561452132696160),(855,14499438098204019703812),(856,9445877012551230595277),(857,14647012050793696116740),(858,14794586003383372529668),(861,15089733908562725355524),(862,9371810715761507786807),(865,14610172612439680614406),(866,2892119),(867,3481897),(868,3514709),(870,3547417),(871,3318025),(872,3350793),(873,11474446824332170084374),(874,10404346509174138716187),(875,129660245848911147956273160),(876,14462598659850004201478),(877,13577312600539970150445),(878,14794640053176776130566),(879,257522661737771761182796259363),(880,15089787958356128956422),(881,129661279064764051601522700),(882,130568490019389275818967082),(883,1878068121400131634),(884,1896082519909613618),(887,3252503),(889,3350807),(892,3449113),(893,1481701871268839432),(894,37783433251352851240919062),(895,1711436586065731685),(896,3219739),(897,1860053722890649650),(899,3350811),(900,3416349),(901,517249968732870609721648218416342255255558),(902,3547421),(903,1085497817693896828),(904,210469454010727375066166927382),(905,3481929),(906,136350851711122),(908,3252519),(913,3449129),(914,2039934),(916,3547433),(917,25994783057009696403808272),(919,4686036006802416975917),(920,3350827),(922,3416365),(923,16644735076),(924,3547437),(925,3481959),(926,2271823009066154195719340926566406),(930,3449143),(933,3547447),(934,3383611),(935,3416379),(937,3547451),(938,92369849565224),(944,3547457),(945,14499618272979467206722),(946,3252549),(947,136904298733721),(948,11437553339481406758953),(951,3449161),(952,3481969),(953,3514697),(954,7121204404911619604625),(955,277332120402588647808542720046),(956,14610298737421724516418),(957,14093884496544566960190),(958,3514711),(959,15053020595190753755202),(960,139648849559678),(961,125355198398564),(963,89070912028700),(965,13208364209366676987945),(966,3449173),(968,4612172453921891262489),(970,3383639),(974,117658617004118),(976,116559105376340),(980,105563989098560),(986,3514721),(987,16644325522),(989,89070643593240),(991,15385147566807795408932),(992,3449189),(993,3121509),(996,3383655),(999,138549337931900),(1000,13245334262555582586950),(1002,123156175143008),(1003,1053962173263904832),(1004,11437445230550361497641),(1005,14462751817976563679278),(1007,14093884498192760496190),(1013,37726427276999447647827781619569840230965583069188),(1014,999917878961684614),(1015,279807093712985200343967465501),(1017,3984960646214058680358),(1018,4685981958111746170921),(1020,1396148323769245737),(1021,10920927381589718278152),(1022,129660873038216801711955976),(1024,38386531012023421044498457),(1025,76468358412668694836879392),(1027,37783433377475086116364308),(1028,140754200338601),(1033,314470925933356867184874709021),(1034,1876180),(1043,4686036006804967432279),(1050,208915598762085),(1051,837765198806908986),(1052,2080894),(1055,16710942806),(1057,124826276857169123924820030),(1059,89464347821972611783745544),(1063,10957874945921974403120),(1064,563003285842878534),(1083,111225344855152482161369129),(1085,1148524020670529670),(1098,11806925099256913575961),(1101,2810197),(1103,12618144960201368461334),(1115,114860497212369227316109332),(1118,1531274456545263621),(1120,12101573075742717829188),(1134,38385571736276898901295112),(1150,1148522920890466438),(1161,1139547061341757658),(1162,9335079445721561866444),(1163,519972560441762195103254696592496673292294),(1165,33249297426088229970690070),(1166,38388006967749042185756720),(1170,1523770),(1174,16644579452),(1176,11806425167262682292249),(1186,3800484193329771855908),(1187,16644014144),(1189,1582191373794258791633498526580740),(1191,106179065807071620372715647736749119029252),(1192,107599010100150317097787460),(1193,139098421985304),(1196,136355147104460),(1198,136902083592256),(1200,38386604771975919095193620),(1202,38388006967746843094941741),(1208,828762940978290711),(1210,1157562006384918624),(1212,10330460425648139870216),(1214,37783433377473436244942930),(1216,1157562001888378944),(1218,57430765657765662059315344),(1220,7121015222936715845657),(1257,12986944727088997072925),(1260,1396170314471628838),(1263,208915598770235),(1264,9445818464106471301265),(1265,1876077),(1267,2150158270771006118228631549427716),(1268,16980517093),(1269,3416405),(1270,3481957),(1271,4685968447862754517079),(1272,25942680003081725013854013281011702741382419578886),(1274,12282175636),(1275,3383607),(1276,2629943),(1277,31132238197548901095252000),(1279,828759099802067089),(1280,14295695513),(1281,14295687321),(1283,3416445),(1284,3121473),(1286,37783433305407044301864985),(1288,1441205211435089945),(1289,16175112365),(1290,63144820948320800601846590331817443373),(1291,1711498158918287452),(1292,12987070831177568092189),(1293,208922041360492),(1294,12544348967910376710164),(1295,89464348038150891455676424),(1296,1711436586065502237),(1297,990910679572750483),(1298,3121467),(1299,4612235511464171552818),(1300,1441187619047448601),(1305,4686036006804967432240),(1306,12987079838376689066016),(1308,3383679),(1311,38386973832963681820024854),(1312,314473646385435442063478226985),(1313,3121521),(1314,3726679198787797491737),(1315,4612172460518827106333),(1316,4612235510914550038560),(1317,1896072622425800721),(1318,4612172457769041264672),(1320,3468402264857574424596),(1321,123709555384477),(1324,2398355982999064150038),(1325,16711606420),(1327,2150158270771006118235229424582662),(1329,14093884496543291498551),(1330,2548009),(1331,38387896215219308503482400),(1333,572019281996030039),(1334,1711437685778554909),(1335,12416393256),(1336,1157541660923265108),(1337,7969952807728494854280),(1338,954858789118541908),(1339,1139547609419489464),(1341,1603340847884836949),(1342,4612235510914549547037),(1343,869289847181066376),(1344,1053968221517553861),(1346,3416421),(1347,3800484190580992426004),(1348,4169419077552741654569),(1349,1053962173935091798),(1350,869295345141883030),(1351,37783433354956538223755349),(1353,2924885),(1354,1153060609002799309),(1355,1396185707433091094),(1356,65288783417701809146478736),(1357,1607853794636169308),(1359,229256563753019),(1361,1711437685778587693),(1362,14295572633),(1364,128658230165717),(1369,1085473625417785480),(1370,12101532543345400250376),(1371,3137917),(1372,4686036011753105244222),(1374,14093884496543493054526),(1375,9334935312384631013440),(1376,4686035995258887225412),(1377,11585104753182225391642),(1379,34155881083312060976439332),(1380,111225861386506744800010320),(1382,1148557009375551696),(1383,4686036006804966973481),(1384,1720444882952634419),(1385,11585127269531094761514),(1387,208915733127276),(1388,111225344855152483302244369),(1389,1744450650320982405170890815881220),(1392,255045572327589054522597621764),(1394,1582191373794443236556237485244420),(1395,1031445275444158669),(1396,9445602264932320223377),(1397,9335174021313602289812),(1400,89464311135655545251635236),(1401,114861087508179586827198500),(1402,210564866326620),(1404,4612172442925231693872),(1405,4686036004055584038967),(1406,4612194960923368546349),(1407,11437445230550093021225),(1408,940942028867007175288410570788),(1412,3514649),(1414,9445818463005819019433),(1415,1261030437799796756),(1416,10330613552983138574356),(1417,1711436586065551445),(1418,1531279404482338836),(1420,12544240887016877957140),(1421,1540287703718486101),(1423,2924841),(1424,21103462062050184341684463836409978886),(1425,1337604827618082848),(1426,257511175503540295367609548808),(1428,10330613577173199724569),(1429,31434469602905265302405128),(1430,11843273600171703156777),(1431,9445602261634255159359),(1432,13208440776058035019846),(1433,13208440776058035019863),(1434,125908645748885),(1435,12986944727638283100185),(1436,14056905430107817787460),(1438,11437373172956055093273),(1439,37783433377477285340905520),(1440,4612235508165166907412),(1441,37783433354950489835978772),(1442,140754200232129),(1443,1531291499445788692),(1444,26296534919090384597680153),(1445,16644415516),(1446,1441187619047579689),(1447,32644834507279763577151508),(1448,37782916828106975730884644),(1449,4612235510914080219156),(1450,12101532540045724098568),(1451,1139532766214004890),(1452,32644797613767974040444964),(1453,2398292919958219440136),(1454,26296534932601183614009369),(1455,10330613566178083414036),(1456,1711436584387567645),(1457,238048629997600),(1460,1400637077976170504),(1461,16711852185),(1463,10330424393002091962376),(1464,10330568524683177787400),(1465,1720444885033271358),(1466,1540284404982276166),(1467,1080989263283986477),(1468,1540278907021344790),(1471,1531274456680013844),(1473,139104864952383),(1474,1153061705090981983),(1475,208915733127260),(1476,11437445230550092947478),(1477,1144019321196298385),(1478,871613154393576503571420692549),(1481,9445818464106203160752),(1482,8191327264457341984921),(1483,12101519022649772417032),(1486,14021056788618216644628),(1487,140754200232089),(1488,13208440776058035019814),(1491,13134590742770135441444),(1492,16979066908),(1494,37783433377475085847601193),(1495,90673421170501635002310673),(1496,124825391170226766032961571),(1497,10920981424784978247705),(1499,138555176222806),(1500,1878070871991263261),(1501,138551418126364),(1503,129758144225455),(1505,34156139369251541724037128),(1506,14093884496544566927422),(1507,15680241429891131383856),(1508,314468810091802614296410963974),(1509,136899398647832),(1511,123314344747336099095494722),(1512,13134550210374361849892),(1513,1080995317913796785),(1514,38387896273766103323918406),(1515,945853897755955137763760128054),(1516,14093884491596093177915),(1520,12544222866021097381913),(1521,136902083084342),(1522,26297272838376434461474824),(1523,1008892082800304153),(1524,1080995318115123374),(1525,107599010100150317097525289),(1526,14093884482798926438459),(1527,3726679198785180246041),(1528,633902076238798224965972132014),(1529,32644834507279763107266628),(1531,136350716993639),(1533,139654687866934),(1534,1157562000948854848),(1535,1153060609002873052),(1536,136900740825132),(1537,11806488200064876650521),(1538,136903425425462),(1540,120960976674843),(1542,1720444880603570199),(1544,14093884496544566927454),(1546,16912932988),(1550,10920927390935567114248),(1551,1720444884227678255),(1552,2535603288355000432249021820903430),(1553,12544240880419607257117),(1554,227057338966066),(1557,124826276785104381853261853),(1559,4612235519711112765476),(1561,508963937799503880),(1563,11806488200064876781609),(1564,1441205211435089949),(1565,13134568226422339739683),(1566,118479416146543790589607942),(1567,1135035763589218428),(1570,10920940892388331905032),(1574,89464347821974261319671843),(1577,564532698138107373520033136656),(1578,9187181180074725203996),(1581,186923151433795),(1583,12952371228),(1587,1441187617638129681),(1588,628911625031406149845175746576),(1589,1531274456948449348),(1590,1531305793096949828),(1592,11437553315291882373142),(1593,1441205211434975257),(1594,11806353092075116109849),(1595,1724948484660699181),(1596,84628386433217747979804692),(1597,105563652882476),(1598,16175161573),(1599,13134568228071808999492),(1601,1711436583582261277),(1602,130857387474983),(1606,1585320401322631191),(1607,106113072857112),(1609,13134563722822712401961),(1610,1876037),(1611,68725584339012),(1612,1499238),(1614,4685981958108927680553),(1615,37783101282034714451189785),(1616,4685909891718796730393),(1618,37783433354950489835864084),(1619,3023169),(1620,37783433377475084706750505),(1621,262469585527588075253608267780),(1625,881516070650823149022048067652),(1626,107606942218116410311876649),(1628,25692699239097478362071048),(1629,9445854485206036578456),(1630,421999318507089064353437917760836690321433),(1631,10331298178192025788424),(1632,37783433377478385121165392),(1633,14093884496544365551703),(1634,65288783422205408773832849),(1635,37783433336941040000933929),(1636,13208945174268498165830),(1637,2892057),(1638,38388006967750141965828144),(1639,14130714927699797540944),(1640,314473646385444452012183502928),(1641,38386973832960382815485977),(1642,1121528813467664568),(1643,32644797613773472068378665),(1644,14499438109751106387972),(1645,4169428086949006385193),(1646,129205166981283),(1647,1582191373794258791636246970105860),(1649,10330361346456203501573),(1650,77380144799408472895103136),(1651,1026941675816788172),(1652,2941239),(1654,12961311711837531361699053304958492678),(1656,1441205211435032607),(1657,1715938534814793778),(1658,14130669882906021011494),(1659,1860043277731414054),(1660,125358822826132),(1661,16711491732),(1666,28412966863725374375903252),(1667,9482747966749674209344),(1668,2576145827663652890332513010057222),(1669,1153058408234418329),(1671,37782068178780597851987990),(1673,267426484283635825972804730948),(1676,120960776315033),(1677,13577312605487772336169),(1678,13208364209916567371863),(1679,103374594981762692249215001),(1680,124825649627337670324174870),(1681,1157562006384918640),(1682,136902083264576),(1685,12618144956902162473030),(1686,534854781291855223646099546248),(1688,272378244514564324466885058585),(1692,38388006967746293205024816),(1695,14130642861308592709717),(1696,2398355968703735185416),(1697,12101573075742046683144),(1698,68915486796802436274397209),(1699,314473646385417427663358246950),(1700,4612235519711112724528),(1702,973114565064546966433114931204),(1703,12987070831177568067609),(1704,13577375657532561612897),(1705,2398355970353002627080),(1707,4612172463818771538005),(1708,4612235519711247114276),(1710,38387564200851427451117588),(1711,9482747939264165445696),(1712,20771398466877200190775678618201882630),(1714,1153061699789250623),(1715,14093884491596093153335),(1716,1616842849465811012),(1717,9482747967849185853504),(1718,980563363679120083354257047618),(1719,262473817026211139639362863110),(1720,982944339723124794798035222532),(1721,65289853441461269392728214),(1722,118780098020886115820675078),(1724,1157562001888510016),(1727,1157562001754292288),(1728,12618036865013412978713),(1730,1393944954803470532306562123364968728857985028),(1734,103669226418631031535222806),(1735,2109625644049131916409294293352470),(1736,31435871713096798380015638),(1737,3837386685925653004313),(1740,628946386224120650994304753816),(1741,485941997397844202081923952457252782260228),(1744,11745296521),(1745,1544804497485185075),(1746,139100435169308),(1747,102761830983068565259853837),(1748,4612235504316674449433),(1750,14093884482798926389303),(1752,9445818447612454936752),(1753,14093884496543895527471),(1755,886468435123296013548869959702),(1756,12549718044),(1757,14295695507),(1758,4612194984565418467353),(1759,196271215050844),(1760,3837359654980026548241),(1761,37783433354957087979569237),(1762,2924887),(1763,37783433354947741056475161),(1764,1544801748974714930),(1765,36875853451942889156657174),(1767,9445818464106404249761),(1768,941353489002733713),(1771,1076461477823897769),(1772,92919873732657),(1773,31133566489239491094806553),(1774,1067482317055287450),(1775,11437229051169768382483),(1776,208922578247805),(1777,229263543361661),(1779,116561118265408),(1780,1585320401322909713),(1781,1878069772278399068),(1782,1026941675615387796),(1783,14056991003448674074683),(1784,12544240887016877957145),(1785,12655038458795020525655),(1786,15237519572122034954262),(1787,1603340847884836900),(1788,4169428079252424933401),(1790,1121528813467279513),(1791,463918594066292761),(1792,4381530368342878032642343640907921),(1793,37783433354956538223796309),(1794,4612194978514614853657),(1795,534845713204154164546376474660),(1796,125358822826137),(1802,1711436585126076493),(1804,292760365736050705),(1805,15385147566806989971476),(1806,37783433336941039598608429),(1808,37783433323401100503883788),(1809,12544348973407935168532),(1810,1153054011731583152),(1811,12101532540045724295185),(1813,107599010140684363212816420),(1814,131956697014313),(1817,8855446054062535483441),(1818,1135043461647204461),(1819,1157565308677783648),(1821,2580791),(1822,11474424287090700599338),(1825,1441214007528054831),(1826,4612172460517820334109),(1827,1153058408234492057),(1828,1053962173263577112),(1829,26296534919090384597655577),(1830,136900741087276),(1831,1153058408234295449),(1832,1711436585461309485),(1833,812168458712542082550938664964),(1834,4685909891719199416349),(1836,1711436585461456925),(1837,1441214007528112169),(1839,14056905430107817541668),(1840,11437229051169701388310),(1841,9187478466035421749398),(1847,16980574252),(1848,136350314733717),(1849,208923115118717),(1851,72544035643007747563986972),(1854,119686534126683053747314694),(1856,115461713896050382426873918),(1860,16644497494),(1863,13134644787066249257001),(1866,1008907481869189204),(1868,76168082591883120215760924),(1871,1540278906014310419),(1874,1720506457818644542),(1876,11141406763),(1877,72543445158030259979558956),(1878,4685981958109330366505),(1882,7969822186296669536391),(1886,1026915278745280556),(1891,136354877743145),(1896,1417274),(1898,16644530220),(1899,136355616956460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b1a076cde30eb1 0x6fc6228201190a 0x16b42cc877e8367 0x1dfc2c08246836b) (w 0x6d433484b9027a 0x2d6c08180d30d76 0x6de13c817f19c6 0x354c081809901a9)) (q (w 0x25fc42e895b19c6 0x281c39a82790082 0x1d6c39186f90eb2 0x5fc02789cd169a) (w 0x2c435d40d58042 0x326201acb0f006a 0x1d8c01a81f31b66 0x17641f281b50366))) (q (q (w 0x2b5c5c3831509ce 0x1be43918b730cea 0x1d643ad8a39140e 0x256c13c8c370eae) (w 0x233c020897f10ba 0x193406f89250656 0x3b5c0278021139a 0x271c03189a30712)) (q (w 0x7e602789950272 0x354c01a83dd05e5 0x2b4417540358082 0x5dc0f984ed043a) (w 0x1dfc3b187a5006a 0x2e1c18a83e50942 0x28e450386f915ae 0x1d5c3ac875b0e9a)))) (q (q (q (w 0xcac5068801186e 0x7e42298ed70c9a 0x256c4ca8139138e 0xac4031897f10ba) (w 0x37c4928021119e 0x12ea01ac04f139a 0x2b5c5c3831507ca 0x139c2ec81b3036e)) (q (w 0x1c8c5f68b730cea 0x28e439a8a070df2 0x30dc3ab87590eb6 0x6ce195864d04f2) (w 0xbbc17681b90d75 0xf942bd81370efe 0x139c3268ad7170e 0x2dcc33a8ce30206))) (q (q (w 0x1d3451c8a070df2 0x1d5c3ac875b01a6 0x256c0bf8a291aa6 0x104326897f10ba) (w 0x23bc5a580210656 0x256c4d183890366 0x233c020897f10ba 0x273406f89250042)) (q (w 0x6ce01a8435009e 0x2494467832b01a9 0x38a06ac04f01be 0x12746a980990dde) (w 0x26bc0c68b5f1ada 0xf9424c844b08ca 0x256c18a8ad7170e 0x114c19580410c9a))))) (q (q (q (q (w 0x281c3ab8a390e9a 0x3343ad86f90eb2 0x844bf8c37115a 0x249446782b101aa) (w 0x6cc02789cd01be 0x37844e64035806a 0x1d645038063009e 0xcac0108a2901ab)) (q (w 0x249401a88ef1696 0x30a01ac04f01be 0x273432689cd0592 0xb240f540c38042) (w 0x265401080f101bf 0x18c02780350186 0x30e06287b6806b 0x5a42a588051ce5))) (q (q (w 0xcc442e80811382 0x20601089cd12b6 0x7d40b483a91381 0x15342418a8081c7) (w 0x5fc2c785ad0976 0xd9c56b8b87062a 0x31f40718757100a 0x36451f872f138e)) (q (w 0x844bf895b0662 0x6bc1b34169932a 0x5a447780e30eae 0x18c4d183890102) (w 0x242c1988021139a 0x62040c04f006a 0x294a0b4c9cd1426 0x9320d7c8ad08ca)))) (q (q (q (w 0x120c64b89590716 0x6d42768ab88367 0x9cc36e86e10f4e 0xd9c1b281770312) (w 0x6cc076864d141a 0x25fc42e895b18fa 0x273400c80210662 0x26bc0bf81ae8033)) (q (w 0x5de0108a1106ce 0x114c00c899501da 0xcc44e680630102 0x6602780351216) (w 0x5a44ca80d502ed 0x18c040801911de 0x13c01a890b0662 0x238a01ac1e10033))) (q (q (w 0x22840bf81d10636 0x15d418e88c3131e 0x1cc461898f0082 0x18e0398992809f) (w 0x20613c8b230ff5 0x2bac1f58091084d 0x136c05685270a46 0x28e437c86770206)) (q (w 0x1a6c1b587570eb6 0xa92048c4c908e2 0x209444c889301b2 0x2440bf88a3114e) (w 0x38b402082871866 0x22ac06c8d4081ab 0x196406a89a11212 0x2a5a06ac63b0082)))))) (q (q (q (q (q (w 0x300c06c875713ee 0x3b6462888f116a 0x148c57584210749 0x19dc08184db015a) (w 0x1d5c3ad8a390df2 0xd9c26484710d36 0x37fc45441698cb2 0x5a20bbc8a31126)) (q (w 0x35431b817702fe 0xc7431d80ed0082 0x2da454b404f809e 0x22ac02080d902fe) (w 0x35646689a11212 0x5a64ce808111c9 0x38cc4d08e551155 0x4f42884189850e))) (q (q (w 0x106c36b899b1146 0x3545eb894b01b2 0x32fc1048017040e 0x1c8c3da86790206) (w 0x1d6c3af8a390df2 0x2c941b583810eae 0x10432c8be70312 0xc6c0b44189863a)) (q (w 0x354c06c890282d3 0x18ec0b481c91caa 0xc74020865917ce 0x2fb45b1881e82d3) (w 0x5a446288c7031a 0x841848925009e 0x240a027c0350032 0x3ab44c84169882a)))) (q (q (q (w 0x242031c0630c6e 0x3540bb828702fe 0xc7431b86590082 0x27a41e980630c76) (w 0x18c2bb818880c7 0x26b472a83468123 0x24603180911342 0x228c20581370a21)) (q (w 0x36430d82ed1336 0x2f5c08185d90546 0x28e437c87b50cea 0x1d5c3ad875f0e9a) (w 0x2f9c32c83671aa6 0x16f431d831d0082 0x18e03180910d32 0x18c31d831d01d9))) (q (q (w 0x840278309124a 0x13e31c80350032 0x1d5c18e8a291141 0x26441d48c0503ea) (w 0x18e431b80731316 0x18e01a80190042 0x1ce13b84710105 0x7d43ab831d1129)) (q (w 0x266c48189ab0752 0x2f246b783ba8107 0x88c26f85570123 0x19dc33a81db01a2) (w 0x19ac54b8ad31b66 0x27dc3a68a390ede 0x159c50887570eb6 0x24044cf88e50546))))) (q (q (q (q (w 0x25ac4a48849133a 0x39546d240d58cb2 0x249404180d51942 0x18ec31b831b0612) (w 0x13c0318073006a 0x2292041c0210032 0x27dc3ab8a291cee 0x18ec31b81690cd6)) (q (w 0x73c184831d124a 0x20c404814f0d32 0x1cc01a802101e2 0x18e400c804f00c6) (w 0x13e1848018806b 0x23bc456817f0101 0xcac020831b063a 0x233c4dc804f124a))) (q (q (w 0x18e00c80350042 0x2c543c987611451 0x265418e88ad016e 0xd44dc80211346) (w 0x13c492832b0032 0x46c04d8cec80e7 0xbb408080fd043e 0x1d243a88b0915a6)) (q (w 0x2cf4139827f0e8a 0x242c15180d91692 0x23bc456817f01be 0x1964039831b063a) (w 0x3c402789250656 0x268c4bf885d12b6 0x6403180350042 0x2cf46d18d1e80c7)))) (q (q (q (w 0x2f144e040738da6 0x27a448589c70c8a 0xd9c3ab8a3901c6 0xcac03183891346) (w 0x5fc02789250cb2 0xd400c831d115a 0x874395404f8042 0xbb411c8c0d0066)) (q (w 0xf4318842d05d6 0x20043028103087a 0x256c4ca8391016e 0x13c229897f10ba) (w 0xd44dc817f0cb2 0x27ac3ab8a390e9a 0x28a43ad86f90eb2 0x89448540338042))) (q (q (w 0x2f644e0864500c7 0x1d5c51c804f10be 0x24945c180211452 0x6418e88ad0612) (w 0x3a943104083806a 0x6ac291808f09b6 0x20c4e3869f19ca 0x245422483eb07e6)) (q (w 0x28e401984c908ca 0x3c41af8a290eae 0x24945c1804f0042 0x22b418d88ef0612) (w 0xce01a8019063a 0xd400c8139010d 0x191c03140338066 0x1d5c019899508ca))))))) (q (q (q (q (q (q (w 0x13c42f80211452 0x22b418489251706 0xce01a8019063a 0x242031c0410101) (w 0x155c2f381db01a2 0x19ac54b85671b66 0x19d433b89f70306 0x191c48586591472)) (q (w 0x1dc43da849f0db6 0x1d6c3ae875f0ede 0x26e461c80630eae 0x13c4bf885d12b6) (w 0x8401989af031a 0x23bc18489251706 0x6418e88ad0636 0x2b441764021806a))) (q (q (w 0x18e32c811b09ca 0x190c4e08813010d 0xc7449288ad0042 0x6402783091706) (w 0x6601a8033135e 0x1bfa010c5650c11 0x138403940338c9a 0x76c572403581b2)) (q (w 0x13e15c82bb03ba 0x31aa039c0030f75 0x361429f40818942 0x20604083850a86) (w 0x20e154821f15a5 0x2122043c6511625 0x343a047c8650c7e 0x15a048c6fd0c52)))) (q (q (q (w 0x50c03e800f07ce 0x1e4c366870d0206 0x2dc5108669168e 0x3560488023096e) (w 0x1f400783e300ad 0x1e3408181430882 0x204440586cd0e1a 0x8c25b80b701aa)) (q (w 0x2d1c510400f8122 0xdb43ac89eb140e 0x12dc05b800f00af 0x23cc31f88e4801f) (w 0x3c6dc407d860a 0x27ac5bf807c801f 0x1f625b80b70032 0x1d64007825306d9))) (q (q (w 0x256a007cdb900fa 0x18d442e407d8c6a 0xc54634807d0e16 0x18d4456407d84fe) (w 0x19a206ac3071162 0x1f6043807d0b5a 0x268a06fc01901a9 0x18ec47c40e38c7e)) (q (w 0x1b543c840ed92b6 0x55c11f86d90e02 0x2044386813f0286 0x40e12984b7016e) (w 0x40c03e815b0121 0x12dc1748019011e 0x3c129827f01be 0x37c25b80b700ae))))) (q (q (q (q (w 0x3b4385836c80af 0x56c06c87611016 0x1e342d686510046 0x1e445a080910f26) (w 0x12dc02b842916fe 0x3e00780df016e 0x3c00c817f01a9 0x25244248a5e801f)) (q (w 0x2dc25b8a5080af 0x18fc4b58307113a 0x644c383ff07fa 0x1904485400f801e) (w 0x23e00c872480fb 0x2dc5a9407d80fa 0x2494192807c8123 0x18ec4e7407d801e))) (q (q (w 0xc9403e8019121e 0x23ba007c00f124a 0x25ac02b407d8b72 0x2c5444d8b1a80af) (w 0x37e255813e81ab 0x3b60df81d31761 0x40e2b981c70405 0x273209bc63b1345)) (q (w 0x183209cc00f011e 0x190431a890b064a 0x162c13385f882af 0x4e60ab813882b7) (w 0x27420abc3251219 0x644e741698612 0x4e40b441838272 0x2fea007c019001e)))) (q (q (q (w 0x4e40078929064a 0xf82007c1830032 0x56427787a51aea 0xbb4111821f091a) (w 0x1d0c3a789eb05d6 0x38c214829d167a 0x23bc32982a3141a 0x242c1838319124a)) (q (w 0x25fc4ad885d115a 0x19044e6800f0032 0x1bec1de4139811e 0x60e16482ae82d3) (w 0x4e418e808f1159 0x5960b283588273 0x268c21480d91a1d 0x273448581390c7e))) (q (q (w 0x6ae67485608313 0x36449282a30e21 0x62431f89a30612 0x190409c800f1216) (w 0x4e60d882ea801f 0x2872007c08f001d 0x166c5264189816e 0xaec31586fe835f)) (q (w 0x1d5c3ac89f7140e 0x8240eb80d68363 0x189c40340d7988a 0x6ce2cd8571169e) (w 0x64007808f139d 0x6de00c8838801f 0x6e6014802d0429 0x1c920e4c0d901c5)))))) (q (q (q (q (q (w 0x1d5c50a41d18cde 0x1d0c4fb874f140e 0xc940e482bb0ca6 0x23bc18389250546) (w 0x35ba0e9c90b139a 0x2842438223043e 0xbac176853f0cce 0x1d3c5428a070dce)) (q (w 0x159c29782bb0e86 0x2862d486530546 0xc74337872503a5 0x75e65386da83a7) (w 0x19040e941e19262 0x281c2d2866283a7 0xd9c3ab875913ee 0xaf4317856083d7))) (q (q (w 0x1e7c3cd874b0e76 0x18b40d582bc83e7 0x73c0f9845d0c62 0x14a404482130357) (w 0x17642fb861300ea 0x23f434141f3851e 0x13cc09581f313c2 0xbb471d8b3c8257)) (q (w 0x249419282a30ca6 0x13cc24b81190256 0x153c4d18a810752 0x18f44e0863f0a96) (w 0x54c48581c910be 0x1a4c007899518fa 0x4ae4e3866f135e 0x84c0e783b91b25)))) (q (q (q (w 0x270406c81010062 0x291c31f863d1346 0x1d84366836d04de 0x4ac25886691022) (w 0x92a095c17f1216 0x1b6466c86af1cc2 0x386401b80af027a 0x1d5c4fb8b5b01fa)) (q (w 0x1d6c37c87590e6a 0xcb4197817f06da 0x281c33481c903d6 0x4ac140836d0eb2) (w 0x242c4ad897f10ba 0x27344f188ef02fe 0x13ba095c1d3115a 0x10c46e58d050ca2))) (q (q (w 0x1b0c3d386b3015e 0x2e1422f413d8dba 0x40437a87951a42 0xacc0ed813d007a) (w 0xcbc07183a91b26 0x25fc42e8323065a 0x19bc349817f12b6 0xc46ec413d8392)) (q (w 0x1bd43ab810106c6 0x364c0e783a903ea 0x74071813d0ace 0x14bc0e4817f0ace) (w 0x18f44e04153915a 0x54e485815303e7 0x70c1db8ae50201 0x37dc00e8a470a7e))))) (q (q (q (q (w 0x2934139827f0ace 0x1f0440886cd02fe 0x16a425886691016 0x22b44bf895b0a5e) (w 0x273409589b902a6 0x7cc48581d311de 0x91c0e1822682a7 0xcbc370804d0496)) (q (w 0x1dfc0d88731065a 0x1cd450388350392 0x29343ac84b9094a 0x21741408afd06da) (w 0x16a40bf895b12fe 0x273409589b902a6 0x74c477890b115a 0x2634233899a8257))) (q (q (w 0x19bc392812a82a7 0xc941518a588257 0x242c0e4860d02fe 0x392c4d141c9915a) (w 0x4ac0e981c883e7 0x1c94467412b8c6a 0x4ae320812b0cde 0x1cf20e4c59b1b79)) (q (w 0x1f243b0850719e2 0x293420c88051022 0x74e2588a470cd2 0xc945b08a091871) (w 0x7ae4f181ea83f3 0x5a2100c3251da1 0xa2a0b4c395006e 0xd8c057803d063e)))) (q (q (q (w 0x1bd43ab80fd0202 0x81e0bf80d903ea 0x21446e08d6103a5 0x5a4103832f027a) (w 0x159c6c981dd03b6 0x217409582310752 0x14bc06c895b12fe 0xc644e088ad02fe)) (q (w 0x273450989b90c7a 0x17fc485863f1346 0x7ac4dc413d8256 0x5fc10083670362) (w 0x268c06c8319115a 0x4f44e689c71216 0x4ac18d812b0c7e 0x1daa095c1d10c82))) (q (q (w 0x9cc1b2413d99ee 0x106c48b4169865a 0x5444bc41b1881e 0x296c165847e82a3) (w 0xc943ec41d3855e 0x8060158eb483d7 0x2bca089c1630225 0x1a7446c41638b52)) (q (w 0x2faa103c01911de 0x9f408142098aea 0x84e5498b148207 0x89e1e783d90ba9) (w 0x8a610e82710489 0x1c3439c8baf13e2 0x16a432986671022 0x112211cc1810962)))))))) (q (q (q (q (q (q (q (w 0x31e449a423b88ce 0xbac12b8674847f 0x37fc49a4243867a 0x91e23a846710e6) (w 0x8be17a8265045d 0x644cc800f1119 0x9460c3836c849b 0x104a05ec5db0179)) (q (w 0x56433b42578b52 0x3aa2132c33f05da 0x1d2c15c82eb039e 0x117a133c2a30ea6) (w 0x281c5ce427389c2 0x153c49c427793d6 0x12dc220838b0722 0xed422e427f816e))) (q (q (w 0x494278809f01f6 0x1dfc3b187070f4a 0x5641ef86290c9e 0x320c53680870cca) (w 0x1c3440580df0286 0x286413f87930f1a 0x1e5c37b87af0a22 0x2dc497892b04ee)) (q (w 0x19a2043c181096e 0xc1c44b40df8b46 0x2a1a092c91101f7 0x24ec6fe88b903b2) (w 0x23dc31c89350c6e 0x357449e41598c76 0x18dc0ac89351276 0x24e431a89430c72)))) (q (q (q (w 0x19bc1e64159815a 0xb7c157815912ba 0x2dac49941598b96 0x2ce4330415982b2) (w 0x18dc6ff893a84ef 0x199a13fc8b910e6 0x37fc692428b99e6 0x21cc31b82959276)) (q (w 0x22e416688f702b2 0x23da14ec2af05ba 0x21cc31d8637052a 0x328447b429582b2) (w 0x5644398d25053f 0x244431d8bfd1af2 0xace3e18e8e854b 0x33444b84b10469))) (q (q (w 0x24cc04380fa846b 0x21cc1528bfd1afe 0x1b3411f42e982b2 0x2b411a88110c72) (w 0xba41838897053a 0x21cc1528bfd1afe 0x28d4692423582b2 0x56443984b10302)) (q (w 0x3ec551880f0f6a 0x35fc5fe82351272 0x23dc15288d91af2 0x89440242358c76) (w 0xa74066889716c2 0xa7c19d893508ce 0x35fc41d83051222 0x23dc11a8d7917fa))))) (q (q (q (q (w 0x8fe0ac88730c76 0x24cc18c8087112d 0x5644398235047e 0x24ea043cd7f17fa) (w 0x1e243ca8d810c6e 0x56443988f7162a 0x564144827e846b 0x18e449a863b11ee)) (q (w 0xb7413f423f927a 0x335447b8639126a 0x3354166893d08e2 0x8d213fc93d08e2) (w 0x2b431c89350c76 0x9fc499823f1272 0x359422f423f82b2 0x3643ca81f51a42))) (q (q (w 0x1c9444f893a84ff 0x31e437a87950c6e 0x36449980cd112e 0x21cc31c8935046a) (w 0x24dc05688f702b2 0x379c11ac63b047e 0xa2616e88b8847f 0xa2214ecb351271)) (q (w 0x18ec49a88f71bfe 0x192c144c93b0c72 0x564439829d0c6e 0x8d60438235047e) (w 0x192c43986370511 0x3ca043c159010e 0x2f8409240f38ade 0x22f2092c6290ca6)))) (q (q (q (w 0x49433240b98172 0x21cc49989410952 0x49650389eb126e 0x2fbc220838b157d) (w 0x4945d484ab016e 0x24dc123893313d6 0x21cc6ff893508d6 0x21c31d88f702b2)) (q (w 0x225c65e8c7a824b 0x2bfc59480f304a6 0x24ac3a186f70e42 0x21cc49981d9125e) (w 0x91c09288f702b2 0x37fc49a846b126e 0x18ec47b815910e6 0x2f8407d4125810e))) (q (q (w 0x2ca407d423f93d6 0xa8c488823f0dee 0x11ac49b81250c62 0x91c6ff8933126a) (w 0x56431d887311ee 0x18dc49d88b9010e 0x21c11a8cfa810f 0x3ee3298702810f)) (q (w 0x892092c6590b5d 0x4ac41c42258676 0x92c1f18546846b 0xe1c224423f8b56) (w 0x91e1ed800b0012 0x188c1be8b8b0849 0x263a129ce251b9e 0x26444f785671bc2)))))) (q (q (q (q (q (w 0x205c50389990c6e 0x262c4cb89991d02 0x263472785d90c6a 0x27fc21242899bfa) (w 0x37f41448e250c46 0xd7c68389930536 0x35bc4a8428985ca 0xa76218842f1956)) (q (w 0x11d414fc2e50c95 0xc4c5528288854b 0x76431d84148513 0x35ac27087df19ea) (w 0x272c46689bf0c72 0x18dc1af8bfd0c6a 0x11d4172864b1392 0xb3623a82e514ee))) (q (q (w 0x264a174c30f11d9 0x16a454d42cd859a 0xa92179c20905df 0x31dc3ef430b8d4a) (w 0x238c7478996861b 0x265a18ac30f0626 0x2a1418a431f8626 0x23fc4c585090f96)) (q (w 0x2644325863b08de 0x230c17286a50c6e 0x16f43ef8996862b 0x764270854b19ea) (w 0x18e447f898d1316 0x18ec4c887670e4a 0x230c18a898f0c6e 0xa2614482cd0616)))) (q (q (q (w 0x2b4c08d811d129d 0x3a3a166c65905da 0x12c406f42ef85de 0x6fc0e289e68617) (w 0xcae043893e862b 0x281c58043318ae2 0x15c429f4333950a 0x22459743358b36)) (q (w 0xa6c4428047006a 0xcf63b38d988113 0x17fc00c8089010d 0xebc1e884248113) (w 0x94c4e1826d17e2 0x26441be83450bae 0x22423a8045021a 0xa6c19e89ab1566))) (q (q (w 0x20fc00c8907010e 0x192439286350c76 0x58a044c5ff10ae 0x58e5038a85038e) (w 0xf02129c08f1381 0x2894331433d8062 0xcfc031434785da 0xcfe31d89c080c7)) (q (w 0x8e21adc2c7055d 0x46c1764239838e 0xdae0be814286c3 0x2e9a1c0c6351389) (w 0x18e44e042138426 0x1a94044864a873b 0x267c65087248113 0x26421d1c9070c72))))) (q (q (q (q (w 0x1c9423888dd016e 0x20fc06c804119aa 0x22446583a31356 0xc44454833f120e) (w 0x2264e082fd1242 0x11d44c885d70701 0x2704352883f0c96 0x22444283131386)) (q (w 0x22143b389c08703 0x2261c089ab0112 0x27021c0c39d133d 0x11c432541d183a2) (w 0x371c4c889c10d4e 0x26fc2d18381110a 0x194c18788eb0112 0xc4c4e182fd1242))) (q (q (w 0x299a1cec3111152 0x26ac25884e10302 0x194c18888a9073a 0xbf4490833b0702) (w 0x7444e2833f120e 0xe7618989c3110a 0x44f383970a71 0x1d3456980830446)) (q (w 0x2014273811d0176 0x2b0457d83471686 0x12dc2148c83144e 0xcec2d186530546) (w 0x450089908003 0x22a44bb895510aa 0x270c04489bf0622 0xe0418788eb0626)))) (q (q (q (w 0x241c17e8921073a 0x7444e24001867e 0xb644e040018002 0x196453140018002) (w 0x7462d188768113 0xda219fc6870cd9 0x94c49d438183ae 0x12dc50b40018002)) (q (w 0xe5e13683ae84a7 0x24221cec7c30dfd 0x221c46689a11bfe 0xe9e31d885e8747) (w 0x20ca1d5cca718e5 0x10450f43a7874e 0xee61888786876b 0x186a1dfc13b0201))) (q (q (w 0xb416943c18b62 0xf2e31a885e8793 0xc1e9cbef0771 0x1ac442943db800a) (w 0xea4695867307bb 0x8043ea846f1096 0x357c014802b0bfa 0xc2ff885f000a)) (q (w 0x20ec1e4882b0aa6 0xee2100c8670032 0x80403983b9816e 0x20ec16c8003000a) (w 0x2b442f88670032 0x154c1e882628403 0x1443380191abe 0xf2c42f80030bfe))))))) (q (q (q (q (q (q (w 0x212c731882284c7 0xbc0158a8707b6 0x20ac1d381d910be 0x1f5427e83dd0792) (w 0x1b410082630842 0x357c2a9883b079e 0x17fc00288670032 0x80642f83cb0006)) (q (w 0x804131c63710ad 0x18dc42f420190be 0x11d4065811287b7 0x18e44258dff1046) (w 0x29d41ed800105b2 0x20ec1e4882b0402 0xc1e588670032 0x1bc03680650052))) (q (q (w 0x44e42f83a70562 0x80642f856f04c5 0xf763d4801910cd 0xc1e483df8796) (w 0xbfc41b43c9800a 0xc081866b080a 0x1bc0368065000a 0x2e843e987290e96)) (q (w 0x212a081c3a703b2 0x1f5427e8a6b1cc6 0x1401580030bfa 0x217c036802f0052) (w 0x152c42943e190ce 0xb42b180010206 0xf442808867005e 0x18d4089885b00de)))) (q (q (q (w 0xc1ef402f90be 0xbc1ef4103800a 0x1e02017c0050006 0x29ea089c0190c6a) (w 0x167c0e581c31b36 0x214c4178ddb0722 0x18dc4048a7f0002 0xa441e8841003e)) (q (w 0xe9c06c885f005a 0x6e200fc00f1076 0x217c017882b05c6 0x217c171821487bf) (w 0x1e0210ac02d0052 0x1400180190256 0x217c17381b887c7 0xf7c3d483e31046))) (q (q (w 0x14001802f1056 0x6e60658450805f 0xfcc1fb885f08ea 0xf8413143df805e) (w 0x380a131c3cb10be 0x218c42980010c9a 0x216c2e185bf0c6e 0xf3c1e5886704c6)) (q (w 0x1e84081802f0b1e 0x1400187d507be 0x10e2131c82310be 0x12a44be83df8806) (w 0x29fc41543e18722 0xa432f8c9f0ba2 0x17fc007883b005a 0xc5c3c3402d90a6))))) (q (q (q (q (w 0x20ec4298417148a 0x172c0168863001e 0x1400187d504c6 0xf4c429402d805e) (w 0x216c1e485bf1056 0xbc007883b005a 0x98c00280030faa 0x37fc10a882a805b)) (q (w 0x212c1d383db0002 0xbc1fb83f30476 0x1bc036802d14ea 0x40c131885f00ca) (w 0xf2c31c84fe805b 0xfdc42f86a70a46 0xf3c016802f07de 0x44c3d4402f80da))) (q (q (w 0x217c0028003005e 0x20ec16c885e8227 0x1400187a1001e 0xe441dc8cb88477) (w 0x10440a885304c7 0x212c21483a701b2 0x1e84007883b08d6 0x11dc039800308e2)) (q (w 0xee6002802d10be 0x1a9c1dc801f1055 0x1e84425800f1076 0x11dc238846b00e6) (w 0x14001885b0226 0xf72016c02d10be 0x20ac1dc83cb005e 0x14001802d0792)))) (q (q (q (w 0xbe31b8000805b 0xeba039c553028d 0x17cc00041138aa6 0xebe2b18000828f) (w 0x20f7c55303dd 0x18f400043b98c86 0xf4e2f780008797 0x21eec5f50001)) (q (w 0x154c35841e783ce 0xf962a98e7687c7 0x5da116c5530459 0x154c0e041778aa6) (w 0xf9e2a98be88383 0x2f4a0adc55302b5 0x154c1cb43eb8aa6 0x61ed8000872f))) (q (q (w 0x217a1e4c3c910b5 0x1a9c5a243db8e4a 0xf221f7c85f0206 0x1a9c235879d003e) (w 0x11c453a800f0f52 0x1eec032806f00da 0x1400183ef08ee 0x98c3c1401f90be)) (q (w 0x7c3aa88150082 0x36400784290f52 0x11dc3ce8a750f76 0xc1f7846b08e2) (w 0x1bc0368065000a 0x217a00fc85f074e 0x8ec078801f1976 0x1f3c2eb87248477)))))) (q (q (q (q (q (w 0x454237879d0626 0x29d442f80290056 0x1f54032806f00da 0x98e0028003003e) (w 0x188c31a85b10225 0x1e0c42f806f0c4a 0xf2600080050006 0x38741e48bad0019)) (q (w 0x24943e784050ca6 0x80417e8313061e 0x109400280030faa 0x12ac00f8065005a) (w 0x98c0ce83790f0e 0x14001801f0faa 0x194037806d14ea 0xc11d87bb0eaa))) (q (q (w 0x217c16f8103000a 0xc002823b0f76 0x1f545358000801b 0x60028003003e) (w 0x1e0400086390f39 0xc1af86911abe 0x34081885f000a 0x3631c885e8003)) (q (w 0xac23a82e514e5 0x643d4885f0052 0xba00fc0050006 0xf6c00f87bb1bfe) (w 0x1e7442f8755074e 0xc0028001001a 0x410a81028003 0x18a431682768003)))) (q (q (q (w 0x15c41c8859b07c2 0x18c45a140038952 0x1c943db40058c56 0x8c56d400d8032) (w 0x8e0008074803f 0xa42014c0010689 0x42fd402b8002 0x196000887a805b)) (q (w 0xd32036c00104c1 0x43f6406f8002 0x40e00083d680eb 0xa3a100c001070d) (w 0x403542158002 0x8ee00085c680d7 0x221a000c0010449 0x248a112c9c70512))) (q (q (w 0x53c17e81cf19a6 0x24244d088870746 0xcec17e892284c3 0x2ff413080f1044a) (w 0x242421a835f1a46 0x986047893c844b 0x1f246db4225844a 0x18ec11242638f2a)) (q (w 0x221c1528453044b 0xbc31d890901b2 0x242213bc6391342 0xf45aa428f8c76) (w 0x2de46e28a7a8523 0x3a401143458752 0xde607482c4869b 0xe1e170837300d6))))) (q (q (q (q (w 0xd9a1d1c06f06f9 0xb320bac32902ea 0xc4c4d843678106 0xf260e38ba6874f) (w 0x24da095c1f10255 0x26bc1d383d7811e 0x15ac1568d46874f 0x1a94112833b118e)) (q (w 0x18ec32589030382 0x193407882fd00f6 0xb6401783a9074e 0x266c4d98019126e) (w 0x702112c6350c72 0x119c46381c18c76 0x4ac4d943db844a 0xcec6a343e18032))) (q (q (w 0xbf4326856b00f6 0xf8449b898117fa 0x18ec0a78903039e 0x3c41d383db1012) (w 0x10d411281530752 0x644d943db805e 0x58e0b1872087df 0x7021f9c63b1205)) (q (w 0x706112802f08ce 0x1bd419c803d01fd 0x26cc4ba827f0142 0x159c1d3884d12de) (w 0x3641f089370752 0x3fc19d80a081ff 0xa8c6e584310d66 0x6b431d890301b2)))) (q (q (q (w 0x25344b780ad0492 0x10d40a983a9109a 0x7417e807b0ca6 0x14bc2b3830f11ce) (w 0x24dc18888a5005e 0x8940e088c707c2 0x3fe1d383db1352 0x5f413f86f50201)) (q (w 0xce44d98975007a 0x10c435980a10676 0x36415186df1b96 0xea4426894d12de) (w 0x14bc2b3801d0ca6 0x74c48140a1874e 0x229447380ff0142 0xbf4188830f00f6))) (q (q (w 0x70446383e1126e 0xbc112846702a6 0x28621a83db1352 0x2a3a07fc4b71c39) (w 0x12dc18788e70b52 0x24dc18888a5074e 0x1934050898d001e 0x54e1d386351366)) (q (w 0x54c4d480a11029 0x38dc1f740a1805e 0x97c040415397fa 0x169c74f89eb150a) (w 0x1fcc54383910f96 0x15bc29785090ce6 0x10d425381d90752 0xe9c426894d12de))))))))) (q (q (q (q (q (q (q (q (w 0xb7c0a98d0b1336 0x26341f980a11102 0x5f6050888116d6 0x1e346858b7f1335) (w 0x199c48e880b12ea 0x239c32985a304fa 0x15b417e830f00f6 0x229425b80ad02fa)) (q (w 0x220416f82af018e 0x3a541eb83a70142 0x5f6050888105be 0x26a42cd8dbf14f5) (w 0x12dc40a898d074e 0x26341d380c7114a 0x220416f82af0196 0x2acc1e641c18142))) (q (q (w 0x54c31a864b0216 0x231c15781c1135a 0x28444082df02fa 0x3dc21f40a1805e) (w 0x1f143e086c91016 0x3de1c885750a8e 0x3312050c0a1135d 0xa8c07d410b8346)) (q (w 0x5f616a82ae82a7 0x22da0d1c1e705a5 0x70650389eb096e 0x1e3c31389ed0669) (w 0x7a40828a8c83a7 0xcec13341058476 0x10342568510844b 0x142c04284dc8493)))) (q (q (q (w 0x10042ac425f8a22 0x9fe297856707fa 0xcd64c38019125d 0x2821d3c68f0141) (w 0x11c405043cd8d36 0xf6e23580a087af 0x2821f0c6970141 0x1a2405043ef8d4e)) (q (w 0xfee34f80a087e7 0x282201c4770141 0x11cc05044058992 0x104635180a0881f) (w 0x282209c6a90141 0x133c05044158a26 0x6860d080a08833 0x2820cfc19f0141))) (q (q (w 0x1334050441d8996 0x10be26380a0883f 0x282210c4210141 0x13cc050443d89ee) (w 0x115627a80a0887f 0x28222dc4fb0141 0x1454050446789f2 0x11c628b80a088d7)) (q (w 0x282211c4230141 0x147405044738a42 0x121628c80a088ef 0x282236c46d0141) (w 0x146c050446588ca 0x69e0d380a08917 0x282246c51f0141 0x12fc050449b897a))))) (q (q (q (q (w 0x128626080a0893f 0x2820cdc19b0141 0x65405041998332 0x6a60d480a0832b) (w 0x2820d2c1a50141 0x148c05044a78a5a 0x12ee29380a0896b 0x28225ec5290141)) (q (w 0x14ac05044bf8a4a 0x130628184d28143 0x10921d6c5030759 0x140c23d44258a06) (w 0x11fe281847e88f7 0x1202263c50309a9 0x140c23c44818a06 0x132628186ac88f3))) (q (q (w 0x412085c2e10215 0x15bc1da410585c2 0x7fe2b881fe876b 0x90a132c65904c9) (w 0x194c1a342438cb2 0xac1ee8622868f 0x129c0b381a90046 0x10f45ca4167896a)) (q (w 0x64189892e8997 0x19bc392897e899b 0x133c2668986899f 0x10142de8406899b) (w 0x134e23a8e08899f 0x192c00c82d9125d 0x25fc1eb897f0e4a 0x13760d3811089ab)))) (q (q (q (w 0x25fc1f783a70669 0x202445f433589aa 0x25ec2b78c530d4a 0x1f4453589ef04fe) (w 0x18e400c896b125e 0x10041fe8725005e 0x18402f805d07fe 0xcd41e383c50786)) (q (w 0x19345ea427f92fe 0xffc20083fd0e4a 0x259c21484cd1306 0x18e402b427f84fe) (w 0x18402f805d04fe 0x25fc1e383c50786 0x17618888aa80af 0x236202fc3131219))) (q (q (w 0x31c18c886d001e 0x18bc15a855c80c3 0xad602b89f084ff 0x2b8219ac05715c9) (w 0x15c36143c380ae 0xf1e02b8778878b 0x1b721fec0570db1 0x15c37043ff80ae)) (q (w 0x133602b8a5e8803 0xce226ac0571879 0x15c610433980ae 0x139602b8cbc89bf) (w 0x337a02ac05700a9 0x15c5e744e980ae 0x13b602b8d6e89d7 0xe12277c0571cf9)))))) (q (q (q (q (q (w 0x15c110438580ae 0x13e02b804e8443 0x279a07cc05701f1 0x15c0da44f180ae) (w 0x20602b8080836b 0xc5206bc05701ad 0x15c166431580ae 0x8e602b8238859b)) (q (w 0xd9a14ec0570539 0x1acc1e2405780ae 0x117c01b843109c6 0x1dcc3be8d4308ba) (w 0x26521b3c3a9082e 0xf1a271c0190e4a 0xf4c1e044f38eca 0x474057813e8783))) (q (q (w 0x13de63e8aa889eb 0x44227cc65305dd 0x24ca27dc0cb05ae 0x192c1f78a710032) (w 0x1d2c54b44fd8806 0xa42ac89190fa6 0x263c211852f0ace 0x1894404847b0752)) (q (w 0x3646ff88c30536 0xe5c144858710fa 0x266401785ff0646 0x18ec47f864b0c6a) (w 0xb6435286391316 0x85c01140298bb2 0x1f7c018819b0352 0x1d1458488190202)))) (q (q (q (w 0x21f406c8a970e92 0x265c48c833b0512 0xdf418982fd02e2 0x18d44cc85ff0536) (w 0xb64352863b11fe 0x140e6ff887c8a03 0xa2428144fd89fa 0x230c17e89190676)) (q (w 0x26642ff80290a02 0x18ec47f802f0c6a 0x13f2014c6391316 0x21f401781d919a6) (w 0x18d44cc833b0512 0x262c31d88ff0bfe 0x11ca27ec2d90c72 0xdf43118a970da6))) (q (q (w 0x36427e88c30536 0x246419d828910fa 0x18d44cc85ff05fa 0x262c325863b11fe) (w 0xa416c86a50c72 0x159c2768bf28a03 0x20241d4898f0a5e 0x47408f821f0446)) (q (w 0xbb417588e31142 0x1964422830f0622 0x163c20587430e9e 0xa6c30e8623152e) (w 0x266415184fd1186 0x364014802f0c6a 0x1404191828910fa 0x262c31d88ff0bfe))))) (q (q (q (q (w 0x2462014c6a50c72 0xae2014c02905fa 0x76415183b514ca 0x9c413d83348573) (w 0xed40798847038a 0x28227ec1d90082 0x6a401145018846 0xc3c49945038336)) (q (w 0x24cc00c89988a0f 0x2652285c0290c6a 0x138c283450d8c6a 0xc945968e5a8a0f) (w 0x47c278450f8546 0xfb42134513823a 0x145e035837c8a2b 0x146627182fd1265))) (q (q (w 0x144c25286710921 0x9946848055059a 0x18b403c8c1f002a 0x8fc2a38ccd0c5e) (w 0x331c7108c931876 0x71c13e85731952 0x28e43a6864d0b3e 0x14fc1d88cc0802b)) (q (w 0x14bc2b285e11662 0x202c3e487c1005e 0x146448c8e51100a 0x167c28689990c9a) (w 0x263c28388e31326 0x138c499831f132a 0x17846678bd880ab 0x156285805480f3)))) (q (q (q (w 0x28211fc41f0cd9 0x13a166c4bb07da 0x119c050431f80ee 0x1544ca43ed8336) (w 0x27e45a64055902a 0x8a0f5c32503d6 0x25c42af41a18342 0x17843e48d211086)) (q (w 0x1246202866c88cf 0x3e60ae825b01f1 0x5764f58a851965 0x2ec21b81c309e1) (w 0x10e4220842b085a 0x86221bc9eb150a 0xa8c5ae44e38062 0x3146f64507864a))) (q (q (w 0x143604a80228a17 0x71c7478b1f0769 0x146e18888928a33 0x147620981a706f9) (w 0x19644a082fd124d 0xa3411d451f8c9a 0x148623e84ba851b 0x148e20784270969)) (q (w 0x6660d281990045 0x83c08280450745 0x12c4334452585a2 0xb14083820e8a4f) (w 0x1cda083c2d1070e 0x27d2294c995162a 0x119c3c48529015a 0x273c4e383a90ad6))))))) (q (q (q (q (q (q (w 0xf84209840f1346 0x3264168840308da 0x11e406089f488cf 0x79432384670c76) (w 0xdcc4ff40c1820e 0x30616880c100de 0x842083c413138d 0x4421b9c2d1070e)) (q (w 0x8ec168810b069a 0xd3431d8e70869b 0x3041b981e503d2 0x190453589ce8183) (w 0xa34082434d9932 0xa3631d834c820b 0x39414d87750745 0x30416889c70f6e))) (q (q (w 0x8a072c28d020a 0xa3607482c315d2 0x18ec0f280cb01c9 0x1ac1b7837881cb) (w 0xb0e06082d10a4a 0xb0c0f480c10519 0x39607282c2851b 0x83431d84790b25)) (q (w 0xb44574837d130a 0xa3416181050182 0x1bc1b789fe869b 0x114c16880e5069a) (w 0x11410683a281cb 0xb0c08280c105a2 0x264c54389b68183 0x26e45438054841b)))) (q (q (q (w 0x103c05681cf102a 0xb0c64c80e50806 0xb44060810f022a 0x39c2072c105051a) (w 0x43c16181e508de 0xa3408280c1022a 0x306072813705a2 0x2f42072c3e51161)) (q (w 0x2fca082c52f0ace 0x22c2087c38f0b56 0x132a09bc8a31d32 0x6449a428d88da) (w 0x100c1d3864a8587 0x194c1ce853e85a3 0xd362b2852f0b36 0xbb21b9c4230129))) (q (q (w 0x13321bcc62f0c4e 0x12f21c3c11f0236 0x1eda1cec43f093e 0x19044e743a3817e) (w 0x3041f2c93f0032 0x12dc4564467919e 0x132e061818288f3 0x273c18989651399)) (q (w 0x23bc1378c990c82 0xa6c4e3856b0526 0x149664c88cf07ca 0x794294c0c3055d) (w 0x24fc164800f132a 0x84446784671112 0xb2629288cf0592 0x233c16785250421))))) (q (q (q (q (w 0x16a46e342118592 0x18942c383968a57 0x37bc728452d8c46 0x14f6281837c8a73) (w 0xf8429e45438826 0x22b432980908a7b 0x132c1888925132a 0x222432389a305fa)) (q (w 0x7a429e81e508ce 0x273429282cf0422 0xb24467834f0626 0xc446d488ac8123) (w 0x193426589950852 0x7a64e78313139a 0x3a22167c56701fd 0x794233888903d2))) (q (q (w 0xb2446782110122 0x1b943a98ad28123 0x199a0f2c5e70446 0x1d343748805090e) (w 0x123c14541e98ea2 0x7a60f482ed0912 0x134108c2a300ad 0x103c26e404d80a2)) (q (w 0x1ce43e080148517 0xcc40288111016 0x23cc00c88d8802b 0xb2634686a50067) (w 0x4ae00c812b11e5 0xca233c02f11dd 0x192c019c3a707de 0x23ca243c8ef0806)))) (q (q (q (w 0x122635286911d56 0x5f42eb80cb11c5 0x18e4472863511e6 0x132e04788d8891f) (w 0x23bc1738487091e 0xc471448f91e2 0x1df4297863289bb 0x34ac47482a30cb2)) (q (w 0x238c21489e911ae 0x239475583030752 0x393c60088d908ea 0x23cc10380190c96) (w 0xb9c243848f0c6a 0x101a243c46711de 0xb244774407880a 0x23c410386848593))) (q (q (w 0x1224017420791de 0x6446c83ef0c72 0x1226477872511de 0x122447782a50995) (w 0xa7c265448990da 0x1422247c8ef10da 0x10a44748ebd1ad2 0x103401c84f08a4b)) (q (w 0xeec1de85370a6a 0x1c4c5ba855d01b6 0x1e3c3ca87c904c6 0x76421484390f12) (w 0xf0a29bc56f0752 0x98c5ba855d01b6 0x15221e1c7950f92 0x18d4479864d142e)))))) (q (q (q (q (q (w 0xe4c1c683c3100a 0x15bc29285370716 0x20b423381d90752 0x12a424388b311b6) (w 0x23c424488e30806 0x21b4247846f11ca 0xf0e4778c0111de 0x2362233c48909b9)) (q (w 0x100c14f4487853e 0x100c00c8486891f 0x23bc392886d11de 0x137631d88ee890f) (w 0x149625583171121 0xc0c46b8d3f1b59 0x238c72388e509c2 0x2364471852511aa))) (q (q (w 0xf0c244886d0032 0xc0e26e848711de 0xc0c479863511dd 0xb2423388ec8607) (w 0x2052103c303040e 0xcc10388e90912 0x23ba019c8ef0606 0x37fc60042078996)) (q (w 0xbc47780330593 0xf5c40a430391de 0x27ac0c48c5e8787 0xf5c47180330f2e) (w 0x81c1f782e30c96 0x3604600446791de 0x192c1eb88e30066 0xbc477820707de)))) (q (q (q (w 0xc0c45982e308ce 0x192a181c8ef040e 0xc0c726446785c6 0xc4c103430391de) (w 0x23ba103c30311e2 0xb2447243038c72 0xc0c477802f0066 0x23544c487248593)) (q (w 0x22cc095863b11b2 0x23bc18188e50592 0x77a019c2070066 0x4ae2ac855d04b6) (w 0x377a103c4650891 0x1c641e2425b854e 0xc0e0998c5e8593 0x178c0ee832d13b1))) (q (q (w 0x112a196c7c913ee 0x18b414e448788ca 0x122632884ec853b 0x2cda265c2d71401) (w 0x302404444dd8962 0xa8c19d865905da 0x106e20d860e8a4b 0x2eca29ec0911215)) (q (w 0xa0c56c4545909e 0x89632c82248a93 0x682049c0930849 0x128c21c4195832a) (w 0x20c28941a18856 0x2215c65905da 0x1b3c38d400188ca 0x962095c12b1ca6))))) (q (q (q (q (w 0x1cec095425984ba 0x13cc1cf412b8e26 0xd7c5d4425d86fe 0xbc413872486ff) (w 0xdfc45786391146 0x77a1bfc8a7115a 0x71c12b41df8592 0x1d5a164c64d0952)) (q (w 0x2a62196ce43065a 0x5b6033819702da 0xe4421c81d312f9 0xbfc01941978852) (w 0x76c0ee836683a7 0x1dcc1488d9301b2 0x13a46a641dd8752 0x37aa148c34309aa))) (q (q (w 0x19cc69542ff8952 0x4f45cb43678752 0xa8c19d8ad2827b 0x128e1eb864a873f) (w 0x19a226ac15910e5 0x13ce2d181d11486 0x2494182c3050065 0x15566e884248aa7)) (q (w 0x17642abc6231c4a 0x220c2b389ef0ac3 0xbc31c887f1012 0x158e17186a50536) (w 0x1c922bdc27d12c9 0xca161c6390586 0x15dc4e3457d9426 0x162e0ec83ca8aff)))) (q (q (q (w 0x15dc4e385cd0a95 0x164e00c89468b23 0x92a2cec58b139e 0x20443a68739009a) (w 0x169619d8669100a 0x2a5c17681550801 0x20743a587530ffa 0x16b43bb8675103e)) (q (w 0x12c42d281b50b32 0x55619d82a30c9a 0x5542d2c3111159 0x284c01982fd124a) (w 0x7ec0fb81d5004a 0x6449f895b03fa 0x16742c8848303b2 0x5562ff858b139e))) (q (q (w 0x265445682530a95 0x199a0eac0cb018e 0x152c2c7831108f2 0xb5c0ea828b132a) (w 0x75606780d91112 0x7540fec3b91345 0x256c02685a483ab 0x94e19d8019127e)) (q (w 0x94e12989e30495 0x75454b87430e9e 0x943998a130066 0x6449f81fb03ee) (w 0x5542ce864d03b2 0x24fa145c58b139e 0x2a5c326801903aa 0x16740ec828b13ee)))))))) (q (q (q (q (q (q (w 0x7562c589cf02aa 0x1ce450982530065 0x75440288110e9a 0x273c0fd81f7004a) (w 0x12c28640258b16 0x129c25e840f08aa 0xf7430a86130a06 0xe2418083af00b6)) (q (w 0x126c20983cf0772 0x24fc118854b102a 0x15f449289cf0032 0x73c0f88155004a) (w 0x15fc2c881d90b16 0x55620f8958804b 0x16a433341d5893e 0x38ec17641f78c9a))) (q (q (w 0x1934151833b152e 0x6042708a7c84a7 0x15d44dc428b8c9a 0xba012c02508f3) (w 0x24e2012c02503b2 0x21a286c9bd0032 0x264a2bfc9cb0032 0x130c1f8458b8052)) (q (w 0x229a1f8c5c517fe 0xbc0fe44c38622 0x16762e080328b23 0x222218dc31b0065) (w 0x16be33785a58e4a 0x16bc446801912a5 0x106e141841a8b73 0xca2ddcdc908b1)))) (q (q (q (w 0x8ec1be430f861e 0x45405281168b7f 0x13bc00886b2814b 0x45619286bc8023) (w 0xbc218cc3190065 0xc4c44542f18a26 0x170632a877a89df 0x6f2100c2010899)) (q (w 0x26da115c1e30456 0x10d458c844d902a 0x2dc007893d07de 0x202c53645c7910e) (w 0xfbc69185c70f1a 0x221c0078d7f127a 0x145425d45c7938e 0x172e20180a10a2b))) (q (q (w 0x119a2e8c3131391 0x20643ef83ef07ae 0xcec31c89a10e8a 0x17741568c708bbb) (w 0x9dc19d82890ba2 0x117213bc7250b16 0x2bc21880a30f3e 0xa3a051c2ab023a)) (q (w 0xc3a13bc40904ee 0x1e3c4f68a7b16ee 0xc44455802f1be2 0xc4c4e4853b04ee) (w 0x1fc07c83ba8557 0x1c4c2d3845d0ab2 0x1e3c5a787950f92 0xea41c885670f12))))) (q (q (q (q (w 0x10a45bf820d01aa 0x12dc15586391342 0x14ec29783131392 0xbc05b843510b2) (w 0x1fe13b83111156 0x171c03f8809136d 0x9dc07883111156 0x117413f80fa80ff)) (q (w 0xbf43ca87c9124a 0xe442b384390f12 0x26dc21483a90a5e 0xbc72388091342) (w 0x12dc44380c11212 0x9dc03f83111156 0x159c70e82e880ff 0x147c21a844d096e))) (q (q (w 0xd7c18888ab1a46 0x1fc017865f04ee 0x271c03fc2610ba2 0x14440c2840081f3) (w 0x16042f584d10fc6 0xe7c1218265024a 0x1d3451c8c2b0f6a 0x12ac1518805101e)) (q (w 0x616170821881f7 0xafa058c0b116dd 0x8360c584e90522 0x9c435981510789) (w 0x211c0e28b8904f6 0x1041da84fd01e6 0xec2e7415183b2 0x15fc1f7848e8077)))) (q (q (q (w 0x62402e4261938e 0x272c54b874313d6 0x102431c89a101b2 0x15fc4c98261110e) (w 0x18d44e3828f138e 0x18d44e3405d938e 0x255c42c84de84c3 0x26dc32680f9119a)) (q (w 0x2b464a8e2284ef 0x12a45c3880b0f1a 0x3ea13bc27706b6 0x23344ab88590ed2) (w 0x2d8440289f701f2 0x242418888ab0812 0x9844e5857f04ee 0x271c4c989c900ba))) (q (q (w 0x9de118832081f7 0xca02cc23100b1 0x8c42ea427f8526 0xaae11885d28527) (w 0xca02dc23100b5 0x8c41134033852e 0x8be118822e844f 0x271c33783130afd)) (q (w 0x9844e542319392 0x154a118c23104c3 0x9344994297993a 0x22e464e802e849b) (w 0x10442bf8a5b11ee 0x33ec1f7808f1286 0x27dc59e82c2855b 0x45415184d5100a)))))) (q (q (q (q (q (w 0x18444b42c387de 0x2f6401740619906 0x3143d48225103e 0x4541618061049a) (w 0x56415684110afe 0xf341f789411286 0x154c04783ef17c6 0x93606c88dc80c3)) (q (w 0x23dc64e88091171 0xbc18289250c76 0xc3c4a180870a1a 0x13a030c061011e) (w 0x1e43a58085072a 0xa8c40f8d390042 0x17844928125022a 0x1354198802f060a))) (q (q (w 0x25042cd864d1256 0x21c03089430636 0xc3c0478be3011e 0x2a1401c80808043) (w 0x19cc2d38e9f13d6 0x1fcc54387cb027a 0xe440ec85090752 0x37fc4d2404f8aea)) (q (w 0x8631a802080c3 0x222c4d2818d0a0d 0x20614381ae80f3 0x222a042c17710d1) (w 0x32030c90d00c2 0x332c63c400d8012 0x24e208ac181146a 0x225c0e48dbd13c6)))) (q (q (q (w 0xc644a0808709aa 0x84047831b061e 0x4f600c8bfa8043 0x5de612878918b5) (w 0x2ce21680b30875 0x2332006c00b0019 0x14b41be41af81f2 0x269432689a68393)) (q (w 0x27604e8432855b 0x2512161c2e50b7d 0x2c6c20183bb0a0a 0xe441d48e070852) (w 0x1f143b987bd0f2a 0x35144414105820a 0x15bc68e42e9933a 0x222c00789968643))) (q (q (w 0xd9c26988fe8663 0x18ec31c89051202 0x4f4043435f8e4a 0x1ee17e807a827b) (w 0xbf41e6c1b7010d 0xf32218c6350bfe 0x4aa1e6c6350bfe 0x16ec00b879b0552)) (q (w 0xea40828b1b01aa 0x24041c8842909c2 0x119c23a846f0b16 0x22d432c852f0ace) (w 0xb9431d890f120a 0x10c449283cd0d4a 0x3c431a85ff06be 0x17fc09e4017805e))))) (q (q (q (w 0x1044201829f0c6a 0x23c0434017802e 0x4162ff848f01ab 0xa22095c3130799) (w 0x16a4392833b1aae 0x391c4ce413d8bfe 0x26ec19d82890bae 0x4f4017435f937a)) (q (w 0xd9c017413d8042 0x23444e8833b0512 0x24941af813d176e 0x4141e6812b0862) (w 0x5e00b86350bfe 0x17fc00b86a501a9 0xb9c1368556802f 0x1a9423384030536))) (w 0x85c2ab4105802e 0xb9c082837d021a 0x1a9423384030536 0x105802e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,124829523934498703456821303),(1,563012082607071317),(2,4612172457770383466516),(4,128657491853459),(5,128657491853475),(6,128657491853377),(7,5704785945),(8,27038940019217373397434599910185845447625615228934),(10,2576175538829464432596203228962822),(11,1121528813668597913),(12,1040449),(14,31435797993660752312082437),(15,212945636025510547506212257796),(16,2039852),(17,11678236816),(18,57728051781671),(19,1612345848116297735),(20,1121528812595060820),(21,132504104607902),(22,131403519107230),(23,2039910),(25,5192925790412318415673820450005036),(26,4685909891718998056985),(29,89464347776934416151158801),(33,9740061028098951421956),(35,10201727113),(36,7969822194543208087700),(37,11275534473),(38,52174774864004437486456014873999548422),(39,2535556246633138652910503655186438),(42,1736788),(43,427415755685924351888863206407067406483460),(44,112159850864685),(45,112160656171053),(46,1080980467190988896),(47,106115086909494),(48,76170222661923889082064937),(49,115464000900485858732531741),(50,140200686117008),(53,106114751733918),(54,12819243169),(55,106115691372688),(57,1630311),(58,122060287959190),(60,623986462939549739302179528759),(61,16711688250),(62,1117023015085490220),(63,136905305170032),(64,37783101282031964329943072),(65,11585127269531094720547),(66,64684246666870602789625884),(67,136902083477568),(68,1720444882952609847),(69,101166412513432),(71,2039873),(72,16644497448),(73,77380144857966262898753633),(78,14757800630218742456341),(80,9445732883617782431840),(81,26296719386516826498449427),(82,7969822190145161552008),(83,121506639339669),(84,117659959255191),(85,117108324352147),(88,10330559517483923038216),(89,1531274456545337363),(92,1531274456545304581),(94,13208377722364784074822),(95,12349284499),(96,106115154387097),(97,136353737359509),(106,16711680112),(107,3300651863962746514136990435403236947538280452),(111,1711436585461579821),(112,10256777031044749778962),(113,17114792022),(114,76775644946540422255878172),(118,15237474508084322050083),(119,963870386419851410),(121,10920936388788704559129),(123,309517654545131344499541573652),(124,16107511920),(125,138554572963952),(127,37783433336941039128518685),(129,15771910290),(130,9187564041574832005273),(131,1157561456628990048),(132,10805747849),(133,7969862727489610219665),(135,31435797993679996987162669),(137,1144045712696524903),(138,314466089824204997550519033876),(145,12482699315),(146,1720444884026351671),(149,16980582641),(155,76776087668398190882365468),(156,94905178124557991190765603),(160,136349710712872),(163,140203907735654),(166,136351791128660),(167,136900540416152),(168,3457018446619770456185209691309543514485964806),(169,15237573608719084118071),(170,9335169522662314295392),(171,9297978736455878959163),(172,136902083813440),(173,131957435752551),(174,126034501659974905484714052),(177,10957928986918277980201),(178,7084410014100092207265),(179,633898146012286766470004523104),(180,1441187618577834029),(182,67405584306251313444020377),(185,15385147566806989971524),(186,1441187618846138397),(187,549489737778880562),(188,108211478892378172973981734),(190,12953395348),(193,12282306708),(194,869291496448401544),(196,12544348967910376710169),(197,10330613552982870114321),(200,977398777151930452),(201,4612235514213554298921),(202,95668317429856),(203,4612194980716792701013),(204,95668317397088),(205,106113677910112),(207,88521223381088),(208,1531273906789842973),(209,1085473624411103334),(210,88520954880096),(211,106113677860960),(212,106113677795424),(213,50476711716525579218378774),(215,16107044904),(216,63473212944551049391407711317234270214),(217,4612194980716457140244),(218,15053106174029839482925),(219,2080833),(220,990910679573102745),(221,124825206662251983023669283),(224,15385147566806519750676),(228,5192925804920239948322110998577255),(230,163421384845592134983488684036),(232,111225787599528249327460393),(233,12953542700),(234,1139547060871864416),(235,11843318657611272298541),(238,71282143443773987913498933282004475910),(239,133711428365661822900557185030),(240,4169419077551399477273),(242,21103969154484576037927155391711821869),(243,92919941062758),(244,309521886043781437631295348786),(245,3800322045599231090729),(247,819750800968704103),(249,614082939415240471210860191769),(250,15237402456538739040281),(251,14020097521898190766125),(252,4612122903329330618397),(254,16643833942),(255,11843318657607983800361),(256,972894628373233810),(259,990910129817288800),(260,13134644785966536302633),(261,136353737285672),(262,28319716500493598951497059816717621619604303429636),(264,427415755685924351889047673847804501999620),(265,34155881038276063360483348),(266,132503030800542),(267,1076461477756739720),(272,25993897577256564964868112),(274,1950148257372397623),(275,1135037413527871533),(276,90673421233555328924459044),(277,129204361699491),(278,71335294169250961948958823),(279,105014837395501),(280,16107143280),(282,69273594953753),(284,1393934065102628239501694128520255545387679750),(285,106114550341785),(287,1153060608667132000),(289,14094726672420039966767),(291,8634067138275356352716),(292,1585335794821341216),(294,38386604771975918021410824),(296,1441205211434975261),(297,4686035977114931642390),(298,302088503152099495923960660009),(299,37783433323425292444082212),(300,13208337187768711503919),(301,1396146123604926483),(302,32040223973972566092587012),(303,479135186863247045510128742782848100204550),(304,16107159664),(305,124825428261896388948049942),(306,14094726672420039966751),(307,15975614521646103617591),(313,12618144956902162350102),(315,1135012671697158189),(319,106114751733804),(325,4686035998007800078361),(326,9408807860375689306208),(327,136905304703030),(328,421971237815191811144269818851914223239172),(329,9298226494919463764013),(330,136902083084329),(331,4685981958108659154985),(334,59153181376103936929467167914967744516),(335,1153058408301600921),(336,125908645748920),(338,1153058408100274329),(341,9298240007368015970349),(342,1144052858179510358),(345,14056981990751726837801),(346,3166831053069703132748883200831401373210902534),(348,31132127517084458569465881),(353,77380439803184168037630105),(356,38388006913699798067814441),(358,9445732883617581105248),(359,37783433332437439501148189),(360,1148554806526419040),(361,132504104542374),(372,68916667744236112624517161),(375,37783433332437439970910249),(376,3501383071578177821897209424914972315098333188),(377,37783433323428591448727593),(383,15385147574504645206101),(385,12953296940),(386,1531948),(389,14020088508101597437981),(390,38388006913699798202171437),(391,1581100),(394,2150158270166174178968100162125830),(396,1286188),(397,2072620),(399,6287906010875685696251216376569860),(400,13208364209366475923497),(403,1441187618846269481),(405,12885819456),(406,4169432591648816554031),(408,1135023664531472449),(409,126035128867289459990429732),(410,163424709612943488351884935172),(412,14610105065593773359110),(414,1477256001304002628),(415,1148557009375559900),(416,1121517267924459668),(418,3984960646214058680342),(419,4612172441275964211226),(422,4612194981816908152891),(429,12953510036),(432,94905178124557991190716445),(437,85837127524166368393043980),(441,72844274606351017906864224),(444,1414184712981143578),(447,1026926828382461980),(448,279804977834402329877377556512),(450,30529029805961730265759748),(451,2150123604822501389363800002658310),(452,1753287),(459,1144045712696664167),(460,309521885785522502704942096409),(462,77380661434344975260450912),(463,1414200105942573098),(465,136351791202457),(466,15302492357),(467,141304358969440),(469,1661881593176129561),(470,1144036915261194337),(471,130855172620390),(474,10920936392636995239961),(476,1761382),(479,84628238598039886771691528),(480,9445818462457472614502),(481,136904567365728),(482,1783450743219552262),(483,1783483732595408962),(484,13134590742770135441449),(485,2089062),(489,132507192090726),(490,38388006967749042118598741),(491,136903762026592),(493,136903762042976),(494,132507191599206),(495,304565894498710824090092585028),(496,141304358510688),(497,9445877012551163289703),(498,16644571319),(499,1080995318114664551),(500,128452353245149422426816524),(501,1080995317913362535),(502,77379222417164391754752096),(503,141303955857504),(504,1153060609002914021),(505,141304359002208),(508,15369609357),(509,141304224686176),(510,1765436344710070278),(511,1805968741356404742),(512,1841997538375368710),(513,136903761535072),(514,139103053717600),(515,9445872501803837988960),(516,1581114),(519,119311307055200),(521,141303418986592),(522,122610379333728),(524,139103053258848),(525,13577312604388730445841),(526,121510330343520),(527,139103053652064),(528,132505178579040),(529,132505178087520),(530,114912656490593),(531,131955422757008),(533,3501389877225516240667385718849260093448437764),(535,121510330736736),(537,14757800630218742456338),(539,4649849670899222099299240603531206616561197062),(542,140202699579488),(543,140202699612256),(554,122610244640864),(555,465527381592427747897075036471949531414534),(557,140202699120736),(562,119311441764448),(563,1153058408301600937),(565,122610379268192),(566,119311441272928),(568,122610378874976),(569,119311038685280),(571,121510599204960),(572,136354743525417),(573,977398781111894113),(575,1117012018962038881),(576,1117012018827821153),(578,122610110832736),(579,990910129816895584),(580,309522188201462863696125640710),(581,122610110439520),(582,121510598811744),(584,1153060608667197536),(589,121510733455456),(591,139103053766752),(592,121510732996704),(593,1153058408100200544),(595,9445723876418527690848),(602,9445732885817342951520),(605,9445732885817342558304),(606,9445732885816805687392),(607,8191345279406278180960),(608,1135028616360591457),(609,125357278396444),(611,9298154428527721807969),(612,9482770506746634436705),(613,14295769241),(614,262470491963644309505084358662),(615,77380587593335381035753568),(618,136902083084312),(619,9298154428528259072029),(620,13577312604388730871856),(622,12987070831176628543513),(625,101166882299913),(626,51513588684943768367647043364053131289),(629,15053020599040051159106),(630,32040260867452464355491846),(631,106113073643544),(632,262470491963644302907209203716),(633,37783101295542764218720297),(634,85837127659278206108901395),(635,132506520862933),(636,37782732347150489736290345),(637,7969952812676766965910),(638,6003850765341340877602717576667159),(639,1144036915530088606),(640,77380144785897670455730272),(641,106114550341728),(643,3210026235240525332505),(645,1026941675615387795),(647,4169428067158065602601),(649,2150123604822501335320604474130436),(650,633897843854618839655090618464),(651,77378373754333814680977566),(652,37782732347130147831619609),(653,106115086336028),(654,72844901930778955745534048),(656,5192910943897813697038076922232928),(657,5192891136857185126445680392536160),(658,115464001319387698850914359),(659,1711436585126076445),(660,136353737539746),(661,309521885785477477703784570905),(667,17115778067269610577007001143332904966),(668,38388006967746290587754541),(670,16643440680),(673,72844901930778955745706080),(674,279807093712908618807726342169),(676,111225344855152483302219793),(680,12819226787),(681,475180),(682,7711657858301458456673),(683,77380144857937673381552225),(688,77380144614738894986797153),(689,616566984465955562667859779608),(701,38388006967746843094917161),(702,16175112236),(705,136903493230745),(706,1022575348745992497062811754541),(709,1121512868400726100),(712,835670),(713,16644038780),(718,132507057823788),(722,10201579544),(727,17114005528),(730,1117025214645616684),(732,16979787800),(733,36875853483470836132790322),(736,1720444884228071486),(738,139104396026052),(741,633900564601822753883537145952),(742,1117025214645706970),(747,572025878663061589),(753,108203030288100962167349295),(758,13503584177088541573166),(768,4169428086951154196500),(783,37783433354950489835978820),(811,1720444883154198590),(821,1396185707433091110),(841,1157561452132696160),(855,14499438098204019703812),(857,14647012050793696116740),(858,14794586003383372529668),(866,2892119),(867,3481897),(868,3514709),(870,3547417),(872,3350793),(877,13577312600539970150445),(881,129661279064764051601522700),(884,1896082519909613618),(889,3350807),(892,3449113),(895,1711436586065731685),(900,3416349),(902,3547421),(903,1085497817693896828),(905,3481929),(906,136350851711122),(913,3449129),(914,2039934),(916,3547433),(924,3547437),(925,3481959),(930,3449143),(934,3383611),(935,3416379),(937,3547451),(944,3547457),(948,11437553339481406758953),(951,3449161),(952,3481969),(953,3514697),(965,13208364209366676987945),(966,3449173),(970,3383639),(986,3514721),(987,16644325522),(991,15385147566807795408932),(992,3449189),(996,3383655),(999,138549337931900),(1003,1053962173263904832),(1005,14462751817976563679278),(1013,37726427276999447647827781619569840230965583069188),(1015,279807093712985200343967465501),(1018,4685981958111746170921),(1020,1396148323769245737),(1021,10920927381589718278152),(1022,129660873038216801711955976),(1025,76468358412668694836879392),(1028,140754200338601),(1034,1876180),(1052,2080894),(1120,12101573075742717829188),(1161,1139547061341757658),(1165,33249297426088229970690070),(1170,1523770),(1174,16644579452),(1176,11806425167262682292249),(1196,136355147104460),(1200,38386604771975919095193620),(1208,828762940978290711),(1257,12986944727088997072925),(1263,208915598770235),(1268,16980517093),(1269,3416405),(1270,3481957),(1271,4685968447862754517079),(1274,12282175636),(1275,3383607),(1277,31132238197548901095252000),(1280,14295695513),(1281,14295687321),(1283,3416445),(1293,208922041360492),(1296,1711436586065502237),(1297,990910679572750483),(1299,4612235511464171552818),(1305,4686036006804967432240),(1306,12987079838376689066016),(1308,3383679),(1312,314473646385435442063478226985),(1315,4612172460518827106333),(1316,4612235510914550038560),(1317,1896072622425800721),(1320,3468402264857574424596),(1331,38387896215219308503482400),(1333,572019281996030039),(1334,1711437685778554909),(1335,12416393256),(1339,1139547609419489464),(1341,1603340847884836949),(1344,1053968221517553861),(1346,3416421),(1348,4169419077552741654569),(1349,1053962173935091798),(1354,1153060609002799309),(1359,229256563753019),(1361,1711437685778587693),(1362,14295572633),(1370,12101532543345400250376),(1371,3137917),(1374,14093884496543493054526),(1376,4686035995258887225412),(1377,11585104753182225391642),(1379,34155881083312060976439332),(1380,111225861386506744800010320),(1382,1148557009375551696),(1383,4686036006804966973481),(1385,11585127269531094761514),(1387,208915733127276),(1395,1031445275444158669),(1396,9445602264932320223377),(1400,89464311135655545251635236),(1402,210564866326620),(1404,4612172442925231693872),(1406,4612194960923368546349),(1407,11437445230550093021225),(1412,3514649),(1414,9445818463005819019433),(1415,1261030437799796756),(1416,10330613552983138574356),(1418,1531279404482338836),(1420,12544240887016877957140),(1421,1540287703718486101),(1424,21103462062050184341684463836409978886),(1429,31434469602905265302405128),(1433,13208440776058035019863),(1438,11437373172956055093273),(1439,37783433377477285340905520),(1441,37783433354950489835978772),(1442,140754200232129),(1446,1441187619047579689),(1447,32644834507279763577151508),(1448,37782916828106975730884644),(1449,4612235510914080219156),(1451,1139532766214004890),(1452,32644797613767974040444964),(1453,2398292919958219440136),(1456,1711436584387567645),(1464,10330568524683177787400),(1471,1531274456680013844),(1475,208915733127260),(1478,871613154393576503571420692549),(1481,9445818464106203160752),(1487,140754200232089),(1488,13208440776058035019814),(1495,90673421170501635002310673),(1499,138555176222806),(1500,1878070871991263261),(1501,138551418126364),(1503,129758144225455),(1505,34156139369251541724037128),(1506,14093884496544566927422),(1507,15680241429891131383856),(1509,136899398647832),(1522,26297272838376434461474824),(1529,32644834507279763107266628),(1531,136350716993639),(1535,1153060609002873052),(1544,14093884496544566927454),(1546,16912932988),(1550,10920927390935567114248),(1553,12544240880419607257117),(1557,124826276785104381853261853),(1559,4612235519711112765476),(1565,13134568226422339739683),(1567,1135035763589218428),(1574,89464347821974261319671843),(1578,9187181180074725203996),(1587,1441187617638129681),(1590,1531305793096949828),(1592,11437553315291882373142),(1593,1441205211434975257),(1594,11806353092075116109849),(1598,16175161573),(1599,13134568228071808999492),(1601,1711436583582261277),(1606,1585320401322631191),(1607,106113072857112),(1610,1876037),(1611,68725584339012),(1612,1499238),(1618,37783433354950489835864084),(1626,107606942218116410311876649),(1632,37783433377478385121165392),(1633,14093884496544365551703),(1635,37783433336941040000933929),(1636,13208945174268498165830),(1640,314473646385444452012183502928),(1641,38386973832960382815485977),(1643,32644797613773472068378665),(1645,4169428086949006385193),(1646,129205166981283),(1649,10330361346456203501573),(1651,1026941675816788172),(1657,1715938534814793778),(1658,14130669882906021011494),(1660,125358822826132),(1667,9482747966749674209344),(1673,267426484283635825972804730948),(1676,120960776315033),(1677,13577312605487772336169),(1680,124825649627337670324174870),(1686,534854781291855223646099546248),(1688,272378244514564324466885058585),(1697,12101573075742046683144),(1700,4612235519711112724528),(1703,12987070831177568067609),(1704,13577375657532561612897),(1707,4612172463818771538005),(1708,4612235519711247114276),(1715,14093884491596093153335),(1717,9482747967849185853504),(1720,982944339723124794798035222532),(1721,65289853441461269392728214),(1728,12618036865013412978713),(1734,103669226418631031535222806),(1735,2109625644049131916409294293352470),(1736,31435871713096798380015638),(1737,3837386685925653004313),(1744,11745296521),(1747,102761830983068565259853837),(1750,14093884482798926389303),(1752,9445818447612454936752),(1757,14295695507),(1758,4612194984565418467353),(1761,37783433354957087979569237),(1763,37783433354947741056475161),(1771,1076461477823897769),(1774,1067482317055287450),(1780,1585320401322909713),(1785,12655038458795020525655),(1786,15237519572122034954262),(1787,1603340847884836900),(1788,4169428079252424933401),(1791,463918594066292761),(1792,4381530368342878032642343640907921),(1794,4612194978514614853657),(1796,125358822826137),(1802,1711436585126076493),(1805,15385147566806989971476),(1806,37783433336941039598608429),(1810,1153054011731583152),(1811,12101532540045724295185),(1813,107599010140684363212816420),(1814,131956697014313),(1818,1135043461647204461),(1822,11474424287090700599338),(1826,4612172460517820334109),(1827,1153058408234492057),(1828,1053962173263577112),(1829,26296534919090384597655577),(1836,1711436585461456925),(1837,1441214007528112169),(1839,14056905430107817541668),(1847,16980574252),(1848,136350314733717),(1863,13134644787066249257001),(1876,11141406763),(1898,16644530220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10941e883971c49 0xa6c10c81c9008a 0xbc20182c30476 0x1a94233829b020a) (w 0xb9c41c8019010e 0x5e31a85ff002e 0x188c11d810d042d 0x41614d85550392)) (q (w 0xcec2708cf50cf5 0x23444868bb703b2 0x28e4092410d8cb2 0x175c5368901100a) (w 0x4dc17e8925021a 0x724311819d0bb2 0x391c4f485ff0b16 0xf8c08282a50e4a))) (q (q (w 0xbc31d864b0806 0x18d400b86a505ca 0x1c3c2eb8a8a821b 0xc0417b84c1092e) (w 0x19c16183ad06ba 0x162c086842500d2 0x27a431d8e470bfe 0x16c4392864b0806)) (q (w 0x18d401783e30a96 0x5c17286a5054a 0x1304292807a80d3 0x175c4808a8b0622) (w 0x1984402874d1472 0x17fc2c5864d0952 0x163c3928e4713d2 0xf8c152854b0b62)))) (q (q (q (w 0xbc31d864b0806 0x18d400b86a505ca 0x13ac1c68536821b 0x17a42f38401099a) (w 0x1c4c39d8e270abe 0xea42418b1b0f36 0x30fc2b781d909c2 0x24345db886112be)) (q (w 0xac0a5810d11a2 0x152c2d8810500d2 0x27a4201872507c6 0x162c017863b0c96) (w 0x17fc35282e5054a 0x17fc06a80170c6a 0x5c1898060802f 0x17fc0478087005e))) (q (q (w 0x2eea034c6390c76 0x17fc04780870256 0x21c00b84ee81ab 0x34c2082c5ff011e) (w 0x138448685670ac2 0x23444d2829b0c76 0x18e408280690e4a 0x21c017852f0d4a)) (q (w 0x1a609585ff011e 0x416030880911a1 0x18e409589bb0c76 0x1a401786a5002e) (w 0x1a62ff808f010e 0xea405b84e317c9 0x24144ce858b01b2 0xa6c31d863907ae))))) (q (q (q (q (w 0x220c35288c908ce 0x23c043802f002e 0x18e4174410d8bfe 0xc5c453810d0c76) (w 0xbc03480171376 0x4de2ff808f010e 0x18ec31c89e90209 0x1a9400b802f026e)) (q (w 0x4162ff808f010e 0x1e243ca8d81005d 0x269448680b7162a 0x35431d812b1116) (w 0x5c1eb83db0b16 0x1a42ff808f010e 0x21c352864b020a 0x2402034c5ff011e))) (q (q (w 0x1bdc390884902a2 0x371c0bb842d0e86 0x163c0028b430382 0x193400b82e90a96) (w 0x12dc31d802f0e4a 0x163c6e340d580d2 0x434404854b118a 0x1a4392864d01aa)) (q (w 0x21c352864b07b6 0x223a06ac5ff011e 0x130c40481058622 0x17fc04780870d4a) (w 0x4ac18880848257 0x18ec32583db002e 0x23c04386a5005e 0x2dc06a412b8bfe)))) (q (q (q (w 0x371c46240d58256 0x152c2c7812b1012 0x1c94326802f0ade 0x1a9432583db00d2) (w 0x3542ff808f010e 0xbc174810c81ab 0xf6c00b812b0c76 0x23c04386a50c96)) (q (w 0x35601080d50bfe 0x1e546c083111145 0x29ec07f87bd0a36 0x16a431d802f0ace) (w 0x192c1ed80d50042 0x17fc04780870d4a 0x35603487250c9a 0x1a9406a84a30051))) (q (q (w 0xa62ff808f010e 0x1a9432582a108f5 0x5c2ff808f010e 0x18e400b82e90052) (w 0x9cc2ec8df281ab 0xea406c829b0aae 0x3fe4518893111e 0x36451a86c504e5)) (q (w 0x43645a88c50752 0x434404828b1339 0xc4407f81810962 0x21c35280d50c72) (w 0xa432685ff011e 0xbc31d872500d2 0xa6c664855681ab 0x28d428888c50762)))))) (q (q (q (q (q (w 0x14bc2b387250052 0x1a9431c80d5005e 0x3fe2ff808f010e 0xc44191830d1145) (w 0xa6c082410d86fa 0x3fc0b88181021a 0x1f043da8e8f0a7e 0x2014405880f0f92)) (q (w 0x1c94014864d0cc2 0x18e4017852f0ace 0x17fc04780870d4a 0x1a406a80210b52) (w 0x21631d808481ff 0x5c14d8105911e 0x23c0438639005e 0xa407f84b10bfe))) (q (q (w 0x64c010410d80d2 0x4ac2ab888e8257 0x228c4f785d9021a 0xbc2b387250c9a) (w 0x21c352863901aa 0x3fc25885ff011e 0x21c18880690052 0x220a014c5ff011e)) (q (w 0x840178809059e 0x119c1eb858b0c9a 0x5c39285630d4a 0x23c043802900d2) (w 0x23c0438c8f0bfe 0x35600b80290bfe 0x21d4410804f1795 0x10e425b8c8e809f)))) (q (q (q (w 0x292c26640ff8f12 0x14d42f484b31016 0x157c5608ad701ba 0x10a43e482630aba) (w 0x21d441080ff0752 0x32540ec856f0852 0x163c2d88e490906 0x18ec43783e30a96)) (q (w 0x1a94017804f1106 0x1c942ff808f010e 0x21ac31a887f00d2 0x13e014801701aa) (w 0x1a9402784a310f9 0x5c2ff808f010e 0x36b403d404f8052 0x23c04381d919ea))) (q (q (w 0x35443584e10bfe 0x5c014887f009e 0xa40178bcb0e4a 0x21a00bc639002e) (w 0x184468402985b2 0x17fc0478028809f 0x10040da4017802e 0x34c05780fc8053)) (q (w 0x71c2d4833280c3 0x1ee0fc890a80d3 0x23c44b40d5939a 0x18e4072802e81bb) (w 0xfbc1e1846681cb 0x37431a80e501fb 0xdfc45540ff802e 0x37606e80ff002e))))) (q (q (q (q (w 0x22c400c82d9112d 0x18e404240ff8c6a 0x192a042c0dd111e 0x3fc201810d87de) (w 0x2902095c019112e 0x18d4458864d18aa 0x168c06e888f04fa 0x4de00b88ab0042)) (q (w 0x4f63ae877109b1 0x18d4458812b0109 0x412042c02f026e 0x37631c802f01ba) (w 0x225c06e840314ed 0x22bc31a88b10032 0x18d407280ff010a 0x2c40a84085802e))) (q (q (w 0x21445640b18082 0x3761f98490810b 0x1402072c0cb06b5 0xc4404240ff8352) (w 0x9f40eb8250820b 0x4de18c80848257 0x2120a5c41709e5 0x168470a4151883a)) (q (w 0x706064808482ef 0x72624c84b108a2 0x52418183f500b1 0x35cc1a0810b0152) (w 0x72404280c9033a 0x30417284990962 0x20343b88d5080b3 0xbc00b80f90153)))) (q (q (q (w 0x168c010410b8cd2 0x3e402c810b0293 0x203202cc0171072 0x42e2b685e1178e) (w 0x1fa408b876f0679 0xe2c56480c9033a 0x12c40e48505010a 0x1dc420b86068193)) (q (w 0x5240648669101a 0xb94017856d0bc2 0x1dc40a48d508193 0xbc0648c111036) (w 0x193400c8d6b118a 0x6765dc87968193 0x9cc06780cb0091 0xc4404283a9033a))) (q (q (w 0xb9441c80c9005e 0x197c00b84c900b2 0x2adc06f40598c72 0x178404281250962) (w 0x304017831111fe 0xc2c04240c18042 0x9f401783110216 0x132401080c11186)) (q (w 0x164683865f002e 0x132420488390032 0x1665cf865f002e 0x164060c3ef053d) (w 0x16641c801902b2 0x264c0c88a6b005d 0x16423a846f0806 0x269202cc839002e))))))) (q (q (q (q (q (q (w 0xbc31c80c994d6 0x304189810b9392 0x16402a847509aa 0x20e400c801701e2) (w 0x30600b810a80b3 0x2504172810d1072 0x29da085c8390032 0x640ac810b05ca)) (q (w 0x640ac410b9072 0x5241ea410d9072 0x5242eb89a08293 0x42c41c8639002e) (w 0x34b20a4c02f00b2 0x172c0508067011a 0xb9431c863b002e 0x30420cec3ef034e))) (q (q (w 0x19340ce84db15ea 0x20e400c81591072 0x109c0e98032833b 0x13fc66883cf0b46) (w 0x12ec20584db02da 0x119c31d8e47094e 0x67c08682e507de 0x67424c84b7010a)) (q (w 0x193402c80170ad6 0x412019c8390bc2 0x294700416d896e 0x52401940a5808a) (w 0x197c07d802f0216 0x16421a80170216 0x26942d183d48067 0x20e453582ac8217)))) (q (q (q (w 0x67618980fa8293 0x205a0e4c3130219 0x42c66185a305fe 0xbc2f081490192) (w 0x434010819d0392 0x20e4019846f0806 0xce02c8435002e 0x95a02cc19f0109)) (q (w 0xf2c41c410b8952 0x31c58c8084821b 0x23c45c4149815a 0x67e31a8032833b) (w 0xa20e4c2d10065 0x199c10e811f0236 0x1d4440582eb05da 0xac28e40298ca6))) (q (q (w 0x74e1d482628057 0x75e19d8539005d 0x2494392863b116a 0x6bc18988d105fa) (w 0x6744678021002e 0x334042419d919e 0x7e600b81ae819b 0x6449f4217919e)) (q (w 0x95e00b80e28477 0x16cc1fd846b0c35 0x98e2f885b3067e 0x1db2136c00f127d) (w 0x159c08783bb086e 0x152c4dc83910a5e 0x15e44ad885d0636 0x19b420c80850932))))) (q (q (q (q (w 0x59405083a90816 0x15412b8bbf0c82 0x374341858d05ea 0xf2c2f880170b66) (w 0x192087c3fb04c6 0x98c341810f01fe 0x2b32032c5f107f6 0x16cc336806508ee)) (q (w 0x5c49f406587f6 0x1b433e862281ff 0x5c0ea83fb097a 0xe740aa406d80ca) (w 0x142c097410f897a 0x125c02a812f8612 0x2a542d7800d001e 0x12340ca819917fe))) (q (q (w 0x1a0c07f85f700ca 0x43c033806d07f6 0x19e1fd8065002e 0xfec00b8065021d) (w 0x2a5424b800c821f 0x8c087848d02c2 0x1a0c2fb80ff00ce 0x19e03283fb00da)) (q (w 0x1a0c0b5831d025d 0x148406e8b570c26 0x11dc5ff8473002e 0x1084032800d07f6) (w 0x5c49f863f00ce 0x159c1c88bf280db 0xea44dc80dd8a5e 0x5c33682570b1e)))) (q (q (q (w 0x3fe1fd8bff0796 0x11dc036840f00aa 0xcfa033c0670816 0x2562036c067082a) (w 0x19c21f806d0b86 0x3fa033c065002e 0x133c25a89950816 0x5c489843f093e)) (q (w 0xcfa033c06707f6 0x5c4ac8067093e 0x5c4ac406580ca 0x19420f833e80db) (w 0x91a032c31300ce 0x10aa033c405081e 0x8741c340ff8446 0x1502087c2eb05da))) (q (q (w 0x6f2097c5310b2e 0x5c11d415583ce 0x19618980651072 0x26e44d183a901b9) (w 0x104c11d869281bb 0x4320b0c0170bfe 0x145a0b2c0170476 0xcc44a0416b85c6)) (q (w 0x7562178ae6832b 0x12442e485b700cd 0x95e262808480cf 0xe841e980930781) (w 0x1942e285bd07e2 0xcac2b789cd0d42 0x24e0db85ff002e 0x98e2bb802f138d)))))) (q (q (q (q (q (w 0x11e2049c56f0126 0x212139ce2d002e 0x2c240808311026a 0x19ac12682530e92) (w 0x10406c82fd124a 0x242c41c84cb1112 0x242c0128253802e 0xcac0498c990b22)) (q (w 0x5c2b781b70bfe 0x73c129402584e6 0xe244d183af1932 0x6de1dc8093802e) (w 0x96012856f04c5 0x1ee44fb86cd0419 0x2d405783430f5a 0x36408a80351a9e))) (q (q (w 0x2fa01ac4b109c2 0x9440a40bf85ae 0x4562cb8584804b 0x9ca106c49903ed) (w 0x1ec4924025804a 0x2dfc14689a280f7 0x190441c425380e6 0x268c5a9825284c7)) (q (w 0x2884405878d0c7e 0x32c4ca84b7015a 0x249432980c7010a 0x20e473789cd1daa) (w 0x32644fa830f0476 0xa2600c810c84a7 0xc6c04280d51249 0x38a06ac319060a)))) (q (q (q (w 0x1e4a071c2550852 0x194c1c8844104ce 0x12dc4858925064a 0x26e41298305139a) (w 0x32c4ca80ad0afa 0xc64042831b055e 0xc942a942558746 0xa362a8835884cf)) (q (w 0x95612a830f127d 0x55214fc2671cb5 0xa7c17588cf0436 0x2014408874d0ec2) (w 0x24fc4ca82671442 0x194c157830f0196 0x21418289250546 0x242c18d89cd0632))) (q (q (w 0xe8c12a89c704a6 0x1d3409c81cc82ab 0xd1c00d8805023a 0x166c1a68d590dfe) (w 0x153c4dc401b8ca6 0xc94151850f0036 0xc1449282531216 0xc64042830f127e)) (q (w 0x271c18d89cd02aa 0x6e4ad885d04aa 0x12dc1c58c6d055d 0x21400d8a01132a) (w 0x2734405878d0632 0x28044ca8c830636 0xc641828085124a 0x1d6200dc31b139a))))) (q (q (q (q (w 0x273425b8e5b153e 0x271c18c831b010a 0x242c1828925064a 0xb5c49f8a6f04a6) (w 0x2be209cc57d0036 0x38a0aac9cd1c6a 0x38e19282a30ca6 0x5562ff828702a9)) (q (w 0x24944e680e30511 0x94c48583050636 0x8ec41c893f14de 0x4e44dc801b05ae) (w 0x4e624d844a81c7 0x94c06a41cd881e 0x73400d82d7127e 0x95607189950196))) (q (q (w 0x1f612a807d0a95 0x163457f821b1c79 0xc9415185f10512 0x112a133c90b124a) (w 0x16d41338959085e 0x3542078155138e 0x24944e6865300fa 0x32c12a83050636)) (q (w 0x24fc41c80e3132a 0x6c53782d70476 0x307200dc2531216 0x1f649f804102c6) (w 0x35649f8af91215 0x30ec0dd81fb0489 0x71c299821f0552 0x1341b5805681c7)))) (q (q (q (w 0xc1c04240578546 0x58e21e883882ab 0x8820ddccf30cc5 0x10458781010132) (w 0x886010899483f7 0x1f9a122c31d0109 0x167c36d85710f7e 0x942b783ca84a7)) (q (w 0x21425c80fe804b 0xc3c18881f7073e 0xa8c19d880b0ea2 0x9562108db081ff) (w 0x12f404a84550045 0x16c04983dd0c26 0xf2c24d8311090e 0x152c27b804b06ee))) (q (q (w 0x15f40b084cb055e 0xe944678065139a 0x6da049c16104aa 0x152c1e581670c26) (w 0xe940498445088e 0x9544678065139a 0x144289409382c2 0x20e2028c13f0286)) (q (w 0x5c4ab409587e6 0x5c44341b792b6 0x10fc41c42559112 0x217400b885884cf) (w 0xa7e19483608513 0xb420dcc40f0371 0x5c03f42a585ce 0x6e010801a80ff)))))))) (q (q (q (q (q (q (q (w 0x16d2154c0170b99 0xa9401942ad802e 0x8d600c82348067 0x7fa08ac65b0229) (w 0x34c05141ff84fa 0x34e2b784fc8147 0x7a20f2c65b03c9 0x18fc41c41e98ca2)) (q (w 0xb0e3488838854b 0x20e2167c68b1071 0x1a0441c42d18d2a 0xb9e33e883885cb) (w 0x20e20a3c1471071 0x17dc41c42e98be2 0xbfe33f883885eb 0x20e2180c34f1071))) (q (q (w 0xd4441c43038692 0xc361a98838860f 0x20e2188c3571071 0xe9c41c431786aa) (w 0xc761f088388633 0x20e2194c45b1071 0x19bc08943318d06 0x4a609480848227)) (q (w 0x212093c1270109 0x31c0424145828a 0x2162508084818f 0x16a098c1330261) (w 0x4cc263405b8266 0x4ce0998276867b 0xef213bc59f0689 0xea4300827701ea)))) (q (q (q (w 0x1f143b983910ad6 0x14e207ac59f14f6 0x126403442778676 0x53c0e78df8867f) (w 0x135447b802f010e 0x22e40ac8639126a 0x112a043c63b052a 0x544225414f84ae)) (q (w 0x1d20acc40f0382 0x250203ac46502c6 0x1f6a0e0c93d00ca 0x20c09282230d5e) (w 0x1d3451c8243073e 0x3ac02441258676 0xfa2024c9a308d2 0x16ac2578053071e))) (q (q (w 0xfc13d87fc80a7 0x268c6698254807f 0x19346e340eb924a 0x9ee4e689a304aa) (w 0x24944d1896104a9 0x5c2ff827a852b 0xb5c03281050b1e 0x2054113434380aa)) (q (w 0x108c08986228693 0xd2e037834b06de 0x5be0d3816f0055 0x5ba1a5c4130695) (w 0x32641a5802b01d2 0x135c1ec849504c6 0xae1fb8065020a 0xcc2006c00d0fad))))) (q (q (q (q (w 0x150c23880e985ea 0x5be209830106fa 0x188c10c8423008d 0x41450084d6808f) (w 0xc3418380228603 0xd2e0328300860f 0xd3614d8413008d 0x9521a7ca011029)) (q (w 0x9b600b85ff04da 0x6c136849b0441 0xfdc00b830f12b2 0x5c1f242218b0e) (w 0xac323827a86a3 0x163c2ff835102de 0x126c02a84930c2a 0xfdc2c38959010a))) (q (q (w 0x15a015c065002e 0x21744ad833b0172 0x204438688050e9a 0x2dc333880b0f1a) (w 0x19400b89cd0ca6 0x371c4d182a50b1e 0x273417e89250ca6 0x15e2c78065002e)) (q (w 0x126402b834f1111 0x21403282210526 0x161c4ac849b00aa 0x5c015890b07ee) (w 0xac1a7826c8057 0x5c4ac849b00aa 0x1941fb82210526 0x9b402a402b8b0e)))) (q (q (q (w 0x161c1fb800d0936 0xe34327831480af 0x281c0b982030cce 0x157c3e987cb0e52) (w 0x268c48d83a901b6 0x764050856f08da 0x124c17a81470332 0x24fc48582790906)) (q (w 0x29bc4ac801b0476 0x5c02a895b10ba 0x17641fb858f0932 0xb2c30985870c22) (w 0x80205cc02b00ae 0x103c065800b0012 0x2e44e640098936 0x19400b80570012))) (q (q (w 0x2732005c58707ee 0x2e60328057802e 0x140c05082a508f9 0x13920b7c01705ea) (w 0x386c00287430e42 0x44c127895b061e 0x161c2c7849902de 0x242c24980b90c26)) (q (w 0xb5400b88cf058e 0x2c16b8255016e 0x184402a85ff0056 0xee41a14005810a) (w 0xac0058005028e 0x161c1fb801712b2 0x1424d8958800b 0x161fb80170b0e)))))) (q (q (q (q (q (w 0x2e1fb849b00d9 0x5c2ff82950339 0x382405682fd1216 0xaba015c01719f2) (w 0x11dc221862306ea 0x16c420980050056 0x4341dc8c990016 0xac0d181028057)) (q (w 0x5f4015400b8016 0x135a005c00b018a 0x194082830f0692 0x370a005c00b07ee) (w 0x5c4e689b90c9a 0xae2c7849900ca 0x5c01585671371 0xb541a6402b8016))) (q (q (w 0x1400b88cf00db 0x242a081c00b0ade 0x1bdc39080b10c8e 0x2dc70d827b0e86) (w 0xaa412a88cf010a 0x1b44e6895b10ba 0x17fc015859d0206 0x163c24c8065002e)) (q (w 0xab2002c00b000a 0x193415489b905de 0xae00b89cd002e 0x7a429f80d109d9) (w 0x1d343e082bb0106 0x202c19d82a313ee 0xbf43338925100a 0x14bc2b385791216)))) (q (q (q (w 0x26e44ac8091055a 0x193442e82a904aa 0x15424d802b0172 0x19400b85ff000a) (w 0x2c1fb858f0932 0x1941a78226800b 0xc3c16b83f70696 0x140a002c0050057)) (q (w 0x1b6209847101d2 0xc8c183801d063d 0x27dc1be82550546 0xb5414d802b1216) (w 0x199c4678091100a 0x17fc297856705de 0x256c209858f0932 0x5c4e686530016))) (q (q (w 0x126c40a400b80ca 0xf6403283f70526 0xc3c00d826c8057 0x5c24d89950056) (w 0x5c002823a8057 0x2c1b8806c810b 0xab417e8105124a 0x5c01582a91372)) (q (w 0xbbc086400b810a 0x27c1c784f080db 0x70c0e581e90576 0xa8c1928ac30a7e) (w 0x242c2b3852f1bee 0x256c0368091021a 0xfdc4ac857910ba 0x20143a689f7010a))))) (q (q (q (q (w 0x194c333880b0f82 0x26e4156800b127e 0x5c4e6802b0552 0x24942c7849900ca) (w 0x55467c84d680db 0xbec20a8329014e 0x1224333409f8662 0x1ef440280610a7e)) (q (w 0x364c0fa81db0dea 0x2a940b88255014f 0xea429785670142 0x9540bf80a68163) (w 0x12640a880b1081e 0x29e1d4852f0ace 0x26541c884291a25 0x8c4678423014e))) (q (q (w 0xc4418b82ff19ae 0x14bc4d1809f0646 0x17fc08682a50ace 0x15e442e858f0932) (w 0x24fc15489b90b12 0x1944e682ad0016 0x21403682631216 0xfdc01589590b0e)) (q (w 0x152005c01702c2 0xcec0874023801e 0x8441cd810e8057 0x11a467c406d8676) (w 0xa0409e8930810b 0x271c2b889b8813f 0x2c60ab8926814f 0xad205cc2e90b19)))) (q (q (q (w 0x34619b83391ae2 0x13c4289865d05d9 0x14e206805281d3 0x26e2081c1551249) (w 0xc4c49c408f811e 0x105c2a2413d811e 0x1c940eb890482a3 0x24e417e891f0c76)) (q (w 0x4f44dd89b7011e 0x23e4dc80170042 0x12f209ec5a3061d 0xb7c0e4415785ca) (w 0x5be15289a282c3 0x24fa0b8c2631215 0x9144e64087810e 0x22220ccc16102e7))) (q (q (w 0x21c0e4c00f0042 0x7a62dc888a83af 0x40c32981930219 0x1f20c9c137011e) (w 0x95400b808f04e6 0x80639289cc80fb 0x64e0ce82450326 0x16a41c883df1c39)) (q (w 0x202c3e083c88423 0x842110c4b701be 0x6c25b82118852 0x2bc40b24227811e) (w 0x9e40e386471216 0x1c840b08221138e 0x268c25b801b00d2 0x5840478273044e))))))) (q (q (q (q (q (q (w 0x59602a80870326 0xe442148da70425 0x1ce4364824b02de 0x71c1e487c70f8a) (w 0x9e403289c70b3e 0x21c0c9801b139a 0x5940b0808f00aa 0x7a411081d682cb)) (q (w 0x23c0c98255001e 0x21c02a800f02ca 0x26217800882cb 0x71c0ebcb590219) (w 0x98c485801b0b52 0x23c0b0801b04f2 0x101468c4213810e 0x84c2078161139a))) (q (q (w 0x336c086416582ca 0xa1c57c8925060a 0x1c940b842138b36 0x16042f642138426) (w 0x8843c5810c8443 0xbac14f84010fc6 0x9d4142874f0e76 0x2cf472587430e8e)) (q (w 0x194c19282a31346 0x841828925054a 0x64c10982550512 0x8860438165011e) (w 0x71c13c85a903ad 0x75e043808f0442 0x5c2110c3190d25 0xa3c4e342278042)))) (q (q (q (w 0x92c03e82268497 0x23c0b2821303ae 0xc6c4e6407d810e 0x27ec0fe41d78042) (w 0x242c18489251c96 0x1c9413c817f139a 0x64c03e81e903ae 0x674131808702ca)) (q (w 0x6c0e4805480fb 0x64e00d888882cb 0x21a0e4c1a50a01 0x72c1c2416582ca) (w 0xd1c61781bb0136 0x24941518653064a 0x6cc64b84b302aa 0x16a405383910422))) (q (q (w 0x58442e85ff011e 0x12dc0cb409b8852 0x5844d1890b0136 0x43204dc087011e) (w 0x65e08880cf068a 0x16ea0a3c1470c45 0x194c0a3852f0752 0x8540aa89250546)) (q (w 0x51e26d8329090a 0x6ce10885670219 0x12f420580dd0219 0x65c0a381b30932) (w 0x23c2d48059018e 0x268a02cc9a30852 0xb6c02c84b70366 0x3e403f82211216))))) (q (q (q (q (w 0x16603e808f0136 0x16602c81611399 0x7c402c81610121 0x1540b282a500fa) (w 0x16400785a480b3 0xc6c02cc08700aa 0x36c05d83848137 0x2c540d08c230a7e)) (q (w 0x27dc4f58a850576 0xe4421487570eb2 0x344c09d8b4e8177 0x43206dc3910852) (w 0x23c2cf80db0a5e 0x26c4d1865f0332 0x16e401980a701f2 0x1f40438055001e))) (q (q (w 0xd8a06dc05900ca 0x167c05380db0176 0x66442e8281011e 0x249419282a30cbe) (w 0x3e404d89a30612 0x7c4048890b00ca 0x15400785b90066 0xa9403e8059010e)) (q (w 0xcc552807c8067 0x16628385528067 0x7c439282351111 0xce019808700fa) (w 0xca03ec0210325 0xe442a3409b820a 0x199c05dc80b0f82 0x9cc17e89250ca6)))) (q (q (q (w 0x23c03e81c70b52 0xca06dc4b70066 0x16a407b40dd861e 0x36c05b80dd038e) (w 0x233c4e68995096e 0x36e04d808f0e4a 0x3de06c83bf16e1 0x33c06c80751345)) (q (w 0x151c1c581b880eb 0x16a40e38a85067e 0x3bc0b181c88277 0xdf44e3830d060e) (w 0x69c18e826f04fa 0x8140ec810c81df 0xc409d872101de 0x32c05f8273022e))) (q (q (w 0x71c15882d709f6 0xcc0d3808f119e 0x242a018c889081e 0xcc444803101ca) (w 0x37439289cd01b6 0x1a458480f68063 0x1a602087210e4e 0xc8c18181231679)) (q (w 0xaf43158cc6817f 0x7642b487bd13ee 0x1d4086852f1d1e 0xc40b8808f119e) (w 0x36c39289cd01ba 0x36e111810e8063 0x5ac1be82e11111 0xb8405240e580d6)))))) (q (q (q (q (q (w 0xe440b6861e814b 0x100c4ca89a30852 0x23c2d480a5081e 0x194c03e85a50352) (w 0x98c1838303124a 0x296019803102c6 0x29407281a70b49 0xca40188033063a)) (q (w 0x58c39289a2814b 0x41425c810e81df 0x281c17586670446 0x2fc15187430e9e) (w 0x1c944ad885d0a7a 0x29401881f101de 0x194c18380770646 0x249406e808f0b52))) (q (q (w 0x192a077c0330606 0xc74171816b0916 0x42467c410f8652 0x159c6c981cf041e) (w 0xb541be848b021a 0x26540f8853d063a 0x194c4d1809b0a56 0xca403580dd0812)) (q (w 0x294077810f02c6 0x26e04780330062 0xc3403580450309 0x22240198031060e) (w 0x12e406d40458e4a 0x1d143a7802905d6 0x83a014c6530e86 0x2cf2050c0a1011a)))) (q (q (q (w 0x268c082830f0052 0x1dc1518045054a 0xc8c1818307124a 0x1c9429e885d12b6) (w 0x11601881f10066 0x2ba4236851507d9 0xb840d3837d0536 0x12dc1c8861e814b)) (q (w 0xc0206dc6530852 0x32c16684bb0272 0x249406d8995081e 0x2944d1810505fa) (w 0xdf4072827f0b52 0xc7444482e1034e 0x23c019809b0e4a 0xc2052c0450062))) (q (q (w 0x329206dc03305aa 0x37605b84b70722 0x199c4028df50219 0x176421384bd0932) (w 0x79c06140e58662 0xf441f5810c81df 0xa6c14c80f901ca 0xbf4492865306fa)) (q (w 0x375a072c31d0662 0x3940cd8503005a 0x14f44d180d90662 0xc7418785a903e2) (w 0x36c152808f0066 0x26c3928045014a 0xca016c2010062 0x3ea016c02d0626))))) (q (q (q (q (w 0x5c0ce80211512 0x3914081403180aa 0x1f413c85a915f2 0x23c01689cd1216) (w 0x23c0168031119e 0x2422018c263010e 0x552019c90b002e 0x11613c85a91c8a)) (q (w 0x35400b82531211 0x16a4022892515f2 0x23c03e8279038e 0xc2022c087005a) (w 0x94a022c0451406 0x11403e8255038e 0x116043802d011e 0x272405881ff1699))) (q (q (w 0x55204dc9cd002e 0x5c4e4809b0256 0x23c03e89f5139a 0xc404380cb005a) (w 0xc60ce80451116 0x189c3ac8a850411 0x23c09b839918ea 0x1160188087005a)) (q (w 0x1ee010830500f5 0x97c35785951875 0x2c3c0fd8ce3015e 0xff425885750492) (w 0x31cc6338175064e 0x1d8436687c10f6a 0x2d84408880b101e 0x1ec1588305124a)))) (q (q (q (w 0x23c0408289036e 0x1ee01684b1031a 0x1ec13c85a91c89 0xb40478087008a) (w 0x9e40a840458062 0x71c4e485730b3e 0x23c09b89cd002e 0x1140188941005a)) (q (w 0x11401089cc8063 0x15e02b89c880f7 0x2504018807b0256 0x674016808f008a) (w 0xc2022c31b0063 0x4ac047407b848a 0x21c022807b005a 0x242c401810c8103))) (q (q (w 0x197c1188263002e 0x11403d802d030e 0x6740188081010e 0xc40f882348063) (w 0x339a022c08700fa 0x1b44021407b88fe 0xda463f84eb031e 0x1f9c3b08a8502ba)) (q (w 0x1b6c20b8bc30fe2 0xc4af85710722 0xa042cf8ac70396 0xc940f8800f011e) (w 0xb40188155124a 0x3e02a8087008a 0x29bc021c0cd055d 0x3e007803103e2))))))))) (q (q (q (q (q (q (q (q (w 0x5544928afd00f1 0x2be408140798c72 0xb40078079139a 0x114140808f0b3e) (w 0x60c486400f810e 0x31c02180550006 0x14f416e802d011e 0x1e601881f1001e)) (q (w 0x10c02a80030329 0x3c29e82dd00f2 0xc40f8802d011e 0x3e6fb810c8007) (w 0x12b4206838f0dc5 0x8dc3598121099a 0x5ec1e2800f0396 0xd1c4078369031e))) (q (q (w 0x202c3e088110ec2 0xbac10f8223043a 0x16a44ef88050e9a 0x249419282a30ca6) (w 0x10e0f8853d02aa 0x1f040218233001d 0x20143a682eb1016 0xa8c32985a913be)) (q (w 0xa240aa8925064a 0x14f4047802d036e 0x21c01881f100fe 0xc03f89cd008a) (w 0x142001c2450062 0x27b40298a7b0b2e 0x6b43c9878f0e1a 0x12ac0568e710292)))) (q (q (q (w 0x1140c3808f055e 0xa240db82db0006 0x1fc184810d124a 0x152007c02d0062) (w 0xc416d800f1402 0x17fc05387ee801f 0x167c001802d0e4a 0x1140078281011e)) (q (w 0x249419283808087 0x1542c183090a7a 0x23c00782810086 0xb40c3803103e2) (w 0x952007c003008a 0x1fba021c1f1046a 0x78444440518ae2 0x23c00780430e4a))) (q (q (w 0x3e022802d0062 0x202c3e08a7b0219 0x15203cc5a90a4e 0x273403c8081954a) (w 0xcd4080407980fe 0x14fc00e81c3076e 0x43429785671bee 0x9545238de902d2)) (q (w 0x1b343e087b500f2 0x2044405880f0ec2 0x27342d485270962 0x7c403f81b70a7a) (w 0x167c0284079830e 0x1b6a028c0810502 0x3914140888b0756 0x1e42cf828100a2))))) (q (q (q (q (w 0xb4018808f001e 0xe0438003008a 0x14f2007c4b109f1 0xc4c0014031833e) (w 0x154065817c808b 0x199c40587c114f6 0x12c449285a90ca6 0x41417e8217139a)) (q (w 0x2732028c5ff002e 0x21741784079833e 0x176c1c1874d00a6 0x1c940e181cb0466) (w 0x33045138805101a 0xc2c2588d59167e 0xa8c08280790ca6 0x167c29782fd124a))) (q (q (w 0x6bc01884170aca 0xb4001804500a2 0x4140014031811e 0xbf4007892480a3) (w 0x1c944e6800f820a 0xc01680450062 0x194c06e4031811e 0x47c21940798b52)) (q (w 0x11fc0568453027e 0x40203fc449089e 0x156407483b3056e 0xa8c29781150ab6) (w 0x2062b387c90e9a 0x124c21980bf0661 0x17645c989590906 0xe2c35a807f0102)))) (q (q (q (w 0x37dc029853f0386 0x20341448567003a 0x13d440587c10d9a 0x26540c088110e1a) (w 0x20140a989f700f2 0x12c42d486530cce 0x67414d81050a5e 0x273429e800305a2)) (q (w 0x6dc0188255008a 0x5c047802d0bfe 0xcf4152807a80ff 0x265403f83d107b2) (w 0x2734001810500f2 0x17fc0188255008a 0x102400b808f005a 0x5c4e6800f0006))) (q (q (w 0x114001802d011e 0xd1c08d83fc801f 0x13d42a480d10d5e 0x1dc40e181cb0bc6) (w 0x20346ac87c90e1a 0x194c15188051022 0x273429e830b0962 0x167c297895b10ba)) (q (w 0x169439281810aca 0x1e60d78409020a 0x14410082b30615 0x114007807904c2) (w 0x23c01680030062 0xc4c02b400f821a 0xb0c16789cc805b 0x3c18780028063)))))) (q (q (q (q (q (w 0x3e16a819c8007 0xcaa022c2a508fd 0x1460018019020a 0xc00c83130655) (w 0x5346ab808e80f3 0x23c2d4801705ae 0x18c4092840880f7 0xe4430f80b30396)) (q (w 0x16a414481b70216 0x201403d880b0f1a 0x23c258864d0cca 0xcac03c805700a2) (w 0x249203fc0030032 0xbf404281911b5a 0x39c403f899519f2 0xcac10b807b0346))) (q (q (w 0x201451c80170032 0xc258864d0cca 0x1ee028807900ae 0x1024001806d011d) (w 0x2ebc2a38b51025e 0x6dc03d81c704e6 0x16a400c832b0512 0x204439c88050e9a)) (q (w 0x1934332880b0f82 0x15c001808f0962 0x23a036c05100f2 0x2e3203dc0030592) (w 0x2654065804909c2 0x331c2a3862d00f6 0xcc0f881c704e6 0x1f043da806d0a7a)))) (q (q (q (w 0x2014405880f0f2a 0x16a432684b10cca 0x5c028807900ae 0x6419582d7011e) (w 0x67c4e340498006 0xb419540498092 0x492036c0030032 0xa240db89250546)) (q (w 0x19342d480dc80f3 0x1b4028804904aa 0x54a03dc003011e 0x1e435a852f013a) (w 0x1340418143016a 0x249419d84f50cae 0xcac29e807b05fa 0x5c14481b70032))) (q (q (w 0x95414584b10302 0x201451c874d0092 0x14455188110e1a 0x136047800300da) (w 0x1f043c685a91969 0x23c0018aa31016 0x2643f540798962 0x14c1ca81011492)) (q (w 0x4bc2a380411622 0x16a4144827316a2 0x1b3440688050302 0x2a8c40587c11022) (w 0x23c001864d038e 0x14402680790962 0x136024825500da 0x2d4357822907f9))))) (q (q (q (q (w 0x38c03184f50472 0x28e43a684b10302 0x202c3e0870d100a 0x1ce42d481c7175e) (w 0x23c0018aa31022 0x6bc028806d0812 0xa240248255009a 0xc00c832b036e)) (q (w 0x6401681c08093 0x187a026c0490006 0x8ec00140518852 0x39c3db4053802e) (w 0x1b6738846d0222 0x68c03680511345 0x7dc40587c114f6 0x23c2d48391096e))) (q (q (w 0xb5c0d380030c9a 0x1240828017009a 0x14616b8017029a 0x16a425b80bb03ed) (w 0x9cc04781c70006 0x144082804d033a 0x5c44482d7029a 0x414029405180a6)) (q (w 0x23c2d480dd00db 0x144001804d0c9a 0x81c402820c80f3 0xa7421589a30e9a) (w 0x14fc0e1838b071e 0x7943e086e91bee 0x2494151833b01fe 0x1240f8853d05fa)))) (q (q (q (w 0x6dc029864d0b52 0x5c03c89950512 0x1442b3801d0006 0x1b4047804d0a5e) (w 0x28c2f384ec803b 0x268c1d48ab50642 0x1dcc49280ed0c8e 0x1f1425282fd0f92)) (q (w 0x3a3c17780330f7a 0x740ce85190082 0x1934047852f0ace 0xa2402980510006) (w 0x76026806d002e 0x5c16a81a30a51 0x1fe00e83b880f7 0x1e5c36680f70665))) (q (q (w 0x1b3407b40818f3e 0x10410482f30f8e 0xe3c72f8666810b 0x9c422b409b8972) (w 0xec040862d0a62 0x1a406c80850ff6 0x19340e3809b0082 0xee04785a90006)) (q (w 0x268c01d8c990065 0x6dc144806d00fe 0x674026827300a2 0x1e44ca801d00f6) (w 0x2d1200bc053002e 0x21c4e383ef07ae 0x12402e80030032 0x2b5a00bc017009a))))))) (q (q (q (q (q (q (w 0x5c001859f100a 0x164c001401d811e 0x35241198e2a8077 0x47408f81b109da) (w 0x20c2e082650486 0x28e43e0834705d6 0x202c19d82a30e9a 0xbf456b8925100a)) (q (w 0x21c2cf853d020a 0x29c42e895b0032 0xec326808f0bfe 0x1022024c0170006) (w 0x217401d8049002a 0x21c00b808f12b6 0x32200ac0030032 0x5400b86390626))) (q (q (w 0xbc0018019010e 0xc4c4d2403b802a 0x7a431c805501ea 0x21c01d802f02c2) (w 0x5c00a80030032 0x3aa41cf4049811e 0x1f4c6c78753039e 0xea406c82a30676)) (q (w 0x24343e789251666 0x36ec20382fd134a 0x159402483d70c76 0x58401781e90a5e) (w 0x23c01d83ef0c72 0x21c00a82d9002e 0x102201dc0030032 0xa0c0ef404984ee)))) (q (q (q (w 0x356451982770386 0x9640af82fd124a 0x9c5d08bc51822 0x159400e87c91472) (w 0xec326802f0a5e 0x640438017011e 0xba00ec0150006 0xc00a801d0fea)) (q (w 0x56187808f002e 0xa4200bc019010d 0x6615e82bf054e 0x40200ec3ef020d) (w 0x1d3c58482ed026a 0x93459e87430e92 0xcec151804101b2 0xe601c83bc804f))) (q (q (w 0xe0018015002d 0x3bc04540158a76 0x3c446782d5055e 0x1362a580028077) (w 0x1114049861902cd 0x13dc2a5854f0936 0x7600189c7003a 0x242c42e80350b21)) (q (w 0xc27b89c6806b 0x37c000880480a3 0x121c09c849900a2 0x12fa000c4651216) (w 0x126426d84b506f6 0x74406f80890816 0x8943f88811103e 0x119400080c3003a))))) (q (q (q (q (w 0x249401a80271346 0x7c4326830f05fa 0x434082890b004a 0x5c08640018076) (w 0x31f400140018002 0x600089cc803b 0x5c00084cb1111 0x15340014001821a)) (q (w 0xd61d08002804f 0xa01dc5c90005 0x202400140518a9e 0x1761fc800280a7) (w 0xa034ca810005 0x5412e406d902a 0x1e61548002802b 0xa03dc2a10005))) (q (q (w 0x19c001407f81fa 0xe0ea800280cf 0x60178c990001 0x43400083130475) (w 0x12ea000c02f12b6 0xbe03382670936 0xe2000c00100d9 0xec11f40398726)) (q (w 0x1461c580508077 0x27dc366818b0031 0x40ec88051022 0x2066b380008033) (w 0xffc0da81c5175d 0x1bb437886f30d5e 0xbb4121811d01c2 0x30ac39c8c7100c6)))) (q (q (q (w 0x27dc3a68a3901da 0x2e1c19d88051022 0xa8c0ec86530962 0x9ac08940638002) (w 0x2b3c024853c8107 0x1a401340498002 0x2c0ab406980f2 0xc1c2118b0d0c46)) (q (w 0xba005c29b063a 0x25c455e402f881e 0x1f2451c817908be 0x41d484e10f2a) (w 0x40648056810b 0x90c59084dc80af 0x1d3c3da8819073e 0xa8c3a187490e8a))) (q (q (w 0x1934258833b14ce 0x1ec24040898302 0x22463880cf08c6 0x3ac19d8a6709b6) (w 0xbf416981cf124a 0x604258864d00e6 0x954000895b10ba 0x6bc187819d0066)) (q (w 0x1ce007810503f2 0xc3c06f85a30151 0x408284b100e6 0xb5c500806c80e7) (w 0x3ca039c0730113 0x1d3c363839f0466 0xcec3a187470572 0x40ec89250ed2)))))) (q (q (q (q (q (w 0x23e5dc87208117 0x71411e80190cd1 0x23c1da80f301a6 0xa24019825503b2) (w 0x12c4039830f036e 0x242a00cc001020a 0x640398021052e 0x6420b84f30002)) (q (w 0x1cc2b781050962 0x33d46d640198002 0x23e00081d909c2 0x23c26580631329) (w 0xc3c07882fd124a 0x6dc1448033033e 0x52c03981050032 0x15bc08284b1061e))) (q (q (w 0x200cc00100e6 0xb4c14d80470106 0x104c0ce82d5003a 0xaa023c019035e) (w 0xc3c2d182230836 0x281c3b8839f1cb2 0x207c40b881b0ea6 0x256c15180810ad6)) (q (w 0x1fc492890b10ba 0x1934023819d05fa 0x22400081050032 0xc3c17e808a8033) (w 0x22400c803304aa 0x64567830e8057 0xb400cc0010056 0xb651c80808057)))) (q (q (q (w 0xc4c00c80c11399 0xcc03f892c8067 0x13a019c019033a 0x11e00089cd0c72) (w 0x1c7c4fb87690811 0x7a4187827d01e6 0xac00c803303b2 0xce00c805f0002)) (q (w 0x58431c869d00ad 0x13e0ce892d00a6 0x346c492802d0fc9 0x17844e6816105fa) (w 0x400d804f04fa 0xac0198313121a 0xdc400540198032 0x2c6d085428017))) (q (q (w 0x2e16a829b0432 0x402015c0511569 0x1d243638b0901a6 0xb600080410e8e) (w 0x22244e3813d1b79 0xce00c82c305a2 0xdf2027c0190549 0x864157810905ce)) (q (w 0x6bc00c829b0aae 0x14c18788891c0a 0x67400781050066 0x37fc02789a2801f) (w 0x338c06840338002 0x3b43848b09007e 0x139438f87210e4e 0x249415187f915fe))))) (q (q (q (q (w 0x12c4187802d05fa 0x6040078289036e 0xb6000810504aa 0x3c010803300f9) (w 0xb42b6841709e6 0x400781050962 0xc4029892c801f 0x1c94496402d8032)) (q (w 0x5ba007c019001e 0x2c10b80319bfe 0x222400c800f0bfe 0xf9c026400b8002) (w 0x40ad871503c6 0x8ac00182468067 0xdf428184710916 0xcc4133832900d6))) (q (q (w 0x31400c831d0066 0xce16a82af0186 0xb02028c49b092d 0x12f2014c2a30052) (w 0x2841078443011a 0xbfc03b8029039e 0xc8c183836f06e2 0x371c4ca82af0066)) (q (w 0x194c02789a301b2 0xb5418789250b46 0x64007831d05fa 0x256c42e8889020a) (w 0x672005c00b138e 0x64444800b0062 0x2e00c87250002 0x2c0168313008d)))) (q (q (q (w 0x2c392890a8017 0x16a005c0890032 0x191c005400f80ba 0x28d404287ac8033) (w 0x193425880191346 0x604158853d058e 0x24b400581051112 0x152014c00b0c76)) (q (w 0x191c4d185d71406 0xa40cf800b0052 0x98c005863b125a 0x1244e340298016) (w 0xb6014830f0826 0x1bc1b7837106e5 0x12ea018c0290016 0xa400582c700f6))) (q (q (w 0x1422380268067 0x7b41ad85030066 0x86c05587150f6e 0x19c41bc8ad30232) (w 0x18bc316845909b6 0x74c2ae855f019e 0x15bc3a687950f92 0xbf449282b10a7a)) (q (w 0x41d480290016 0x9e1ad800a800b 0x14014c76b0055 0x268c44480410ade) (w 0x400582b10a7a 0x3e007830e800b 0x1174338863115a5 0xb140678d2108be)))))))) (q (q (q (q (q (w 0x6f410d800f0062 0x1d343ca80270186 0x2c16382fd124a 0x140e780290002) (w 0x1042b781f10096 0x2c158853d1112 0x1600089a30752 0x3b438980390d65)) (q (w 0x1e243c784e7078e 0x62452885ad0b32 0x265413d80b7096e 0x268c1d480a3000a) (w 0x17fc17e89250032 0xc3c082802d0cbe 0x15bc4ad885d1112 0x400582b10a7a))) (q (q (w 0xc3c2bd89c6800b 0x2c158853d0ade 0x2c31d80050002 0x14131800a800b) (w 0x305400540058112 0x5c002c313000a 0x3e00280868017 0x740068045029d)) (q (w 0x140058035019a 0xa9402c89a2801b 0x4dc0bf853d0016 0x1f401081f1001e) (w 0x9e6ff81708033 0x640ce82a51346 0x4005802100fa 0x1a412b844e8033)))) (q (q (q (w 0x36066801d001a 0x271c2d1856b013d 0x64122800d139a 0x5ba006c001001e) (w 0x24c42b5875f03ba 0x2c0f8853d0086 0x3c00c895b10ba 0x26400f40218002)) (q (w 0x2c440698c8d01ae 0x1be439187b5007e 0x1d6c3af81bf038a 0x12c463a8b5b1656) (w 0x3c00c8279031a 0x5c200fc0010082 0x2c184892513f6 0x4007818d0032))) (q (q (w 0x6745fb801f139a 0x44ad800d0042 0x52006c00b0e4a 0x350c46080bd0026) (w 0x12741a0887f0752 0x1dbc0bb86690932 0x1fa406687c9140e 0x136452387e50fce)) (q (w 0x6414084350b46 0x22242b58417001e 0x222c000800d04aa 0x1692006c00d0b72) (w 0x3401180138016 0x184c198400d801e 0x1edc25e804d051a 0x5540948127028a))))) (q (q (q (w 0x99c02880910442 0x1a4006849b0016 0x5600289c7003a 0xcc438a85d90355) (w 0x4cc17b812d05f2 0x14f41108019002a 0x34005826700a2 0x44e3801d00d2)) (q (w 0x2c29e8075000a 0xea432f8027001a 0x400582a51346 0x7d43ab8364802b) (w 0x184357401d801e 0xdc3ad83fd0df2 0x5fc5ad836d007a 0xcbc192892502aa))) (q (w 0x364c19681db003a 0x256c42e853d00ea 0x3415289a30752 0x3c00c82810016) (w 0x9c00080150ad6 0x400582a51346 0x2b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,102),(1,118761551667296),(2,193),(4,1053963823135006816),(5,127),(6,1245281),(7,64),(8,27038940019217373397434599910185845447625615228934),(9,1245208),(10,1117009815777812505),(11,1572991),(12,44),(13,1253420),(17,14227611673),(18,860201),(23,77380587467192256043139168),(29,140754468577376),(50,16980516960),(51,9445872496306078031968),(54,212),(60,16175177946),(74,141304223744096),(85,117108324352147),(92,1085497268340342910),(129,475164),(152,981871590588432413),(153,1135012671696248861),(160,136349710712872),(172,117108256800796),(183,16644030550),(185,16644014108),(210,88520954880096),(230,986405426651365472),(244,10201563160),(245,3800322045599231090729),(247,819750800968704103),(249,614082939415240471210860191769),(261,136353737285672),(272,141295700803680),(278,71335294169250961948958823),(279,105014837395501),(290,2072604),(296,1441205211434975261),(301,1396146123604926483),(305,1499262),(307,122610244370528),(338,1761406),(341,9298240007368015970349),(372,132507192090750),(394,2150158270166174178968100162125830),(397,2072620),(406,4169432591648816554031),(408,1153052361390276734),(514,139103053717600),(519,119311307055200),(647,4169428067158065602601),(657,5192891136857185126445680392536160),(659,1711436585126076445),(722,10201579544),(900,3416349),(913,3449129),(914,2039934),(916,3547433),(944,3547457),(986,3514721),(987,16644325522),(1025,76468358412668694836879392),(1170,1523770),(1196,136355147104460),(1257,12986944727088997072925),(1274,12282175636),(1275,3383607),(1283,3416445),(1293,208922041360492),(1297,990910679572750483),(1362,14295572633),(1574,89464347821974261319671843),(1646,129205166981283),(1734,103669226418631031535222806),(1736,31435871713096798380015638),(1774,1067482317055287450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x5400ec00b0e49 0x7cc48540138026 0x24941408263054a 0x1941848245138e) (w 0x64007800b139a 0x1c94006801303d2 0x8c2d2400d8016 0x2e005800f001a)) (q (w 0x36002801702dd 0x40a007c20b0015 0x6c49f800f03d6 0x4e002800b0002) (w 0xc5200ac9f50015 0x50c12d800d13a6 0x80c2cc85ad0482 0x281c39187b50a4e))) (q (q (w 0x1d6c3af89f70e12 0x12c40c387570eb2 0x242c0ec801304a2 0x3c0128279002a) (w 0x24fc00d885d12b6 0x1400580010196 0x6600e8173001b 0x3600e800d1399)) (q (w 0x2c065801d0281 0x54401890a803f 0xc6c49f8187003e 0x740658019001a) (w 0x3600580050002 0xbc13381a50a45 0x1014032809500ce 0x25401d800b001a)))) (q (q (q (w 0x7e11681328033 0x3772010caa50015 0x7bc13480710262 0x3400c402399ba) (w 0x1eda00cc005002e 0x5640018959003e 0x340e6801b081e 0x640658021002a)) (q (w 0x2c0008005003a 0x744e38079003f 0x2c00680cb039a 0x36346c88460804f) (w 0xcc405584db019e 0x6c099822f05f2 0x5448581d9004a 0x268c1d48221001e))) (q (q (w 0xba40ac8007054a 0x9c51180090172 0x32c0e68079081e 0x744e3800d0032) (w 0x2c0028001002e 0xaac01187b6800f 0x6c2078003003e 0x4c2ff800d039a)) (q (w 0x3c003850f124a 0x8400a890b127e 0x400e80190196 0x42001c0050016) (w 0x1d84394836d189a 0x25c5118a1b1022 0x168c19680130006 0x9e448581d9000e))))) (q (w 0x6c0078015004a 0x256c00c89cd0196 0x34207893f10ba 0x14000800b003a) (w 0xda 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h28 h36 h44 h58 h59 h60 h64 h66 h82 h90 h94 h100 h113 h116 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z991 u28 28),(R u37 (R u7 Z1974 7) 37),Z2862⟩,⟨⟨(R u7 Z342 7),Z3953,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1197,(R Z2275 u100 100),Z3257⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4042,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u94 Z1529 94),Z2434,Z3443⟩,⟨⟨Z771,(R Z4127 u60 60),Z771,Z771⟩,(R u37 (R u1 Z1672 1) 37),(R u37 Z2716 37),Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3895,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1030,Z2051,Z2909⟩,⟨⟨(R u1 Z405 1),Z3971,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1229,Z2335,Z3305⟩,⟨⟨Z618,Z4060,Z618,Z618⟩,(R u94 Z1550 94),Z2479,Z3509⟩,⟨⟨Z799,Z4143,Z799,Z799⟩,Z1755,Z2767,Z3733⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3919,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1095,(R (R Z2143 u44 44) u58 58),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z470,Z3989,Z470,Z470⟩,(R Z1367 u59 59),Z2359,Z3331⟩,⟨⟨(R Z677 u30 30),Z4077,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1571,(R Z2563 u58 58),Z3572⟩,⟨⟨Z868,(R Z4159 u60 60),Z868,Z868⟩,(R (R u36 Z1844 36) u44 44),Z2792,Z3778⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3935,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1163 71),(R Z2196 u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z515,Z4007,Z515,Z515⟩,Z1437,Z2388,Z3390⟩,⟨⟨(R u71 Z733 71),Z4100,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1614,(R Z2620 u59 59),Z3619⟩,⟨Z940,(R u37 Z1910 37),Z2811,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z995 u28 28),(R u101 (R u71 Z2000 71) 101),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z365 71),(R Z3957 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1202,(R u37 Z2285 37),Z3293⟩,⟨⟨Z583,Z4046,Z583,Z583⟩,(R u94 (R u90 Z1533 90) 94),(R (R Z2456 u44 44) u64 64),Z3452⟩,⟨⟨Z775,Z4131,Z775,Z775⟩,(R u101 (R u65 Z1698 65) 101),(R u101 Z2736 101),Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3899,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1050,(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z424 65),Z3975,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1253 57),Z2341,Z3310⟩,⟨⟨Z632,Z4064,Z632,Z632⟩,Z1556,Z2485,Z3515⟩,⟨⟨Z804,Z4147,Z804,Z804⟩,(R u36 Z1773 36),Z2771,Z3756⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3923,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R Z1101 u30 30),(R (R Z2164 u105 105) u122 122),(R u123 Z3084 123)⟩,⟨⟨Z479,Z3993,Z479,Z479⟩,(R u90 Z1422 90),Z2367,Z3337⟩,⟨⟨Z700,Z4087,Z700,Z700⟩,Z1583,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3578⟩,⟨⟨Z880,Z4163,Z880,Z880⟩,(R u37 Z1885 37),Z2796,Z3784⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3939,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),Z2253,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z525,Z4011,Z525,Z525⟩,Z1447,Z2395,Z3410⟩,⟨⟨(R u71 Z742 71),Z4115,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1630 u30 30) u64 64),Z2651,Z3651⟩,⟨Z948,Z1931,Z2824,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1018 u82 82) u116 116),(R u36 Z2024 36),Z2887⟩,⟨⟨(R u71 Z369 71),Z3961,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1217,Z2299,Z3297⟩,⟨⟨Z595,Z4050,Z595,Z595⟩,(R u94 (R u90 Z1538 90) 94),(R (R Z2461 u44 44) u64 64),Z3477⟩,⟨⟨Z779,Z4135,Z779,Z779⟩,(R u36 Z1726 36),Z2754,Z3713⟩⟩,⟨⟨⟨Z141,Z3905,Z141,Z141⟩,Z1076,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨Z444,Z3979,Z444,Z444⟩,Z1341,Z2345,Z3321⟩,⟨⟨(R Z647 u69 69),Z4069,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1560,(R u57 Z2493 57),Z3525⟩,⟨⟨(R u1 Z817 1),Z4151,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u36 Z1819 36),Z2780,Z3760⟩⟩,⟨⟨⟨Z264,Z3927,Z264,Z264⟩,(R u7 Z1135 7),(R Z2169 u122 122),(R u57 Z3111 57)⟩,⟨⟨Z496,Z3997,Z496,Z496⟩,Z1428,Z2374,Z3359⟩,⟨⟨(R u7 Z713 7),Z4091,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1588,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3593⟩,⟨⟨Z919,Z4167,Z919,Z919⟩,(R u101 Z1892 101),Z2801,Z3791⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3944,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1183,Z2261,Z3231⟩,⟨⟨Z546,Z4015,Z546,Z546⟩,(R Z1472 u30 30),Z2408,Z3427⟩,⟨⟨Z758,Z4119,Z758,Z758⟩,(R u94 Z1635 94),(R u36 Z2659 36),Z3656⟩,⟨Z970,(R u101 Z1936 101),Z2834,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1022 u82 82) u116 116),(R u36 Z2029 36),Z2901⟩,⟨⟨(R u1 Z389 1),Z3966,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1225,Z2329,Z3301⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,(R u94 (R u90 Z1543 90) 94),Z2466,Z3501⟩,⟨⟨Z791,Z4139,Z791,Z791⟩,Z1730,Z2762,Z3719⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3909,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1083,(R (R Z2138 u44 44) u58 58),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z455,Z3984,Z455,Z455⟩,(R (R Z1363 u28 28) u59 59),Z2349,Z3325⟩,⟨⟨Z663,Z4073,Z663,Z663⟩,Z1565,Z2511,Z3534⟩,⟨⟨(R u1 Z828 1),(R Z4155 u60 60),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u36 Z1837 36),Z2786,Z3764⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3931,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u7 Z1146 7),(R (R Z2191 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨Z503,Z4002,Z503,Z503⟩,(R u90 Z1433 90),Z2381,Z3384⟩,⟨⟨(R u7 Z720 7),Z4096,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1600,(R Z2615 u59 59),Z3615⟩,⟨Z926,(R u101 Z1901 101),Z2806,Z3816⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3949,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1193,(R Z2270 u100 100),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z557,Z4036,Z557,Z557⟩,(R u94 Z1481 94),Z2415,Z3434⟩,⟨⟨Z765,Z4123,Z765,Z765⟩,(R u94 Z1646 94),Z2700,Z3665⟩,⟨Z976,(R u101 Z1941 101),Z2855,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z992 u28 28),(R u101 (R u71 Z1988 71) 101),Z2866⟩,⟨⟨(R u7 Z343 7),Z3954,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1198,Z2276,(R Z3261 u125 125)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4043,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u94 Z1530 94),Z2435,Z3445⟩,⟨⟨Z772,Z4128,Z772,Z772⟩,(R u37 (R u1 Z1677 1) 37),(R u37 Z2719 37),Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3896,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,Z2057,(R Z2910 u116 116)⟩,⟨⟨Z410,Z3972,Z410,Z410⟩,(R u57 Z1248 57),Z2336,Z3307⟩,⟨⟨(R Z621 u5 5),Z4061,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1553,Z2482,Z3510⟩,⟨⟨Z801,(R Z4144 u60 60),Z801,Z801⟩,(R (R Z1760 u66 66) u100 100),Z2768,Z3746⟩⟩,⟨⟨⟨Z162,Z3920,Z162,Z162⟩,(R Z1097 u30 30),Z2156,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u90 Z472 90),Z3990,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1384,Z2361,Z3332⟩,⟨⟨(R Z678 u30 30),Z4078,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1572,(R Z2565 u58 58),Z3574⟩,⟨⟨Z871,Z4160,Z871,Z871⟩,(R u37 Z1873 37),Z2793,Z3780⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3936,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1165 71),(R Z2218 u105 105),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z519,Z4008,Z519,Z519⟩,Z1438,Z2389,Z3394⟩,⟨⟨(R u71 Z736 71),Z4101,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1627 u28 28) u30 30),(R (R Z2643 u113 113) u116 116),Z3620⟩,⟨Z944,(R u37 Z1912 37),Z2813,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z996 u28 28),Z2011,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z366 71),Z3958,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1205,(R u37 Z2287 37),Z3294⟩,⟨⟨Z587,(R Z4047 u60 60),Z587,Z587⟩,(R u94 Z1534 94),(R (R Z2458 u44 44) u64 64),Z3454⟩,⟨⟨Z776,Z4132,Z776,Z776⟩,Z1712,(R u101 Z2742 101),Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3900,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1062,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3976,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 Z1254 57),Z2342,Z3312⟩,⟨⟨Z641,Z4065,Z641,Z641⟩,Z1557,Z2486,Z3519⟩,⟨⟨Z805,Z4148,Z805,Z805⟩,Z1791,Z2772,Z3757⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3924,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R Z1102 u30 30),(R (R Z2166 u105 105) u122 122),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u90 Z482 90),Z3994,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u90 Z1423 90),Z2368,Z3338⟩,⟨⟨Z705,Z4088,Z705,Z705⟩,Z1584,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3579⟩,⟨⟨Z883,Z4164,Z883,Z883⟩,(R u37 (R Z1888 u5 5) 37),Z2797,Z3786⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3940,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1174 71),Z2255,(R u94 Z3199 94)⟩,⟨⟨Z529,Z4012,Z529,Z529⟩,(R Z1469 u30 30),Z2401,Z3413⟩,⟨⟨(R u71 Z745 71),Z4116,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1631 u28 28) u64 64),(R u36 Z2653 36),Z3652⟩,⟨Z952,(R u101 Z1932 101),Z2829,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1019 u82 82) u116 116),Z2025,Z2888⟩,⟨⟨(R u71 Z370 71),Z3963,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1219,(R u101 Z2304 101),Z3298⟩,⟨⟨Z596,Z4051,Z596,Z596⟩,(R u94 (R u90 Z1539 90) 94),Z2462,Z3479⟩,⟨⟨Z780,Z4136,Z780,Z780⟩,(R u36 Z1727 36),Z2755,Z3715⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3906,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1077,Z2086,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z447,Z3980,Z447,Z447⟩,Z1352,Z2346,Z3322⟩,⟨⟨Z652,Z4070,Z652,Z652⟩,Z1562,(R u57 Z2497 57),Z3527⟩,⟨⟨(R u1 Z823 1),Z4152,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u36 Z1822 36),Z2781,Z3761⟩⟩,⟨⟨⟨Z267,Z3928,Z267,Z267⟩,(R u7 Z1137 7),Z2170,(R u57 Z3112 57)⟩,⟨⟨Z497,Z3998,Z497,Z497⟩,Z1429,Z2378,Z3372⟩,⟨⟨(R u7 Z714 7),Z4092,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1589,Z2594,Z3596⟩,⟨Z921,(R u101 Z1895 101),Z2803,Z3792⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3945,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1184,Z2262,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z547,Z4016,Z547,Z547⟩,Z1473,Z2411,Z3430⟩,⟨⟨Z759,Z4120,Z759,Z759⟩,Z1641,Z2660,Z3658⟩,⟨Z971,(R u101 Z1937 101),Z2837,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1023,(R u36 Z2030 36),(R Z2906 u116 116)⟩,⟨⟨(R u1 Z392 1),Z3967,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1226,Z2330,Z3302⟩,⟨⟨Z602,Z4057,Z602,Z602⟩,(R u94 (R u90 Z1544 90) 94),Z2468,Z3505⟩,⟨⟨Z794,Z4140,Z794,Z794⟩,Z1731,Z2764,Z3721⟩⟩,⟨⟨⟨Z158,Z3910,Z158,Z158⟩,Z1088,(R (R Z2140 u44 44) u58 58),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z458,Z3985,Z458,Z458⟩,(R (R Z1364 u28 28) u59 59),Z2351,Z3327⟩,⟨⟨Z665,Z4074,Z665,Z665⟩,Z1566,Z2541,Z3536⟩,⟨⟨Z833,Z4156,Z833,Z833⟩,(R (R u36 Z1839 36) u44 44),Z2788,Z3773⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3932,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u7 Z1148 7),(R (R Z2193 u44 44) u59 59),(R u57 Z3123 57)⟩,⟨⟨Z509,Z4003,Z509,Z509⟩,(R u90 Z1434 90),Z2382,Z3385⟩,⟨⟨(R u7 Z722 7),(R Z4097 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1603,(R Z2616 u59 59),Z3616⟩,⟨Z932,(R u101 (R Z1904 u69 69) 101),Z2807,Z3820⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3950,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1194,(R Z2271 u100 100),(R Z3237 u59 59)⟩,⟨⟨(R Z568 u44 44),Z4039,(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R Z1499 u89 89) u125 125),Z2418,Z3436⟩,⟨⟨Z768,Z4124,Z768,Z768⟩,(R u94 Z1648 94),(R u37 Z2703 37),Z3666⟩,⟨Z977,(R u37 (R u7 Z1962 7) 37),Z2856,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,Z993,(R u101 (R u71 Z1997 71) 101),Z2869⟩,⟨⟨(R u7 Z344 7),Z3955,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1199,(R u37 Z2278 37),Z3291⟩,⟨⟨Z577,Z4044,Z577,Z577⟩,(R u94 (R u90 Z1531 90) 94),Z2437,Z3446⟩,⟨⟨Z773,Z4129,Z773,Z773⟩,(R u37 (R u1 Z1678 1) 37),Z2722,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3897,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1046 u5 5),(R Z2059 u100 100),(R Z2911 u116 116)⟩,⟨⟨(R u65 Z415 65),Z3973,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1250 57),Z2339,Z3308⟩,⟨⟨(R Z625 u5 5),(R Z4062 u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1554,Z2483,Z3512⟩,⟨⟨Z802,Z4145,Z802,Z802⟩,(R (R Z1761 u66 66) u100 100),Z2769,Z3752⟩⟩,⟨⟨⟨Z184,Z3921,Z184,Z184⟩,(R Z1098 u30 30),Z2158,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u90 Z476 90),Z3991,(R u90 Z476 90),(R u90 Z476 90)⟩,(R Z1388 u89 89),Z2362,Z3333⟩,⟨⟨(R u94 Z681 94),Z4085,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1581,(R Z2566 u58 58),Z3575⟩,⟨⟨Z876,Z4161,Z876,Z876⟩,(R u37 Z1879 37),Z2794,Z3782⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3937,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1169 71),Z2250,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z522,Z4009,Z522,Z522⟩,Z1439,Z2392,Z3395⟩,⟨⟨(R u71 Z739 71),Z4102,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2648,Z3635⟩,⟨Z945,(R u37 Z1913 37),Z2815,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3877,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1002,(R u36 Z2022 36),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z367 71),Z3959,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1213,(R u37 Z2291 37),Z3295⟩,⟨⟨Z590,Z4048,Z590,Z590⟩,(R u94 Z1535 94),(R Z2459 u64 64),Z3458⟩,⟨⟨Z777,Z4133,Z777,Z777⟩,(R u36 Z1723 36),(R (R Z2748 u113 113) u125 125),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1067,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨Z440,(R Z3977 u60 60),Z440,Z440⟩,(R u94 (R u90 Z1326 90) 94),Z2343,Z3314⟩,⟨⟨Z644,Z4066,Z644,Z644⟩,Z1558,Z2487,Z3521⟩,⟨⟨Z811,Z4149,Z811,Z811⟩,(R Z1813 u100 100),Z2773,Z3758⟩⟩,⟨⟨⟨Z261,Z3925,Z261,Z261⟩,(R u94 Z1117 94),(R (R Z2167 u105 105) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R u90 Z485 90),Z3995,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u90 Z1424 90),Z2369,Z3339⟩,⟨⟨(R u7 Z707 7),Z4089,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1585,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3589⟩,⟨⟨(R Z885 u26 26),(R Z4165 u60 60),(R Z885 u26 26),(R Z885 u26 26)⟩,(R u101 Z1889 101),Z2798,Z3787⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3941,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),Z2256,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z541,Z4013,Z541,Z541⟩,(R Z1470 u30 30),Z2404,Z3424⟩,⟨⟨(R u71 Z749 71),Z4117,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2654,Z3653⟩,⟨Z954,(R u101 Z1933 101),Z2830,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1020 u82 82) u116 116),Z2026,Z2889⟩,⟨⟨Z386,Z3964,Z386,Z386⟩,Z1221,(R u101 Z2311 101),Z3299⟩,⟨⟨Z597,Z4054,Z597,Z597⟩,(R u94 Z1540 94),Z2463,Z3495⟩,⟨⟨Z788,(R Z4137 u60 60),Z788,Z788⟩,(R u36 Z1728 36),Z2758,Z3716⟩⟩,⟨⟨⟨Z155,Z3907,Z155,Z155⟩,Z1080,Z2117,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z451,Z3982,Z451,Z451⟩,Z1355,Z2347,Z3323⟩,⟨⟨Z653,Z4071,Z653,Z653⟩,Z1563,(R u57 Z2499 57),Z3528⟩,⟨⟨(R u1 Z825 1),Z4153,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u36 Z1825 36),Z2783,Z3762⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3929,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1139 7),Z2183,(R u57 Z3116 57)⟩,⟨⟨Z499,Z4000,Z499,Z499⟩,(R u90 Z1431 90),Z2379,Z3373⟩,⟨⟨(R u7 Z716 7),Z4093,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1594,Z2607,Z3613⟩,⟨Z922,(R u101 Z1896 101),Z2804,Z3801⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3946,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1187,Z2265,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z548,Z4034,Z548,Z548⟩,(R u94 Z1475 94),Z2412,Z3432⟩,⟨⟨Z761,Z4121,Z761,Z761⟩,(R u94 Z1643 94),(R u36 Z2663 36),Z3660⟩,⟨Z973,(R u101 Z1938 101),Z2839,Z3835⟩⟩⟩,⟨⟨⟨⟨Z61,Z3885,Z61,Z61⟩,Z1025,Z2031,(R Z2907 u116 116)⟩,⟨⟨(R u1 Z396 1),Z3969,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1227,Z2332,Z3303⟩,⟨⟨Z605,Z4058,Z605,Z605⟩,(R u94 (R u90 Z1545 90) 94),Z2472,Z3506⟩,⟨⟨Z796,Z4141,Z796,Z796⟩,Z1732,Z2765,Z3722⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3913,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1089,(R (R Z2141 u44 44) u58 58),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R Z461 u26 26),Z3986,(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R Z1365 u28 28) u59 59),Z2356,Z3328⟩,⟨⟨Z670,Z4075,Z670,Z670⟩,Z1568,Z2560,Z3545⟩,⟨⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z4157,(R (R (R Z859 u82 82) u89 89) u113 113),(R (R (R Z859 u82 82) u89 89) u113 113)⟩,(R (R u36 Z1842 36) u44 44),Z2790,Z3775⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3933 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1149 7),(R (R Z2194 u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨Z512,Z4004,Z512,Z512⟩,(R u90 Z1435 90),Z2383,Z3386⟩,⟨⟨(R u7 Z723 7),(R Z4098 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1605,(R Z2618 u59 59),Z3617⟩,⟨Z935,(R u37 Z1907 37),Z2808,Z3821⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3951,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1195,(R Z2273 u100 100),(R u123 Z3255 123)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4040,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u94 (R u90 Z1527 90) 94),Z2432,Z3437⟩,⟨⟨Z769,Z4125,Z769,Z769⟩,Z1657,(R u37 Z2710 37),Z3668⟩,⟨Z980,(R u37 (R u7 Z1971 7) 37),Z2858,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z994 u28 28),(R u101 (R u71 Z1999 71) 101),(R Z2880 u64 64)⟩,⟨⟨Z360,Z3956,Z360,Z360⟩,Z1200,(R u37 Z2281 37),Z3292⟩,⟨⟨Z581,Z4045,Z581,Z581⟩,(R u94 (R u90 Z1532 90) 94),Z2450,Z3449⟩,⟨⟨Z774,Z4130,Z774,Z774⟩,(R u101 (R u65 Z1692 65) 101),(R u101 Z2729 101),Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3898,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1049 u5 5),(R Z2060 u100 100),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z418 65),Z3974,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1251 57),Z2340,Z3309⟩,⟨⟨Z629,Z4063,Z629,Z629⟩,Z1555,Z2484,Z3514⟩,⟨⟨Z803,Z4146,Z803,Z803⟩,Z1765,Z2770,Z3754⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3922,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R Z1100 u30 30),Z2161,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u90 Z478 90),Z3992,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u90 Z1421 90),Z2366,Z3335⟩,⟨⟨Z685,Z4086,Z685,Z685⟩,Z1582,(R Z2567 u58 58),Z3577⟩,⟨⟨Z877,(R Z4162 u60 60),Z877,Z877⟩,(R u37 Z1880 37),Z2795,Z3783⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3938,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),Z2252,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z523,Z4010,Z523,Z523⟩,Z1440,Z2394,Z3397⟩,⟨⟨(R u71 Z740 71),Z4114,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u36 Z2650 36),Z3645⟩,⟨Z947,(R u37 Z1915 37),Z2817,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1017 u82 82),(R u36 Z2023 36),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z368 71),Z3960,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1215,(R u37 Z2294 37),Z3296⟩,⟨⟨Z593,Z4049,Z593,Z593⟩,(R u94 (R u90 Z1537 90) 94),(R (R Z2460 u44 44) u64 64),Z3469⟩,⟨⟨Z778,Z4134,Z778,Z778⟩,(R u36 Z1724 36),Z2753,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3902,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1070 u69 69),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨Z441,Z3978,Z441,Z441⟩,(R (R u90 (R (R Z1338 u82 82) u89 89) 90) u122 122),Z2344,Z3319⟩,⟨⟨(R Z646 u69 69),Z4068,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1559,(R u57 Z2490 57),Z3524⟩,⟨⟨(R u1 Z814 1),(R Z4150 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1814 u100 100),Z2776,Z3759⟩⟩,⟨⟨⟨Z262,Z3926,Z262,Z262⟩,Z1129,(R (R Z2168 u105 105) u122 122),(R u57 Z3110 57)⟩,⟨⟨Z493,(R Z3996 u60 60),Z493,Z493⟩,Z1425,Z2371,Z3357⟩,⟨⟨(R u7 Z710 7),Z4090,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1586,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3591⟩,⟨⟨Z917,(R Z4166 u60 60),Z917,Z917⟩,(R u101 Z1891 101),Z2799,Z3789⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3943,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1182,Z2259,Z3211⟩,⟨⟨Z545,(R Z4014 u60 60),Z545,Z545⟩,(R Z1471 u30 30),Z2406,Z3425⟩,⟨⟨Z754,Z4118,Z754,Z754⟩,(R u94 Z1634 94),(R u36 Z2657 36),Z3654⟩,⟨Z968,(R u101 Z1934 101),Z2833,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1021 u116 116),(R u36 Z2028 36),Z2900⟩,⟨⟨Z387,Z3965,Z387,Z387⟩,Z1222,(R (R Z2325 u105 105) u125 125),Z3300⟩,⟨⟨Z598,Z4055,Z598,Z598⟩,(R u94 Z1542 94),Z2465,Z3500⟩,⟨⟨Z790,Z4138,Z790,Z790⟩,Z1729,Z2760,Z3718⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3908,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1082,Z2126,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z453,Z3983,Z453,Z453⟩,Z1358,Z2348,Z3324⟩,⟨⟨Z659,Z4072,Z659,Z659⟩,Z1564,(R u57 Z2503 57),Z3531⟩,⟨⟨(R u1 Z827 1),Z4154,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u36 Z1831 36),Z2784,Z3763⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3930,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1145 7),Z2188,(R u57 Z3117 57)⟩,⟨⟨Z500,Z4001,Z500,Z500⟩,(R u90 Z1432 90),Z2380,Z3382⟩,⟨⟨(R u7 Z719 7),Z4095,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1595,Z2613,Z3614⟩,⟨Z924,(R u101 Z1899 101),Z2805,Z3809⟩⟩,⟨⟨⟨Z334,Z3947,Z334,Z334⟩,Z1191,Z2268,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z551,Z4035,Z551,Z551⟩,(R u94 Z1476 94),Z2414,Z3433⟩,⟨⟨Z764,Z4122,Z764,Z764⟩,(R u94 Z1644 94),(R u36 Z2666 36),Z3663⟩,⟨Z974,(R u101 Z1939 101),Z2841,Z3837⟩⟩⟩,⟨⟨⟨⟨Z88,Z3886,Z88,Z88⟩,Z1028,Z2035,(R Z2908 u116 116)⟩,⟨⟨(R u1 Z398 1),Z3970,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1228,Z2333,Z3304⟩,⟨⟨Z609,Z4059,Z609,Z609⟩,(R u94 Z1546 94),Z2474,Z3508⟩,⟨⟨Z797,Z4142,Z797,Z797⟩,Z1737,Z2766,Z3724⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3914,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1092,(R Z2142 u58 58),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u90 Z469 90),Z3988,(R u90 Z469 90),(R u90 Z469 90)⟩,(R (R Z1366 u28 28) u59 59),Z2358,Z3330⟩,⟨⟨(R Z675 u30 30),(R Z4076 u60 60),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1569,(R Z2562 u58 58),Z3546⟩,⟨⟨Z865,Z4158,Z865,Z865⟩,(R (R u36 Z1843 36) u44 44),Z2791,Z3776⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3934 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1151,(R (R Z2195 u44 44) u59 59),Z3158⟩,⟨⟨Z514,Z4006,Z514,Z514⟩,(R u90 Z1436 90),Z2385,Z3388⟩,⟨⟨(R u7 Z725 7),Z4099,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1606,(R Z2619 u59 59),Z3618⟩,⟨Z938,(R u37 Z1909 37),Z2810,Z3823⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3952,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1196,(R Z2274 u100 100),(R u123 Z3256 123)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4041,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u94 Z1528 94),Z2433,Z3439⟩,⟨⟨Z770,(R Z4126 u60 60),Z770,Z770⟩,(R u37 (R u1 Z1666 1) 37),(R u37 Z2712 37),Z3670⟩,⟨Z982,(R u37 (R u7 Z1973 7) 37),Z2859,Z3861⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
