import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2472020 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10201251864) (lf 286725) (lf 286725)) (lf 55528357437477) (lf 113263121064070) (lf 8523833435)) (node (node (lf 9887797121271134789636) (lf 126455917625396) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 101716168335497) (lf 1810649) (lf 3227925)) (node (node (lf 47832446984211) (lf 15435874383) (lf 47832446984211) (lf 47832446984211)) (lf 11879686289) (lf 12986944728738600517712) (lf 3408193)) (node (lf 778271) (lf 103366643761306) (lf 136904835670185) (lf 3482023))) (node (node (node (lf 4630683653) (lf 13892812828) (lf 4630683653) (lf 4630683653)) (lf 95119098552453) (lf 8560226109437932765320) (lf 17114833145)) (node (node (lf 927837191354318982) (lf 139650191573046) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 48934106505241) (lf 3440925)) (node (node (lf 119307817394327) (lf 16644833376) (lf 119307817394327) (lf 119307817394327)) (lf 1387137825643986964) (lf 13134568226422340206660) (lf 3539273)) (node (lf 53328528777241) (lf 139100905971885) (lf 13429720636300764741676) (lf 3383707))) (node (node (node (lf 1122439) (lf 13892911144) (lf 1122439) (lf 1122439)) (lf 56627600613411) (lf 6241787981) (lf 3162371)) (node (node (lf 1543675923) (lf 13893107776) (lf 1543675923) (lf 1543675923)) (lf 130303739125901) (lf 6376087579) (lf 3195179)) (node (lf 50031738724379) (lf 12349530278) (lf 13208337187768711561254) (lf 3539287)) (node (lf 88521223381137) (lf 8523309103) (lf 1957999) (lf 12482723847))) (node (node (node (lf 110511187370117) (lf 123156845821996) (lf 110511187370117) (lf 110511187370117)) (lf 1384489) (lf 778319) (lf 3383707)) (node (node (lf 10537345173) (lf 17046683715) (lf 10537345173) (lf 10537345173)) (lf 35737416622125) (lf 1826911) (lf 3473717)) (node (lf 121506572230797) (lf 106115288703129) (lf 128108608659625) (lf 3391845)) (node (lf 2886000675) (lf 1613893) (lf 1908945) (lf 2031751)))) (node (node (node (node (lf 1106053) (lf 16644243480) (lf 1106053) (lf 1106053)) (lf 29140078338053) (lf 57729259987013) (lf 1711436586065690716)) (node (node (lf 95118293049477) (lf 102266795671606) (lf 95118293049477) (lf 95118293049477)) (lf 8560118005452542083208) (lf 14564237461) (lf 3277079)) (node (node (lf 100615985504407) (lf 16912449615) (lf 100615985504407) (lf 100615985504407)) (lf 12953460881) (lf 12986944727638820388896) (lf 3522881)) (node (lf 14966579355) (lf 106115557187741) (lf 7315742763) (lf 3252619))) (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 647245) (lf 17114800321)) (node (node (lf 2214731785) (lf 12482895930) (lf 2214731785) (lf 2214731785)) (lf 26941055082509) (lf 16711950553) (lf 3424547)) (node (node (lf 119309428007061) (lf 16644866148) (lf 119309428007061) (lf 119309428007061)) (lf 101716973625493) (lf 13134568226422339960868) (lf 3260747)) (node (lf 35736342700049) (lf 9298023808194401632412) (lf 139104127639781) (lf 3539327))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 56628540137507) (lf 7315628109) (lf 3252619)) (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (lf 8707709974640019669132) (lf 53332555816989) (lf 3440941)) (node (lf 102815008792731) (lf 12282282134) (lf 130857454854310) (lf 3342685)) (node (lf 123705863938193) (lf 11732417493144888000542) (lf 13503584176538449985582) (lf 1105987))) (node (node (node (lf 110512261177481) (lf 138550008840236) (lf 110512261177481) (lf 110512261177481)) (lf 26940786663433) (lf 1827023) (lf 3244301)) (node (node (lf 99516339626117) (lf 123158724870216) (lf 99516339626117) (lf 99516339626117)) (lf 35737416605713) (lf 69825498701911) (lf 3408183)) (node (lf 8117288054694580748428) (lf 136901614280857) (lf 136904835915977) (lf 3359079)) (node (lf 11476967587) (lf 11953940561512599404548) (lf 1007667) (lf 17046757502)))) (node (node (node (node (lf 1089541) (lf 94568469331996) (lf 1089541) (lf 1089541)) (lf 88255274378863047984037892) (lf 99135754527527676485877828) (lf 208915598770268)) (node (node (lf 647199) (lf 12214460470) (lf 647199) (lf 647199)) (lf 32438747504683) (lf 1540282755513507910) (lf 3473689)) (node (node (lf 10330320810210796666888) (lf 15033172054) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187619) (lf 7181475939) (lf 3342661)) (node (lf 18144022470681) (lf 103916399599773) (lf 1941613) (lf 3375485))) (node (node (node (lf 11074117765) (lf 94569274638376) (lf 11074117765) (lf 11074117765)) (lf 125906229436549) (lf 876623) (lf 16980582593)) (node (node (lf 5436088337) (lf 125356808634426) (lf 5436088337) (lf 5436088337)) (lf 11068532859376786292772) (lf 16711884953) (lf 3227943)) (node (node (lf 6789122479188201341064) (lf 138553901154406) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442524820) (lf 129757741613220) (lf 3211601)) (node (lf 87045020344130017658339344) (lf 4362559519) (lf 15906676909) (lf 10470088732))) (node (node (node (lf 22541666230281) (lf 98967589650476) (lf 22541666230281) (lf 22541666230281)) (lf 127004935774371) (lf 15906480325) (lf 3326211)) (node (node (lf 15944596496389) (lf 13422362691) (lf 15944596496389) (lf 15944596496389)) (lf 385067) (lf 68725718491165) (lf 3211569)) (node (lf 51129237020685) (lf 136901614297269) (lf 1908841) (lf 3375457)) (node (lf 7084274890716363292816) (lf 175926222913568) (lf 17114718439) (lf 704519))) (node (node (node (lf 7379454313395251101828) (lf 105565196386356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 57727649128457) (lf 53331750363153) (lf 3244303)) (node (node (lf 810733705035423876) (lf 138551887888456) (lf 810733705035423876) (lf 810733705035423876)) (lf 11879702701) (lf 69825364418591) (lf 3440955)) (node (lf 8117414157133615890572) (lf 136901614182553) (lf 15638241481) (lf 3506535)) (node (lf 24741763391523) (lf 13490495621) (lf 16712016057) (lf 98966247473176)))) (node (node (node (node (lf 1409392645) (lf 105563585773596) (lf 1409392645) (lf 1409392645)) (lf 99517413499043) (lf 114912455614661) (lf 8523833455)) (node (node (lf 1433745) (lf 125356540198966) (lf 1433745) (lf 1433745)) (lf 10994736881380318601250) (lf 1540282755446259734) (lf 3244315)) (node (node (lf 10330573015638421438472) (lf 16912449622) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 92484965266054652776169490) (lf 1876069) (lf 3408201)) (node (lf 53328528793625) (lf 106115557138589) (lf 68726792429645) (lf 3473789))) (node (node (node (lf 73735) (lf 105564391079976) (lf 73735) (lf 73735)) (lf 8412526037914533249156) (lf 1695949) (lf 2040001)) (node (node (lf 10805715081) (lf 139650460008506) (lf 10805715081) (lf 10805715081)) (lf 103915728511147) (lf 136903761928345) (lf 3424553)) (node (node (lf 7969822190145161560200) (lf 139654889193596) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405335) (lf 61029942616103) (lf 3408215)) (node (lf 123705863954589) (lf 8523358263) (lf 139104127590605) (lf 12080021511))) (node (node (node (lf 79791760605864921497911300) (lf 11543273516) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875298467) (lf 8707854109071898083468) (lf 3482023)) (node (node (lf 10182728842672787832836) (lf 15301640259) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040452263) (lf 16980353229) (lf 3227955)) (node (lf 10478164982626875768844) (lf 101717107875993) (lf 57731139051561) (lf 3490145)) (node (lf 8265006124671490523280) (lf 869298094524989600) (lf 1941737) (lf 15301640199))) (node (node (node (lf 24740957888517) (lf 13893009460) (lf 24740957888517) (lf 24740957888517)) (lf 10920940892388331929608) (lf 14027432081) (lf 3457297)) (node (node (lf 47830433718291) (lf 15033172047) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766697) (lf 139652943691934) (lf 3277119)) (node (lf 253979) (lf 1531963) (lf 128108474212521) (lf 3244399)) (node (lf 55528357404707) (lf 15369543813) (lf 8389615723) (lf 10201096216))))) (node (node (node (node (node (lf 548869) (lf 123155503644696) (lf 548869) (lf 548869)) (lf 29139809902597) (lf 126457663250566) (lf 8523833403)) (node (node (lf 86321394720901) (lf 16644472884) (lf 86321394720901) (lf 86321394720901)) (lf 6789194545579406164104) (lf 1777861) (lf 3277077)) (node (node (lf 84022336846697872777953286) (lf 15436734566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751733905) (lf 12986944728738600517664) (lf 3440961)) (node (lf 10805829787) (lf 12550750362) (lf 1925227) (lf 3359091))) (node (node (node (lf 4630814725) (lf 10469687324) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 8560262138234951729288) (lf 2089213)) (node (node (lf 1187857) (lf 105565599039546) (lf 1187857) (lf 1187857)) (lf 129205167022243) (lf 53332287234073) (lf 3490077)) (node (node (lf 119307280507017) (lf 138553498501216) (lf 119307280507017) (lf 119307280507017)) (lf 1387137825643986964) (lf 13134568226422340206628) (lf 3162443)) (node (lf 35736342732817) (lf 139100905971869) (lf 15906726117) (lf 3408255))) (node (node (node (lf 1237127) (lf 11274993704) (lf 1237127) (lf 1237127)) (lf 30239724216359) (lf 7315529805) (lf 3187075)) (node (node (lf 1812111379) (lf 12885606464) (lf 1812111379) (lf 1812111379)) (lf 6936768500368374268044) (lf 12765696389844770185242) (lf 3244331)) (node (lf 50029859659795) (lf 12349530262) (lf 13208364209916567142438) (lf 3342681)) (node (lf 106113677893785) (lf 8523309087) (lf 69826438324327) (lf 12483354682))) (node (node (node (lf 110512261111941) (lf 125355869110316) (lf 110512261111941) (lf 110512261111941)) (lf 26940786663461) (lf 909391) (lf 3178761)) (node (node (lf 99516071190661) (lf 13422420040) (lf 99516071190661) (lf 99516071190661)) (lf 35737416622121) (lf 53332690034775) (lf 3506485)) (node (lf 121508719730843) (lf 136902151184565) (lf 16712016103) (lf 3424613)) (node (lf 3422871587) (lf 55530505183301) (lf 1908913) (lf 16912449543)))) (node (node (node (node (lf 1335429) (lf 138548666662936) (lf 1335429) (lf 1335429)) (lf 55528894341157) (lf 44535120453641) (lf 208915598884972)) (node (node (lf 112711552966797) (lf 105565330604086) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123400) (lf 120960776175764) (lf 3375385)) (node (node (lf 86871620378758) (lf 16913129596) (lf 86871620378758) (lf 86871620378758)) (lf 7084346957107568115856) (lf 15101304993) (lf 3547567)) (node (lf 14966579351) (lf 103916399665325) (lf 7449960547) (lf 3449251))) (node (node (node (lf 11074084997) (lf 16644276252) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 630851) (lf 2089185)) (node (node (lf 3288473609) (lf 13893058618) (lf 3288473609) (lf 3288473609)) (lf 59926672416805) (lf 15101272217) (lf 3457315)) (node (node (lf 101715631349897) (lf 138553766936676) (lf 101715631349897) (lf 101715631349897)) (lf 103915996881045) (lf 129757943210180) (lf 3293515)) (node (lf 53328528744465) (lf 9298023808193998979228) (lf 130307900350637) (lf 10200743943))) (node (node (node (lf 22541666164741) (lf 16644374568) (lf 22541666164741) (lf 22541666164741)) (lf 88858040197222780681601030) (lf 7315496973) (lf 3260675)) (node (node (lf 15944596496403) (lf 16644571200) (lf 15944596496403) (lf 15944596496403)) (lf 8707709976289488437388) (lf 68725718605853) (lf 3457325)) (node (lf 10604478619) (lf 106115288719541) (lf 1071984270166769830) (lf 3244383)) (node (lf 106113677861009) (lf 11732696716321784971294) (lf 16040943847) (lf 13422362631))) (node (node (node (lf 110512261243017) (lf 139649520484396) (lf 110512261243017) (lf 110512261243017)) (lf 57727649128487) (lf 1958095) (lf 3326221)) (node (node (lf 10537312389) (lf 125357748158536) (lf 10537312389) (lf 10537312389)) (lf 35737416572945) (lf 53332690001951) (lf 3424567)) (node (lf 8117414157133615939732) (lf 106115288604825) (lf 136904835915945) (lf 3408231)) (node (lf 11476983971) (lf 13758963909) (lf 811059) (lf 85772107743256)))) (node (node (node (node (lf 872488965) (lf 98966515908636) (lf 872488965) (lf 872488965)) (lf 95119098552483) (lf 99135164195684672269221896) (lf 16980353213)) (node (node (lf 647215) (lf 13893025846) (lf 647215) (lf 647215)) (lf 58827831877675) (lf 1540282755513507862) (lf 3490073)) (node (node (lf 10330573015638421454868) (lf 15301640278) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3557187603) (lf 6778806307) (lf 3227975)) (node (lf 35736342749213) (lf 139100906021037) (lf 68726792478821) (lf 3391869))) (node (node (node (lf 11074183301) (lf 98967321215016) (lf 11074183301) (lf 11074183301)) (lf 6641602578041397330052) (lf 876611) (lf 2072801)) (node (node (lf 5436219409) (lf 126456320278586) (lf 5436219409) (lf 5436219409)) (lf 11068532857727317475340) (lf 136904298930377) (lf 3309863)) (node (node (lf 7969822190145161576596) (lf 139653412798566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167217803412) (lf 1062977070777794724) (lf 3244369)) (node (lf 87046200935750735069642768) (lf 8523358267) (lf 16980484301) (lf 11274616839))) (node (node (node (lf 40133852274697) (lf 100067101294636) (lf 40133852274697) (lf 40133852274697)) (lf 100617059377319) (lf 15906611405) (lf 3350935)) (node (node (lf 29139004497941) (lf 1695811) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 12839366271999406604316) (lf 3244337)) (node (lf 10477894764999764770828) (lf 106115288719529) (lf 57731273498697) (lf 3408225)) (node (lf 8265006124671624773784) (lf 12953559225) (lf 16040911023) (lf 1106006))) (node (node (node (lf 7379454317793767399558) (lf 12080144436) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 10920688686960707141640) (lf 12396576851988690042896) (lf 3260687)) (node (node (lf 1237015) (lf 139651399532616) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 105785658223678075989245982) (lf 3522875)) (node (lf 1302559) (lf 7084382990303170461848) (lf 15638241449) (lf 3539303)) (node (lf 29139809902627) (lf 125907571875973) (lf 16711884985) (lf 100065759117336)))) (node (node (node (node (lf 2483134469) (lf 10469531676) (lf 2483134469) (lf 2483134469)) (lf 125905692565667) (lf 119311039013063) (lf 8523735135)) (node (node (lf 1695889) (lf 126456051843126) (lf 1695889) (lf 1695889)) (lf 102816082665643) (lf 1777753) (lf 3277083)) (node (node (lf 84122774184073) (lf 17046683734) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 59930162520101) (lf 3424585)) (node (lf 53330676293663) (lf 139101174472885) (lf 68726792429613) (lf 3506557))) (node (node (node (lf 188423) (lf 11274838056) (lf 188423) (lf 188423)) (lf 8412526040113757855876) (lf 1925327) (lf 16711950529)) (node (node (lf 14026940553) (lf 12885450816) (lf 14026940553) (lf 14026940553)) (lf 103915460059301) (lf 1117015867454455960) (lf 3457321)) (node (lf 1269787) (lf 3691307031) (lf 61029808365639) (lf 3424599)) (node (lf 106113677910169) (lf 8523358255) (lf 130307497500845) (lf 12080701492))) (node (node (node (lf 84122371432581) (lf 109962706092076) (lf 84122371432581) (lf 84122371432581)) (lf 127005875364007) (lf 1695823) (lf 3514795)) (node (node (lf 10182836931262867980292) (lf 15435874371) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1071953480082866342) (lf 14832738461) (lf 3375413)) (node (lf 88521223397517) (lf 136901614297257) (lf 15638257893) (lf 3514795)) (node (lf 1335331) (lf 565315) (lf 15906709713) (lf 15301927012))) (node (node (node (lf 42334217805837) (lf 12080300084) (lf 42334217805837) (lf 42334217805837)) (lf 10920940892388331913224) (lf 15101206729) (lf 3490065)) (node (node (lf 30238650343447) (lf 15034081376) (lf 30238650343447) (lf 30238650343447)) (lf 11879686313) (lf 1843297) (lf 3326271)) (node (lf 6375596059) (lf 11585104749883086422042) (lf 16712016073) (lf 3285391)) (node (lf 55528894275619) (lf 1630279) (lf 8389615707) (lf 109961363914776))))) (node (node (node (node (node (lf 548899) (lf 125354526933016) (lf 548899) (lf 548899)) (lf 55528894308389) (lf 1646665) (lf 2072701)) (node (node (lf 95117487743109) (lf 138550545711156) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034123428) (lf 1810581) (lf 3211543)) (node (node (lf 84023517438318590189256710) (lf 2031695) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953460905) (lf 12986944728738600452128) (lf 3473729)) (node (lf 10805829783) (lf 106115557187765) (lf 7449976939) (lf 3391859))) (node (node (node (lf 78582687194285503361908741) (lf 123155772080156) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517145063557) (lf 8560262142083443769480) (lf 2089209)) (node (node (lf 2214731789) (lf 12482797626) (lf 2214731789) (lf 2214731789)) (lf 1053937981860438178) (lf 1549287205854838808) (lf 3522845)) (node (node (lf 119309428007063) (lf 139653010145376) (lf 119309428007063) (lf 119309428007063)) (lf 169328347742228) (lf 13134550210374361710628) (lf 3195211)) (node (lf 53328528777233) (lf 139100905906333) (lf 16980484331) (lf 3441023))) (node (node (node (lf 1368199) (lf 123156577386536) (lf 1368199) (lf 1368199)) (lf 56628003282983) (lf 7315497029) (lf 3195139)) (node (node (lf 1812127763) (lf 123158187999296) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486564) (lf 1810525) (lf 3309867)) (node (lf 10404368998033204142098) (lf 101167352037526) (lf 13208364209366475784230) (lf 3359067)) (node (lf 123705863938201) (lf 8523276335) (lf 69826438291503) (lf 12885426183))) (node (node (node (lf 92919001391241) (lf 126455380754476) (lf 92919001391241) (lf 92919001391241)) (lf 22542605918217) (lf 1712335) (lf 3178765)) (node (node (lf 10268876933) (lf 13893173320) (lf 10268876933) (lf 10268876933)) (lf 35737416605737) (lf 69825498701915) (lf 3522869)) (node (lf 121508719763613) (lf 101716973658265) (lf 15638257865) (lf 3457381)) (node (lf 87650737709102135901454371) (lf 55530236715013) (lf 1071986469257216176) (lf 16912539772)))) (node (node (node (node (lf 1335431) (lf 139648178307096) (lf 1335431) (lf 1335431)) (lf 55528357404677) (lf 44535120437257) (lf 208915598884956)) (node (node (lf 253969) (lf 12214362166) (lf 253969) (lf 253969)) (lf 8560118009301034107016) (lf 52232775720983) (lf 3408153)) (node (node (lf 1253401) (lf 17046683727) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 8302034753247350751392) (lf 3178821)) (node (lf 999887088878043286) (lf 103916399665309) (lf 15906726059) (lf 3187075))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 876621) (lf 2089153)) (node (node (lf 5435957257) (lf 12482953274) (lf 5435957257) (lf 5435957257)) (lf 59926403915789) (lf 16711885001) (lf 3178789)) (node (node (lf 119307817394313) (lf 139653278580836) (lf 119307817394313) (lf 119307817394313)) (lf 846777897163456660) (lf 129757943210148) (lf 3342667)) (node (lf 53330676293657) (lf 4362559543) (lf 16980484325) (lf 10201653272))) (node (node (node (lf 40133852209157) (lf 138549740404776) (lf 40133852209157) (lf 40133852209157)) (lf 88859811120685952352403462) (lf 14832771277) (lf 3285391)) (node (node (lf 29138736029715) (lf 138551351017536) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 68725987057741) (lf 3522861)) (node (lf 12483543195) (lf 101717107974313) (lf 127558852591782) (lf 3277151)) (node (lf 123705863905425) (lf 1581121) (lf 17114718443) (lf 1695751))) (node (node (node (lf 6198790635083801870468) (lf 100067638165556) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727112241161) (lf 1712209) (lf 3162383)) (node (node (lf 12147990677) (lf 126457259802696) (lf 12147990677) (lf 12147990677)) (lf 11215841098488869093392) (lf 69825498701855) (lf 3522871)) (node (lf 8117414157133615939724) (lf 136902151184553) (lf 128108608430249) (lf 3424615)) (node (lf 93469629776035) (lf 125907840344261) (lf 203417839222834) (lf 92369177608216)))) (node (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (lf 99517145063587) (lf 99135754527523827993837576) (lf 139104060407996)) (node (node (lf 9961593105864873607174) (lf 12214517814) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831861283) (lf 1540279456911376406) (lf 3522841)) (node (node (lf 10330573011789929414664) (lf 15435874390) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3691405347) (lf 7181492323) (lf 3342663)) (node (lf 53328528793629) (lf 139100906021021) (lf 59930565189677) (lf 3416479))) (node (node (node (lf 13221798021) (lf 100066832859176) (lf 13221798021) (lf 13221798021)) (lf 8412526040113757855906) (lf 876635) (lf 2072769)) (node (node (lf 82209907429036952849055752) (lf 16644522042) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11068532859376786243596) (lf 123709622395033) (lf 3375401)) (node (node (lf 7969822186296669536392) (lf 16913465468) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366241058964) (lf 1892455) (lf 3342673)) (node (lf 88521357631641) (lf 4362526767) (lf 16980484269) (lf 11275395112))) (node (node (node (lf 40134926016521) (lf 102266124582956) (lf 40134926016521) (lf 40134926016521)) (lf 127005338443943) (lf 14832738445) (lf 3416479)) (node (node (lf 29138736029701) (lf 704579) (lf 29138736029701) (lf 29138736029701)) (lf 909359) (lf 15101304989) (lf 3326257)) (node (lf 10478164982626875818004) (lf 106115288719513) (lf 57731273498665) (lf 3440993)) (node (lf 8265006124671624773776) (lf 12953559201) (lf 9372022478413690945710) (lf 15033171975))) (node (node (node (lf 1155085) (lf 109963242962996) (lf 1155085) (lf 1155085)) (lf 10920940892388331929636) (lf 12396644407632502292496) (lf 3293455)) (node (node (lf 17044108140563) (lf 704591) (lf 17044108140563) (lf 17044108140563)) (lf 11879702697) (lf 139653010940110) (lf 3211583)) (node (lf 2214846487) (lf 9150449853405433495704) (lf 136904835899593) (lf 3309933)) (node (lf 55528088969251) (lf 15369609413) (lf 136904768684216) (lf 102264782405656)))) (node (node (node (node (lf 4630618117) (lf 109961632350236) (lf 4630618117) (lf 4630618117)) (lf 125906229436579) (lf 8560262142083443769540) (lf 1720444884832075870)) (node (node (lf 1433759) (lf 16644489270) (lf 1433759) (lf 1433759)) (lf 102815948431523) (lf 53332287348809) (lf 3326235)) (node (node (lf 119307280507029) (lf 125359358771296) (lf 119307280507029) (lf 119307280507029)) (lf 169328347856932) (lf 59930430971941) (lf 3457353)) (node (lf 18143888220177) (lf 106115557073053) (lf 59930162339885) (lf 3539325))) (node (node (node (lf 319495) (lf 109962437656616) (lf 319495) (lf 319495)) (lf 1368103) (lf 15705161932) (lf 1843393)) (node (node (lf 14027071633) (lf 109964048269376) (lf 14027071633) (lf 14027071633)) (lf 130303739125925) (lf 6376104027) (lf 3506473)) (node (lf 32437673631771) (lf 1396146124410372118) (lf 13208364209916567371846) (lf 3473751)) (node (lf 123705863954585) (lf 8523358239) (lf 139104127393965) (lf 12214255623))) (node (node (node (lf 110510650499205) (lf 13892943916) (lf 110510650499205) (lf 110510650499205)) (lf 6715398561535624495238) (lf 663631) (lf 3522821)) (node (node (lf 86321931657349) (lf 2031683) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 16980353181) (lf 3391797)) (node (lf 121506840682651) (lf 136901614297241) (lf 136904835916005) (lf 3539297)) (node (lf 2617548835) (lf 581699) (lf 1941713) (lf 15435874311))) (node (node (node (lf 9887797112474236461060) (lf 123157382692916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 101716168335525) (lf 14027399313) (lf 3490067)) (node (node (lf 47830836387863) (lf 15301640271) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 53332690051153) (lf 3350935)) (node (lf 253975) (lf 12617998506) (lf 16712016041) (lf 3309935)) (node (lf 29140078370853) (lf 56630687899719) (lf 8389615675) (lf 10201194520))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126454038577176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969221) (lf 44535120453701) (lf 68727732019293)) (node (node (lf 95118293082253) (lf 139650057355316) (lf 95118293082253) (lf 95118293082253)) (lf 8560081976655523119240) (lf 1613973) (lf 3227927)) (node (node (lf 84023517546408279781031942) (lf 2031823) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879653521) (lf 12986944728738332016672) (lf 3506497)) (node (lf 10671579287) (lf 106115557187757) (lf 7315742819) (lf 3424627))) (node (node (node (lf 9463472261) (lf 125354795368476) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 8560262142083443753096) (lf 17114800353)) (node (node (lf 3288473613) (lf 109963645616186) (lf 3288473613) (lf 3288473613)) (lf 1417261) (lf 15101272265) (lf 3178785)) (node (node (lf 88520954912905) (lf 126459138850916) (lf 88520954912905) (lf 88520954912905)) (lf 103916265447589) (lf 13134568224772871192612) (lf 3244363)) (node (lf 53330676293661) (lf 9298023808194401697964) (lf 15906726061) (lf 3506559))) (node (node (node (lf 1630343) (lf 125355600674856) (lf 1630343) (lf 1630343)) (lf 56628540153895) (lf 5167947789) (lf 3227907)) (node (node (lf 10109040946669330530323) (lf 125357211287616) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 8707709976289488486540) (lf 68725987057755) (lf 3391789)) (node (lf 10404369013426501148690) (lf 101167352037526) (lf 130857454854342) (lf 3277149)) (node (lf 106113677893777) (lf 8523276319) (lf 13503516619794991923246) (lf 12886007872))) (node (node (node (lf 110511187435657) (lf 16644407340) (lf 110511187435657) (lf 110511187435657)) (lf 57727112241189) (lf 1695943) (lf 3195149)) (node (node (lf 12147957909) (lf 13422477384) (lf 12147957909) (lf 12147957909)) (lf 26941055115281) (lf 53332690034719) (lf 3359031)) (node (lf 6936696433977169445004) (lf 136901614280873) (lf 15638257833) (lf 3539301)) (node (lf 11208532131) (lf 11953832472922519257092) (lf 1007715) (lf 17046683655)))) (node (node (node (node (lf 10872733828) (lf 92369446043676) (lf 10872733828) (lf 10872733828)) (lf 55528894275589) (lf 57729796874249) (lf 1711436586065690716)) (node (node (lf 647185) (lf 109963377180726) (lf 647185) (lf 647185)) (lf 1400875) (lf 52232641372183) (lf 3424537)) (node (node (lf 18143619768329) (lf 17047347326) (lf 18143619768329) (lf 18143619768329)) (lf 3959857203) (lf 6913040483) (lf 3227973)) (node (lf 1318945) (lf 139100906021045) (lf 130857723322538) (lf 3219847))) (node (node (node (lf 10000375941) (lf 139648446742556) (lf 10000375941) (lf 10000375941)) (lf 125905692565637) (lf 745551) (lf 2072825)) (node (node (lf 3288604689) (lf 123157785346106) (lf 3288604689) (lf 3288604689)) (lf 11068262641749675245580) (lf 14564270233) (lf 3211559)) (node (node (lf 119309428072601) (lf 16644882534) (lf 119309428072601) (lf 119309428072601)) (lf 103366442524836) (lf 127558718357668) (lf 3178833)) (node (lf 53330676293649) (lf 4362559535) (lf 15906676941) (lf 10469212167))) (node (node (node (lf 40134925950981) (lf 139649252048936) (lf 40134925950981) (lf 40134925950981)) (lf 100616656707747) (lf 14832738501) (lf 3293443)) (node (node (lf 29139004465171) (lf 139650862661696) (lf 29139004465171) (lf 29139004465171)) (lf 401455) (lf 68725987057693) (lf 3178801)) (node (lf 1286173) (lf 101717107974297) (lf 1071984270166769830) (lf 3318163)) (node (lf 123708011454609) (lf 4362477601) (lf 16040943791) (lf 1695879))) (node (node (node (lf 7379382255801213173892) (lf 102266661453876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786647049) (lf 53331750395977) (lf 3211535)) (node (node (lf 12147925125) (lf 16644636744) (lf 12147925125) (lf 12147925125)) (lf 106114751783085) (lf 69825364451415) (lf 3359035)) (node (lf 8117414155484147122316) (lf 136902151184537) (lf 16712016101) (lf 3457383)) (node (lf 1351717) (lf 15369576645) (lf 16712016089) (lf 94568200896536)))) (node (node (node (node (lf 2483101701) (lf 102265050841116) (lf 2483101701) (lf 2483101701)) (lf 125905424130211) (lf 99135754527527676485877768) (lf 2089087)) (node (node (lf 1302673) (lf 123157516910646) (lf 1302673) (lf 1302673)) (lf 10994736874783114616866) (lf 12617996333166656798742) (lf 3195163)) (node (node (lf 10330573015638421454856) (lf 2031702) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3691405331) (lf 6913024035) (lf 3375433)) (node (lf 35736342749209) (lf 106115557138605) (lf 68726792478765) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 102265856147496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 2040033)) (node (node (lf 10805715085) (lf 138550948364346) (lf 10805715085) (lf 10805715085)) (lf 97318390292645) (lf 136904298930329) (lf 3408169)) (node (node (lf 7969822190145161576584) (lf 17047683198) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1499191) (lf 61029942616135) (lf 3359063)) (node (lf 106113677910173) (lf 4362526751) (lf 15906480301) (lf 11543830572))) (node (node (node (lf 40134926082057) (lf 105564659515436) (lf 40134926082057) (lf 40134926082057)) (lf 127005875314855) (lf 15906480269) (lf 3449251)) (node (node (lf 29139004465157) (lf 15033172035) (lf 29139004465157) (lf 29139004465157)) (lf 11745452199) (lf 123709890863261) (lf 3195187)) (node (lf 10478164982626875817996) (lf 136902151184567) (lf 57731273269289) (lf 3473761)) (node (lf 8265006124671624741008) (lf 12953526433) (lf 1958125) (lf 15033491552))) (node (node (node (lf 24740957921293) (lf 12080242740) (lf 24740957921293) (lf 24740957921293)) (lf 10920940888539839889416) (lf 14027432137) (lf 3326223)) (node (node (lf 30238247673875) (lf 1695830) (lf 30238247673875) (lf 30238247673875)) (lf 12953460911) (lf 123160269275294) (lf 3244351)) (node (lf 270367) (lf 9150449853405299277976) (lf 136904835899561) (lf 3211631)) (node (lf 29140078338083) (lf 13758931077) (lf 8523849851) (lf 105563317338136)))) (node (node (node (node (lf 2483200005) (lf 10469629980) (lf 2483200005) (lf 2483200005)) (lf 99517413531813) (lf 7969930299079227113608) (lf 17114710238)) (node (node (lf 1695919) (lf 138550679928886) (lf 1695919) (lf 1695919)) (lf 129204227498147) (lf 53332287348761) (lf 3391773)) (node (node (lf 88520954929289) (lf 126458870415456) (lf 88520954929289) (lf 88520954929289)) (lf 169328347856916) (lf 59930162274341) (lf 3490121)) (node (lf 35736342732825) (lf 103915996946589) (lf 68726792233005) (lf 3359103))) (node (node (node (lf 581639) (lf 11274936360) (lf 581639) (lf 581639)) (lf 30239321546787) (lf 1679437) (lf 1144052860462039232)) (node (node (lf 7674638256168252833928) (lf 12885549120) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130304812884139) (lf 6241869851) (lf 3522857)) (node (lf 32437539397651) (lf 101167352037526) (lf 13208364209916567371814) (lf 3490135)) (node (lf 123708011454623) (lf 8523309111) (lf 9298226494919463764140) (lf 12214919222))) (node (node (node (lf 92919001325701) (lf 11543429164) (lf 92919001325701) (lf 92919001325701)) (lf 8486285992611741450374) (lf 647239) (lf 3547567)) (node (node (lf 99516339658901) (lf 16912449603) (lf 99516339658901) (lf 99516339658901)) (lf 26941189365801) (lf 1135030266232406172) (lf 3424565)) (node (lf 86322065875085) (lf 106115288703145) (lf 128108608659657) (lf 3375461)) (node (lf 3422855203) (lf 811075) (lf 1941681) (lf 2031623))) (node (node (node (lf 9887797121270329483268) (lf 125356405981236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 92919941079177) (lf 15101206673) (lf 3178773)) (node (node (lf 47832447000599) (lf 15302516836) (lf 47832447000599) (lf 47832447000599)) (lf 12953460909) (lf 53332690051105) (lf 3375425)) (node (lf 6375596055) (lf 12617998490) (lf 15638012073) (lf 3342703)) (node (lf 24741763391493) (lf 98531217785703672605851654) (lf 8523833451) (lf 13892780056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ee26484e30a05 0x17d249ec225001d 0x85449e493f86ce 0x7240dc80a0927b) (w 0x19b43c686ce8393 0x1b724a0c09505da 0x194c32849438f2a 0x17f43054651800e)) (q (w 0x251e32b86de928b 0x10dc32387890e4d 0x197c3844949800e 0x252e186831e8e13) (w 0xc724a6c5b30879 0x1e043b2494f861e 0x191a4a9c6e112a3 0x192600386478c92))) (q (q (w 0x254322878f0cdd 0x4fc09e8955800e 0x4f60ac815500f2 0x1b9a4abc78b0e05) (w 0x1e843b446e78f42 0x8ac10c800e8ed3 0x256e073833312b3 0x1c044aec7950f25)) (q (w 0x2586187831e92bf 0xc724b1c9470f2d 0x16c42964965840a 0x19543c285ec92cf) (w 0x25a62b789668f0b 0x6fe0df81cf0141 0x2fa0e7c20b0639 0xc724b5c1c1010e)))) (q (q (q (w 0x133c281496d83fa 0x254329867692df 0x19de04382ca8ca7 0xcd24b8c38d0669) (w 0x1e34331497381da 0x25d604a80590cda 0x17b24bbc049022d 0x2824bcc6610f06)) (q (w 0x39c199497b839a 0x25fe10b800e92fb 0x18343c187a10f21 0x164430547838bda) (w 0x1b743ca868c9303 0x1b9632f86e49307 0x261610e8231001d 0x1cea2dcc5b90879))) (q (q (w 0x26263d289878f16 0x1e94375c78b0dd5 0x16a62d485b89317 0x124a2dcc4e90a05) (w 0x1e92330c6610e6e 0xcba4c6c76d0f16 0x1e843cf498f927a 0x264e4c283329323)) (q (w 0x14b24cac3f90a61 0x197c37649978aee 0x1db63c5876c8ddb 0x14c24ccc22d065d) (w 0x1c041e8499b890e 0x1e4c3ca8752933b 0x17d24cfc5030f27 0x268e1b489a18962))))) (q (q (q (q (w 0x1c1c3acc75b0eb1 0x269e4af83d0934b 0x1c924d4c4830a5d 0x25421b866f0f1e) (w 0x26b64c283349357 0x3a4d7c9910ea1 0x1e2c3b149b18f86 0x26ce3e3800e8ec7)) (q (w 0x232a4dac3ef0a55 0x10924dbc37106d6 0xfbc29749b988f6 0x14ba4dec5791377) (w 0x26fe1f785790446 0x3a360c78f0d81 0x250c38047b78f6e 0x270e3dd800e9383))) (q (q (w 0x271617d830510ad 0x1b1a4e3c7e1001d 0x1e3c34b49c98f2a 0x272e26781588d2f) (w 0x26ea32bc6570ea9 0x12e42fa49cd8ae2 0x27462d3843c939f 0x1d824e9c215065d)) (q (w 0xbcc05047618f2a 0x1b2e3c086ca85e7 0x197c35249d58f32 0x275e10b852e8d4b) (w 0xcfa4ecc24f0689 0x12b42fa49db84a6 0x277e3c0879893bb 0x275615a89d50c15)))) (q (q (q (w 0x18324f0c7530a0d 0xbd405049e38bfa 0x17dc2cd860a85eb 0x195632a899c93cb) (w 0x1b724f3c93d0665 0x27a619286558caa 0xa324f5c2570511 0x16b429649ed85f6)) (q (w 0x1a7e3ca869e93df 0xe844f8c2190669 0x27d62d2843c93e7 0xdfa144c2170511) (w 0xa7416249f7872a 0x27ee12980a093f3 0x27f62c0836d13b9 0x27fe14581e70519))) (q (q (w 0x2772500c50f0a49 0x16cc4fa4a038b02 0x130425f850493eb 0x281607689e6897f) (w 0xe024c7c367131d 0xfbc2454a07853a 0xad42c482989413 0x166c3084a0b855e)) (q (w 0x1a864a386a0941b 0x60c1bf4a0f864a 0x284e14783829423 0x10da32dc65b0d45) (w 0xa6c1be46a38e4a 0x285e0a4837e942b 0x183250aca150142 0x8144944a198bd2)))))) (q (q (q (q (q (w 0x254c18e4a1b9106 0x179c2f4852512a7 0x74c04b81d8943b 0x7663c5879683a7) (w 0xc3c19189630c15 0x28862fb860a943f 0x10da511c78f0c89 0x282321c6430e46)) (q (w 0x14aa17bc30905ee 0x1e8436d47238b46 0x172c2a4479f8f3e 0x289e08480a0944b) (w 0x14ba514c5cb0a8d 0x26ea515c22907f2 0x1e3433f4a2d8abe 0x19fe00380d90c82))) (q (q (w 0x1be6339877b0df1 0x8ea517c0950796 0x1cda11ac2350016 0x269c305423b8f42) (w 0x155c13b4737835a 0x61c0a54a31848e 0x179c3054a338706 0x246a51bc523146b)) (q (w 0x6f44bd4a3981fe 0x28ee187896c92f7 0x1a4a51ec9570d1d 0x22c1654a3f8eb6) (w 0x10dc32687289483 0x14c2394c7470c9b 0x93c1a0474787ea 0x2916298892c9487)))) (q (q (q (w 0x291e0d080570231 0x1c6a393c727086d 0x255c35c4a4992ae 0x292e2ad852c92af) (w 0x9ea526c78b0d71 0x95c1a04a4f92ae 0x1cbc3c6866c94a3 0x1aea529c473012a)) (q (w 0x3b419846598cb2 0x295607383308d77 0x25252bc9830231 0x197c34a4a598cde) (w 0x1a56165886a8cbf 0x291a347c78b0d1d 0x277c3b24a478946 0x2824efc6090ecb))) (q (q (w 0x150252dc2fd05de 0x8ec35a4a5d87fa 0x29861cf832e94bf 0x2552531c23d0689) (w 0xc7207dc0fb01ee 0x145c4a44a65861a 0x1d942914a678a2a 0x17a42f5860f14d3)) (q (w 0x16442cd869494d7 0x29be238841694db 0x29c626a84a70915 0xd0a140c2810691) (w 0xa041a14a738256 0x29d624f891a8503 0xcf253bc62f126d 0xd6c1a14a79861a))))) (q (q (q (q (w 0xc7a53dc30d1142 0x17d253ec1191306 0x2a060958a7f8af6 0xeb44504a838972) (w 0x80450982b0950b 0x14bc4964a138b36 0x1c043ca86c71426 0xac016857b07a2)) (q (w 0x63c3f48a8100da 0x29dc49c81830172 0x2a1445c884f05ca 0x28f41e846c790d6) (w 0x203407f8a13822e 0x1b1c24d84b91236 0xb940c780491142 0xd0a25cc84f10d6))) (q (q (w 0x8f41a446c786a2 0x1ae4543c2731503 0xb941e887030f16 0x12e4363888703fa) (w 0x6140c7804910d6 0x142c24544b9909e 0x1ae62d885328a17 0x243c2d385b70879)) (q (w 0xb7432a894e9513 0x5941bf82cb1172 0x2a240c1818f0916 0x15ec35c892d040a) (w 0x12b41e6850b03a6 0xa4015802d004e 0x12e405c87e900da 0x213c0c286c7110e)))) (q (q (q (w 0x29fa285c18514e6 0xe2c19a46b9895a 0x74c1cf833494e7 0xac35c83730c6e) (w 0x142c541806d0052 0xf3405c87e90972 0x142e1c6898e8973 0xba44358391140d)) (q (w 0x19143c7866f012a 0x76c1e88007076a 0x1a4c3ad800f0e0e 0x29f408b80d5019a) (w 0xc3448d80ff093e 0x6e4492850b110e 0x1243f388e1121a 0x22840c18173031e))) (q (q (w 0x61403187e90502 0x18e25c806b101a 0x1e543468a390221 0xc34069831f0dba) (w 0x20bc0c78049110e 0x18c0e984b3127e 0x16041e682811142 0x61425c806b101a)) (q (w 0x5ce1d688b880c7 0xa04450406380c6 0x61425c80630373 0xc7c4c1811080c7) (w 0x29ec0698a7c8503 0x2e44fe806c8967 0x18c46781bb0fd2 0x34c53a8a7c8973))))))) (q (q (q (q (q (q (w 0xcb2285c049061a 0x142c443836307aa 0x63c25c80290056 0x6fc49281b7105e) (w 0x20343f4890f013a 0x6fe03188cf0376 0x6fc45083570685 0x18e0c28063119e)) (q (w 0x24da0dfc72d086d 0xd7c196406380c6 0x142e267860c8973 0x15f42fa466f8bfa) (w 0x4ac09689370dbb 0x15043b486b48e5b 0x22841fe82471462 0x81428783471236))) (q (q (w 0x158c496893304be 0x213c47987e90ade 0xccc44385f50aa2 0x1cb4038800b0056) (w 0x1fa409681270256 0x61404e80b90092 0x1a52038c93700c6 0xc742c882dd0556)) (q (w 0x137449c861107a2 0x1c1c0c784c502ca 0x2912095c6e30f36 0xe0c0e782a50b1a) (w 0x4ac0b7839110d6 0x1d6c37183ad1172 0x63c07f81170d26 0x2c0dc8183013a)))) (q (q (q (w 0x1cc53d80270056 0x1bc014802d030a 0x13ec0e980b90fd2 0x24dc038880d079a) (w 0x2e48d804900c6 0x221c013c3670665 0x1cc014802b0016 0x2e43f4807100de)) (q (w 0x221a005c93700c6 0xa401580270966 0x20bc406806f00e6 0x2c49281c9037a) (w 0x63c02487e9121e 0x18c0c2809d0172 0x49c037400b926e 0x12ca013c0b90052))) (q (q (w 0x20340c2818f0092 0x20bc05c81bb00e6 0x1fa403188cf036e 0xf5425c4029926e) (w 0x1cc0158029110e 0x2e446781bb00de 0x2c3f48063004e 0x9e24e891a8017)) (q (w 0x6f440684a11235 0x23cc0058027124a 0xd4c4ed400b80c6 0xa632b873a804f) (w 0x8ec38b40638a06 0x1c6208849100df 0x1252039c5d10a8d 0x1ac145412781e6))))) (q (q (q (q (w 0x4b63c4870e8257 0x5963c68641000d 0x6e604381c102e1 0xc8a0dec4e30921) (w 0xa740f644b3861e 0x1b7c0ec860c8caf 0x14aa349c31f03b3 0xc0c17946958ae2)) (q (w 0xc0e186896c85e7 0x1b7e10581fd108d 0x762387c0f30925 0x14dc24841d98bee) (w 0xd0408489fa8e5b 0x119c2a7473b8686 0xc34349454f88d6 0x13a445646938bee))) (q (q (w 0x218a3cac8af1172 0x1dec339498f840a 0x1be637c80948ce7 0x1a9a4edc5f70c19) (w 0x6c4353c66d0f1a 0x101c24841b1812a 0x1a9c04a44078a02 0x27ee11e828a8d4f)) (q (w 0x13c627884ef1355 0x27f63f682051009 0xe44503c2a106f9 0x10c022833e9473) (w 0x29d64b18324948b 0x11541634a7b8c1a 0x1e3c3bb445588a6 0x1c9621b85c70e4a)))) (q (q (q (w 0x51400386470d31 0x2a0e14e837c8c8f 0x282544c14506f5 0x1ab2178c30105e2) (w 0x1c10886410f1a 0x1bbe3d086ee8c83 0xb12379c70b0de5 0x91c13b4a8b853e)) (q (w 0x19163228006951b 0x192237cc6f90791 0x2a3e18983110406 0x288e0038a230d09) (w 0x124a339c6730129 0x143c29f4a9181fe 0x175623585d49527 0x13da27ac46909e9))) (q (q (w 0x11a427c44f788d2 0x976022825c89f3 0x42a022c04504bd 0x104036410b8086) (w 0x41601d810480db 0x11d2083c03b020d 0xfc1ff425f88ba 0x16601c805887ff)) (q (w 0xfa21f3c3db07cd 0x118427943e987b6 0x13ce23185c688eb 0x1722239c45d08e5) (w 0xec08145c788c6 0x92e01e824a8207 0x25d2126c03d0499 0xf7c53345c98072)))))) (q (q (q (q (q (w 0x1c96231872492eb 0x1cea07dc03b01f5 0x1274203473b86b2 0x192e3258006880f) (w 0x92003c64f000d 0x19c404a40258cba 0x197633680948c9f 0x2d204ac6750129)) (q (w 0x19e405a466d8cf6 0x31e33e80c6816b 0x792338c6ab03c9 0x1b5c18c41e58d52) (w 0xc6636c83188ceb 0x130a21bc72b086d 0x1e1c2f644c38e8a 0x130e3d084c28bdb))) (q (q (w 0x1dba33cc7810e39 0x1e0405a467b8f02 0x19c63c08670816b 0x1cfa33ec75b0e3d) (w 0x1d6c33646a98eb6 0x31e3ad80c68cdb 0x792355c78b0e35 0x1e2c2f641e58f16)) (q (w 0x1b3638586cc8bdb 0x9235fc70b0d7d 0x1e3432e40258e16 0x199e3c786668cbb) (w 0x1a8a322c78f0c89 0x1e3c33a46a38f1e 0x1b5e3c487128ceb 0x1a1a340c7890d01)))) (q (q (q (w 0x1e2435846878f12 0xc663c483188d63 0x1a325c77b0c95 0x1d3c04a40078e9e) (w 0x10de3a78436812b 0x1a72335c6fd0cd5 0x1bf436a469d8dfa 0x1b6637e86fa8dab)) (q (w 0xffe22f83dd07fd 0x100237dc7cf001d 0x119c201440188ce 0x1bf63da800e8807) (w 0x3a385c7e9001d 0x1ec400747138fb6 0x1c763e9800e8e37 0x3a38fc7bf001d))) (q (q (w 0x1f5c007472b8f5a 0x1d162fe8a1e8e7f 0x10f23a7c3911429 0xb1a3adc8c10542) (w 0x1664108476f93a2 0x59432486ad0e4e 0x2840a483808423 0x194428989788d5b)) (q (w 0x25e23bdc4e5037e 0xbf435647818a22 0x1922177c38705de 0xda17ec3110626) (w 0xf62160c2c1057a 0xd0a356c2f906d6 0xf6452d87878212 0x7b23c4c38706aa))))) (q (q (q (q (w 0x1e2e14e8213049e 0x55233bc3910ced 0x9ea3c6c4cf034e 0x11c4336478f8402) (w 0x28f408c466d80ee 0x1eb6123833c8f43 0x1ec611f81f104ed 0x3ea3dac6a90929)) (q (w 0x10523e9c243047e 0x19e434849d18cf2 0x287e10c832e942b 0x233a51ec0e9138d) (w 0x2532318c6310c42 0x1dc15a4a6790ba 0x12c13b4a9585ce 0x1440d58118952f))) (q (q (w 0x139427689aa9533 0x2a6e2b4854889db 0x91c54ec50f0a81 0x193c36b83fe953f) (w 0x26264c484909543 0xf842924aa38c3a 0x2a9e1a8832e954b 0x14b2554c3510be9)) (q (w 0x8ec3454aab8aba 0x2abe3ac8502955b 0x2ac60d6819f1049 0x10f2559c2010a45) (w 0x1d9c2924ab590f2 0x11cc321872e956f 0x143c2aa85229573 0x98e13183d09577)))) (q (q (q (w 0x2af61dd83bd0c9d 0x151a55fc1fd13d1 0x2582560c3fb0b82 0x3e432446558caa) (w 0x263e0fe898e9587 0xd22562c8c10879 0x1992563c23d01e6 0xac403e82930c86)) (q (w 0x270418e4293856a 0x2b2e02b88ee9593 0xcb21f6c3ed0d29 0x17b43d2432d8456) (w 0x2b3e420843c959b 0x1872568c3df12f1 0x41a569c46308c2 0x13a40834a239446))) (q (q (w 0x12c011827a95ab 0x1174230850695af 0x2b6e3ac850695b3 0x45a56ec34b0661) (w 0xcba56fc03b0072 0x7d4291434b8696 0xf1c1e28a5895c3 0x253647f894c95c7)) (q (w 0x9ea572c5b31589 0x16b44a64ae785ce 0x2ba6485843c929b 0x9e2575c5c10b1d) (w 0x22c22c4ac7958e 0x9ec0ee827895db 0x2b1e563811695df 0x1252578c1a90c9d)))))))) (q (q (q (q (q (q (q (w 0x14c08c4af38476 0x23643ec89aa95eb 0x144c5704af791fa 0x8b410e87b695c3) (w 0x1ca42694af98462 0x20941cf88608e53 0xbac0d483d095f7 0x1f5446b89aa95fb)) (q (w 0x1f9c47089aa95ff 0x168421b87749603 0x1dd62c289aa8b43 0x1522581c2eb1355) (w 0x2c1e2b28b0584b2 0x26aa584c6c114b1 0x2c361dd8b0b877a 0x2c3e39385130c91))) (q (q (w 0x140a588c24d04ed 0x2c320bac17502fe 0xb9439b417f95fa 0x2bfe47c8afe9627) (w 0xcc401982191365 0x1e5a58ac351154e 0xe7c58a4b178d56 0x2c661a88332962b)) (q (w 0x151c12ec2d904b9 0x166c55942d98a9a 0x2c764b189e29637 0x2c7e116839f154d) (w 0x2c6411e81ef04e5 0x1872590c0c9068a 0x8ec4c884911582 0x2c8e4b1831c9583)))) (q (q (q (w 0x182a592c4e90c39 0x166c593c9510f32 0x19645184b299636 0x2cae4b681fd0dc2) (w 0x105a596c68f0ea9 0x1842597c49100de 0x39c53949a7934e 0x1dc435484909663)) (q (w 0xc5418b86449667 0x3f407c8954862b 0xb7423685e4966b 0x289a59bc27b082e) (w 0xd541a0834304b6 0x12c0688118944f 0x1fc3338a589673 0x2cee0aa815902f2))) (q (q (w 0x2cf610f838b065d 0xa9217ac30705e9 0x83c19042a583d6 0xa9616b82a4967f) (w 0x27a41e880170f41 0x11dc22c401781aa 0x2d061b38b3c8f43 0x24fa4afc95f0c15)) (q (w 0x1a24082493f8b02 0x41619e864b02fa 0x27ba5a1c01900fd 0x293c1e849ef8ae6) (w 0x2d1602b8557149f 0x1d5a4abc95704f1 0x184c1984b478cf2 0x1aa43b8461386a2))))) (q (q (q (q (w 0x2d2e0d081129693 0x290a5a6caad0929 0x8744dd4b4f869a 0x2d4e4dd88b096a3) (w 0x2d562498aad0225 0x1b6a5abc0ef1361 0xff45794b5992f2 0x2d76599853c96b7)) (q (w 0x149420a82650a81 0x1cf43b086790cf6 0x6b41e842658e72 0x2d86186896496bf) (w 0x12425b1c1a70a09 0x2d9e3a88b658476 0x143c1324b698a0e 0xfec24b42658aa6))) (q (q (w 0x2aee1028aba96d7 0x14aa5b6c0d3148d 0x180430e4b6f8906 0x180630089aa96e3) (w 0xbf25b9c1af07a1 0x1da438b4b7587ca 0x2de610288b096ef 0x22b22ffc5ff0c01)) (q (w 0x1f2300c8a7093a 0x141a5bdc65d0cca 0x2d2424b49a5934a 0x2df612c83489693) (w 0x14ba5bfc3970695 0x2d5c58c4b818ade 0x2d5e0f7820510de 0x2e0e27484eb145d)))) (q (q (q (w 0x14f42d885c1166d 0x22d428a88550ade 0x6f456b89ab05ca 0x8ec3b486590cf2) (w 0x464458868b0d22 0x2cd401083e50046 0x229445481ad01fa 0x11bc1fe849d0f82)) (q (w 0x914206855708e2 0xd741a246798482 0x222411e87f5116a 0xd1256bc0f3048e) (w 0x35445a886f06a2 0x1054390865f0232 0x6b402b8b350cf2 0x229445480f315ae))) (q (q (w 0x11c41fe849d0f82 0x904122823d0aae 0x184233cc2471112 0x2c640f785230eca) (w 0x273e1b489ce95af 0x22dc2fb85691581 0xd742fa4b378c5e 0x1e5459b849f0fea)) (q (w 0x15a445788b9115a 0x22bc24f88ac966f 0x2e161ae87f50c6e 0x18025c3c637115d) (w 0x18dc45785f50af6 0x1402300c49b170a 0x8ec3ac84970cf2 0x17dc30687910f36)))))) (q (q (q (q (q (w 0xf84132467987fa 0x205c07084910916 0x150433c84c5099e 0x22c41fe850f1666) (w 0x22e43ca88a7106e 0x15ec2be856f1146 0x18bc45b86390c4a 0x17d42a888af0c02)) (q (w 0x140233cc8ad06ba 0x22ca599c6090f26 0xd742fa86790ac6 0x2e161fe84168cf3) (w 0x19e631b84b10cf1 0xd025c4c1a112dd 0x18e44514b8b86b6 0x2e3e372831c971b))) (q (q (w 0x17dc4cfc99f0c19 0x228c45c8795035a 0x18bc45b86390c4a 0x13ec33c87f50c02) (w 0x28b420184229723 0xc9408c81ef0092 0x160c4a44b9387de 0xfac4d8843d03b6)) (q (w 0x1f0445288a907e2 0x1bc20a49b19156 0x22cc2ab83fd0922 0x229c20080570a9a) (w 0x35424583e11362 0x1be3e180c9019a 0x26c6510858502fd 0x25743818b958c3a)))) (q (q (q (w 0x1a2c346868f1322 0x2e4c5bc4b978bee 0x15c45387c3064a 0x1e5c5ca47c38232) (w 0x1b6c4a389910e06 0x17dc0378b970f86 0x1e5426284cd098e 0x6b43128b911172)) (q (w 0x17cc2f888a310de 0x20dc1a0835706a2 0x1f0445288a91716 0x1fd4300862f116e) (w 0x1be27d88ad0cf2 0x187445985c302fd 0x251c4c88b370e06 0x2aa443787c30db6))) (q (q (w 0x15c453857b095a 0x22a40d68b970232 0x1fd430087c1114a 0x17dc30b84fb0cf2) (w 0x22b4274862f116e 0xc94547831e8f87 0x1f0e3e18b8c951f 0x1f0c59bc6251171)) (q (w 0x197c57a89aa8f87 0x12445aa874101fa 0x15042a185150b8a 0x2ac3ba454387fa) (w 0x288430e83bb077a 0x25743d283d10232 0x1dac3b687090cbe 0x2da23b6c5f70ee6))))) (q (q (q (q (w 0x180432f8119081e 0x19e43fa81ad115a 0x16141dd89aa8eeb 0x288430e80fd08e2) (w 0x1e743d484970a0e 0x150c3ba87410eba 0x1e540d685f70eda 0x18e431288a31172)) (q (w 0x22cc50188a707fa 0x1f0c41b835b04ae 0x22dc3e088a51152 0x19e43fa86010c5e) (w 0x1bc11e84fb115a 0x22dc2668b908a87 0x26c4592476d8c5e 0x1d4c4c8870912ba))) (q (q (w 0x1dd62fb87510eba 0x192417e81f303c9 0x2bf406680d5157a 0x1e9458f870910de) (w 0x2c9442a88b10f52 0x165c2c985870b12 0x1f0445288a90b0a 0x79631788b70bee)) (q (w 0x22c42ac8b570a45 0x158c23985e50b62 0x194c459873504b2 0xef42e085c30b16) (w 0x26443b18855164a 0xb7417182eb05ca 0x288439b87910f2e 0x8f43e088a903ca)))) (q (q (q (w 0x11b431788b70bee 0x7bc28e8b5283cb 0x229c13982790af6 0x26ac1758471015a) (w 0x293451083bb077a 0x5fc380870312ba 0x22a43ba850703ca 0x8f430087c1114a)) (q (w 0x19e43fa81ad00de 0x131c2a184cf102e 0x1db431788b71722 0x189445c84fb0f2a) (w 0x11c45b4417f915a 0x2c944c6854483cb 0x79458685c30a2a 0x280c45988a707fa))) (q (q (w 0x5fc41b835b04ae 0x189445c87950bee 0x22a40d68b91098e 0x18bc45b87c1114a) (w 0x22b433c87f50c02 0x1db4037823d09f6 0x324192406f971a 0xfbc516848b03de)) (q (w 0x1be0378b8682ff 0x80c0f983130c89 0x287459341e594b2 0x25e22a1c2050a52) (w 0x164c393458b85fa 0x19e62878b288c03 0x191417e80cd063d 0xbf23b6ca590c9e))))))) (q (q (q (q (q (q (w 0xc9418e877581aa 0xc923e0c9430f2b 0x34c0cf87c394ae 0x13ac27189aa902f) (w 0x22965b3850090ab 0x2dca453c95d0e71 0x15742fa48a985d6 0x22c62b185f4915b)) (q (w 0xed4459c1af1355 0xf6245bc3d1076e 0xee459b498d831e 0x295e26387269363) (w 0x2bd6306860b0892 0x131c58fc5fb0c19 0xf84262848a966f 0x2d562bb85f496a7))) (q (q (w 0xdc436ec4b10db9 0x298610f8a6096af 0x17ec0de88a70c19 0x2da62638610914f) (w 0x122a5b9c95d0d6d 0x17a43054b7981c2 0x2e2e18a833c970f 0x29625c8c39f12e5)) (q (w 0x1c243a04b93862a 0x1bc4d88888972b 0xcf42f5854080df 0x1d0439e86ed0cf6) (w 0x3fc25083fd092a 0x1be0378b8c9363 0x2e36121823f12a9 0x2e5e26384cd0d45)))) (q (q (q (w 0x26aa5c2c5531709 0x27ec19e4b998b86 0x26ac2cf82ec93f7 0x183430885f90bf6) (w 0x182a5cdc65d0d9e 0xbb45cec5f90b2e 0x2e6c26384cd037e 0xedc329865d0d9e)) (q (w 0xff424846cf876a 0x2b405485069737 0x1ce2ad80728153 0x282056c5b11369) (w 0xbec5204b9f836e 0x2e7e0e38b9e9743 0x19225d1c2050a51 0x17ac2924ba583f6))) (q (q (w 0x33c18f4ba7863a 0x83c17e86451753 0x1ac43274bab83f6 0x2cc0c0864e8d63) (w 0x2eb616785090a06 0x4d25d7c06f1169 0x15225d8c139030a 0xd644f54bb38ba2)) (q (w 0x59438683e693d7 0x2ed627184068e1b 0x82c2cd8b870639 0x132c2688600970f) (w 0xc4450c86490c16 0xc7406780d70bd2 0x132c58f4601864a 0x2ede53489e4963f))))) (q (q (q (q (w 0x2c3a1a3c109068d 0x13942814b0f8a22 0x164c30544c98992 0x3341904bb98bf2) (w 0x20d2190c2050626 0xcba5ddc85303fa 0x128c08c4bbd843a 0x241c4fa4bbf80ae)) (q (w 0x16a648385a893eb 0x13a45ae85e71545 0x17d25aec3fd093a 0xd40074bc18ad6) (w 0x2086410843c9787 0x2f1612b856b0a99 0x267a285c5f70a15 0x5e40814bc7899e))) (q (q (w 0x17dc27784c30932 0x9641a241038476 0x35402681189793 0x61e0c3810a9797) (w 0x232a5e6c1ad177d 0xe3c1cd88b50766 0x2f3e034828c916b 0x26ca5e8c6391189)) (q (w 0x18944674bd38c72 0x23325ebc63917ab 0x2b725ecc6390c5e 0x8ec3874bdb8732) (w 0x2f761c7837e8e1f 0x1c2a5efc38d0661 0x1ba5f0c215044a 0x89c4dd4be38bfa)))) (q (q (q (w 0x2f9e114828c97cb 0xa2a5f4cac11191 0x1dc2145c2850056 0x179c2a087b58f6a) (w 0x14243c9861097d7 0x2fbe244852e97db 0x182a5f8c0ef001d 0x69c5f64be397c6)) (q (w 0x82c1914bed899e 0x3fc5a4853c97e7 0xe345f14bf587fa 0x209c074871297c7) (w 0x2fde2fb861c81d3 0x25225fcc4e90921 0x1aea5fdc3e307ca 0x2ee457a4bfd873e))) (q (q (w 0x154c2878a5c97ff 0xa6014849694bb 0x26ac600c4710a0d 0x11c40d785089807) (w 0x2a762a98a9c980b 0x1002603c2530681 0x15842a64401808e 0x302605e84588ac3)) (q (w 0x271a605c4e90925 0x95c2b04c0d81d6 0x85c11489c68ac3 0x304624e8916981f) (w 0x2fc22c815d0295 0xaec15b82bd06fe 0x21604280350056 0xade28785530a45)))))) (q (q (q (q (q (w 0x10f215dc0110e15 0x2d3408942bd921e 0x26c25a6c3fd0942 0x83c29249b18aae) (w 0x258c3084c1387ca 0x1540278954982b 0x30662c88610982f 0x1c2a4d8c2471361)) (q (w 0x127c5a54c1b8432 0x2c0ea4b4b81fe 0x75600a867e8017 0x6ac20b8a15022d) (w 0x1d7c2924a1588e2 0x1440258b92983b 0x307e0f580449727 0xe440b880890e15))) (q (q (w 0x2a2e10d8a8a9843 0x10f2201c0470805 0x18dc5e84c23920e 0x299e2da8a6697a3) (w 0x29421f6c5af07d9 0xd6c5e04c2586b6 0x2a2e2d58a8a9783 0x2f925d0c5b71741)) (q (w 0x2e40054be58af2 0x19b60d2866c8017 0x1c32580c90d1601 0x1184276470d87b6) (w 0x13c623084f089db 0x2e3259ac03b1669 0x118442a4b8d807a 0x2e0e2308b8290ab)))) (q (q (q (w 0x2fea5fac4a117e9 0x128c50a4bfb87b6 0x2e4e01c8b92942b 0x2eb2595c30d1655) (w 0x11843bd4bad95b2 0x28560298a148ef7 0x163a3bdcad10ef5 0x309e15085a70b96)) (q (w 0x30a62db85a715d1 0x195a3c7c5590f1d 0x1a9c0d946578426 0x16bc2d18ae88367) (w 0x80c0f986488d4f 0x30b606f8bde9857 0xc9418e877517fd 0x26aa617c94312ba))) (q (q (w 0x28843068599098e 0x1842618c5f71772 0x30d62cc8c33899a 0x24b461bc3b91131) (w 0x19cc34481069873 0x1a261028210820f 0x1aac5928b850e49 0x141c3a887551322)) (q (w 0x164c4d5805308e2 0xdf25c2c49d09d2 0x7a438f458d8b1a 0x30f62d1852c9877) (w 0x1df261fc6391139 0x14408b4c41812a 0xb5430e4c438356 0x311604482ca85ab))))) (q (q (q (q (w 0x2752623c59f0e4d 0x2792624c59b0402 0xc94625c9470f2e 0x313e17e8af4989b) (w 0x2af4628c0d705f9 0xf44192831d05d6 0x257450c831e98a7 0x1545374c559286)) (q (w 0x3166312892c98af 0x24dc62dc62b1241 0x34c0cf89e898bb 0x8cc015842698bf) (w 0x20141dd8c3098c3 0x1fe43d587fd101a 0x66c0d781ad0f2e 0x318e19289e9128e))) (q (q (w 0x2e42632c5bb0879 0x16dc3b74c678432 0x16ac632476f858e 0x86c2dd874698cb) (w 0x31a61c88a828e8f 0x1162635c4d50a19 0x94432b4c6d89b6 0x31be3b185228caf)) (q (w 0x28da4c1c9830225 0x1b844a389510f2e 0x31c60be8112946f 0x265a639c9dd0801) (w 0xee44874997842e 0xd6c63ac6251126 0x151a63cc28518ef 0x151a63dc46b08ce)))) (q (q (q (w 0x2c9c55d4c7d8ac6 0xc5c07b833c964f 0x31fe1b1832e81ef 0xa12640c639120d) (w 0x7f41584c8386b6 0x133c4d34c8585ca 0x18bc4834c87834e 0x322e2b3854e9913)) (q (w 0x253a4a9c9530a45 0xba452c4c8d8dca 0x31e2647c6a305c2 0x23042b989070bbe) (w 0x10ec21c85bf1902 0x324611486fa98f3 0x32242df8c79042e 0x324263cc43b0872))) (q (q (w 0xb42974c8983ce 0xee4449824f0df6 0x15f42ef8c89051a 0x18142df8625121e) (w 0x230463b843b0872 0x18bc485402d8c72 0xb663c802d18ef 0x241a63cc2e91355)) (q (w 0xcf2016c841005a 0x187c4874c898182 0x11a6234846b0bee 0x143c3cb830d0bd9) (w 0x1bea2f6c5f71442 0xd6c641828b0426 0x1bec2f688928df7 0x18944878c8b1206))))))))) (q (q (q (q (q (q (q (q (w 0x22aa2f6c2fb0afa 0x243c5a086fb8766 0x22ae31c88c10c4a 0x23dc5018a5d11c9) (w 0x95c1ad89031923 0x1da411e83b91126 0x21e42f68a210f22 0x18e448788c11156)) (q (w 0x30a447f89070c4a 0x210401685b10b6a 0xe2c37d402d8b22 0x20840d38c528bdb) (w 0x8144a78baf0722 0x18e446085ed10f2 0x28843ce87090dca 0x1f3422d843b0872))) (q (q (w 0x17dc59346fb91a6 0x1bec31b88fa9157 0x2c9e312890e8df7 0x1bee61485910df6) (w 0x2a9a649c8ab164d 0x224a3e7c7cf12b2 0x21e43e78c958772 0x2c9c31c88c11926)) (q (w 0x324e1028276964f 0x240a593c591164d 0x30a437d8b2718fa 0xb4233846b0b6a) (w 0x180c187897888cf 0x119c31785be8df7 0x119e21d84390a32 0xc44189801912a9)))) (q (q (q (w 0xc7419283bd035e 0x1c2437283bb07a2 0x7f451089d50f3a 0x234c3e6845b10f2) (w 0x2e54248495585ca 0xff42748b5f164f 0x277447b87ff11ca 0xd44554849b1346)) (q (w 0x189447d890f12aa 0x18e446082e50c6e 0x31ec481885d08d2 0x18e446049558ade) (w 0x189448783b9172b 0x1a9c4aa8c7d9126 0x119c47f894d0b62 0x241c01685910876))) (q (q (w 0x13a44c68502805b 0x25360768bda88cf 0x31124aacc130cfd 0xff423a498d8442) (w 0x31160d7865297b7 0x2d7a4b8c0ed12e1 0x8b45394c9785ca 0x32661c78330845b)) (q (w 0xc9264dc34f0661 0xd3c1994c9d83fa 0x322e12b8c8a993f 0x167c26387591805) (w 0xeec1de87070b2e 0x6b45af8737133e 0x126c25888e50ffe 0x1f3422d85f51406))))) (q (q (q (q (w 0x23dc27485f711a6 0x32861ad8c949807 0x18dc47d82dd1806 0xbec42e8625121e) (w 0x2304317890b0bca 0x1194016856f0c72 0x1682601c90708d6 0x267c2248585098e)) (q (w 0x155c0d6873716ba 0x23dc47287ff09d2 0x17d424d89dd0962 0x240c28c88d308b6) (w 0x18dc47d82dd18f6 0x189448785f71182 0xa9c420862f1216 0x27c31c8c030616))) (q (q (w 0x11ac483856f0bca 0x328e04d802d08ca 0x133459285c30b41 0x257430688f7098e) (w 0x1cdc37f87011322 0x224c1ae87ff16be 0x1464469845b0772 0x23ec16e8c7b1206)) (q (w 0x243c2fb88c10c6e 0xa9c317890b0c4a 0x27c31c8c030616 0x11ac483856f0bca) (w 0x328c04d802d08ca 0x241c2f687ce8137 0x1894594890f10ba 0x15542878469120e)))) (q (q (q (w 0x26c47f88411206 0xc2e35c8906813f 0x1ffc02b895716bd 0xb7431b88fb1346) (w 0x158c2a785e5047a 0xc2c4728559013e 0x23fc016846508d6 0x27e48388410136)) (q (w 0x2af45c28a370f29 0xef417584c7099a 0x6b4527899f0776 0x234c3e6845b00ae) (w 0x12742748559040a 0x131c2668b0a8617 0x153e46987cd08b6 0xbac2a783cf133d))) (q (q (w 0x3cc24b45ed89d2 0x1e44099823b0f9f 0x66c4108c3101c2 0x10e40c781af034e) (w 0x234c3e6845b0876 0x1542a7443989d2 0x17b421c8a4f133e 0xff45ae85c30b8a)) (q (w 0x12c42fa85631206 0x13a424e830b0ffe 0x23fc102855911ee 0x243c31b88fb0136) (w 0x2392185c9070c4a 0x21e4483830b0d72 0x31d44208469013e 0x27e4838c77120e)))))) (q (q (q (q (q (w 0x240c1a0823d1921 0x1e4444987691916 0x242c48789e50772 0xbec317862510ba) (w 0x11ac04f857d0bca 0x23fc483802d08ca 0x27e4838b950136 0x116c1028c2f1339)) (q (w 0x26c47f88d30f9a 0x243c317890b0bee 0x17c42f282dd0c4a 0xb4232846b013e) (w 0x241c31b88fb035a 0x3252016cc811182 0x2304016887906a2 0x27c312890f1902))) (q (q (w 0x3284460402d920e 0x27c312890f1902 0xb4420409b920e 0xd7463e402d8136) (w 0x241c04f802d0ffe 0x39c1b48992805b 0x27e358824c8137 0x52a126cc510649)) (q (w 0x70c1ec414b829e 0x295221cc3550617 0x1a0c06d443b86c2 0x854007445b8c96) (w 0xd4c1a044658666 0x11ae328871488d3 0x17d22a7c0ff15e5 0x16d430a45ed86b6)))) (q (q (q (w 0x192e49a88670be3 0x1a0e41684db15d1 0x110628184410a0d 0x1ac641584dd1269) (w 0xf4238ac3431139 0x196413b47cd9592 0x7660ec831c8fff 0x308a410c35b1405)) (q (w 0xb421e484189b2 0x3ac1fb848a887b 0x1154019817090bb 0x1c2a161c08b0586) (w 0xb40e444558436 0x28601680a08393 0x25ea3a7c02d0e9d 0xb417b4879805a))) (q (q (w 0xbc601682f085ef 0x1e2239dc02d0e75 0xb41774789805a 0x224e0168a5a85df) (w 0x289a17ac02d05e9 0xb45cf48c1805a 0x1dbe016876e91a7 0xbca472c02d18c9)) (q (w 0xfd421e402d805a 0x122a47bc48b05e7 0x263c41848fb89b6 0x1b944b646df8dbe) (w 0x240e317893891ff 0x299a483c17d022d 0x1694572490b8b4a 0x197c0798116921f))))) (q (q (q (q (w 0x25ee5d28bfe92af 0x16ee2dd85ab1845 0xc724c7c2590681 0x136c42e4993946e) (w 0x308c513c9c710bb 0x219c52dcc691472 0x61405b81d694cf 0x14ba05bc16b02de)) (q (w 0x159c2a6416b85e6 0x23fe47f879c8acf 0x2eba0dcc1b90e9d 0x2b961ca8ac98766) (w 0x4e2585c35d1341 0x4240504b858382 0x29141a0834304b6 0x2e7e02d8138972b))) (q (q (w 0x1cea144c24f0511 0x9642a64c03948a 0x6e61c881b898a3 0x2de22ddc5bb0a61) (w 0xd646014c6589ba 0x31d606e89c69807 0x31de2d785a31845 0x16dc63dc5a71845)) (q (w 0x6ec0504c7d90ce 0x8bc29841bb8396 0x263c4e34c8187f2 0x29a6534860a9917) (w 0x27a648c033138d 0x8ac007409f807a 0xcc4648832e992b 0x158c5544c9193a6)))) (q (q (q (w 0x85411289c69943 0x329609783429947 0x282653c25b0691 0x2afa653cca7142e) (w 0x2f244e34abf85ca 0x13c17e4bc981ba 0x2a1c4b68abd009f 0x1e740d786e50d7e)) (q (w 0xb942fb860d133e 0x166c2f58992950f 0x4945be4ca99652 0x5c2655c2590682) (w 0x329c04184818902 0x2752041c7e1194a 0x14c401b859100ea 0x15646544ca587f2))) (q (q (w 0xc42404ca783fa 0x7f46538929194a 0x2242404ca585ca 0x4840918ca510ce) (w 0x17dc65589c70106 0x20e25788ef1592 0x1374240c9f50c29 0x24dc0418935194b)) (q (w 0x20e44188cb1096 0x20c094811d1791 0x4762fb8bc68107 0x141c17e84711579) (w 0x35c4a1875912da 0xf444f487010e0e 0x4a60d382e503fa 0x2f2650388410c95))))))) (q (q (q (q (q (q (w 0x4a2656c867126a 0x13a43ef88dd120a 0x4a46568ac88253 0x69c25788ef023a) (w 0x212c24d80831056 0x245c27488831196 0x13ca041c921126e 0x26443cb8bf7173a)) (q (w 0xbf418e86db128e 0x6bc329864f0efe 0xb941dd83d1077a 0x2e74627477f83fa) (w 0x250c4ae896d189f 0x17dc008877f0e02 0x32ac49a8867138e 0x241429a83950722))) (q (q (w 0x220c56487df11ba 0x2b22655c91709d2 0x23bc09488670726 0x69c08e84af126a) (w 0x13a40418cab1056 0x232c49b884b122e 0x20e24d88831242 0x1872090c1210685)) (q (w 0x472094c2d50e4a 0x12c40414cab834e 0x159e12b85668107 0x20e04184af0802) (w 0x271a657c7650a51 0x24a4658c21d0462 0xd3c6168ac89967 0x20c25888cb126e)))) (q (q (q (w 0x32de07189c6996b 0x1d44387c70f0685 0x13a445a893512de 0x126c0738331122e) (w 0x20ac0d38937069e 0x12c449088cb196a 0x328c19940838106 0x32e602d800e996b)) (q (w 0x4a2485c90b0c29 0x13340944cbb8b0a 0xb544d54cbd898e 0x936126831c997f) (w 0x2fe61ee8bf911a9 0x11ca550c45f1541 0x30ac12647358e6a 0x64c0d1864e9983))) (q (q (w 0x330e1758abc8327 0x3002487c90f0c29 0x5f42494cc5834a 0xebc5848296998f) (w 0x1bbc4bc837b0a22 0x332617283d09613 0x13a45e3c1a7178d 0x26ca666c5f71997)) (q (w 0x112667c21d0462 0x1161a4837d05ae 0x7ae1a481eb06f9 0xf42668c2d706f9) (w 0xe942f84cd385d2 0xfc24b43a589ba 0xff440e4cd58076 0x7ac0224cd79052))))) (q (q (q (q (w 0x7ae2d68614808b 0x9ea459c8b31991 0x26ac10282eb0152 0x33665fb85c30b42) (w 0x14040bb80b10361 0x307a058c2d50a06 0xdf41a081b185ae 0x307e258891685af)) (q (w 0x12c4652c3951949 0x12c44154cdb9592 0x219c1c98cac99bb 0xf4266fc605195b) (w 0x13a40d382e5164e 0x2c9c66f8ac8964f 0x24bc477891707fa 0x337425884af0936))) (q (q (w 0x212a593c08319b6 0x24da593cb270962 0x2c9e5938cdb8962 0xbc43b782a11845) (w 0x59c0b8814909b6 0x31a41c889c70112 0x15452742f18fc2 0x133426389ab035e)) (q (w 0xb940fe8a87077a 0x4bc09282f110ce 0x1f7c46e89050936 0x2d742e285c309d2) (w 0x24bc48b884b0aae 0x297c13a412581c2 0xd04079823d092e 0x219c17281fd0686)))) (q (q (q (w 0x126c092812105e2 0xff4274884b0aae 0x486070892f122e 0x25b413d804f15e9) (w 0x1ce437286bf12ba 0xb9424881fd0e82 0x2b22027c4e90bee 0x13a4655882b0242)) (q (w 0x126c49a88ef122e 0x11bc2804121895e 0x66c0d787591356 0x276c4cf88a70f36) (w 0x482092c5f709d2 0x20c5938cdb0962 0x48425888828243 0x4be5ac894e8243))) (q (q (w 0x48609084b11241 0x48452fc4b11195 0x39c45a8c9a8243 0x2c9e1c68ac8950f) (w 0x33740d38b6712dd 0x39c1fe8c9b164e 0x24bc49a84af11de 0x126c543891709d2)) (q (w 0x248425881210106 0x12c449b8a5f0962 0x297e1ac83428243 0x170c4d581af1801) (w 0x3006051873a950f 0x2c92090ca5f0241 0xeec4d585ff0b86 0xef42648cc50882)))))) (q (q (q (q (q (w 0x13a42ffc23b0ea2 0x13a41fe8491034e 0x262627483fd1312 0x13a41fe85ff092d) (w 0x125c4c387a5034e 0x2a1a2ffc3fd09d2 0xeec22484c7077a 0x24d451089db17ee)) (q (w 0x2ebc2ff882b194a 0x25743a887a50766 0x125c39c823b130e 0xff4274812101e6) (w 0x24bc25788ef183e 0x126c48288dd0fbe 0x230a041c8cb0106 0x39c65a412189d2))) (q (q (w 0x85411289b2950f 0x1914357824a842b 0x12c40418920844b 0x92e06084948107) (w 0x171a041c083126d 0x1052357c6a30eee 0x12c40414b7796ee 0x307e175864e8107)) (q (w 0xc44189803903a9 0x7f44b6827b064a 0x110439341d585ca 0x336e0598506996b) (w 0x32b266ec1af07a2 0x280266fc6051992 0xf841f789291436 0x140c47784c50916)))) (q (q (q (w 0x1f7c46e89051312 0x1a52500c1a709d2 0x1c322d4c3ef0b52 0x33c06b8311088a) (w 0x2aec192831d0a4a 0x16a44948a1b0a1e 0x1f7c5008c1111de 0x24a2500c9171106)) (q (w 0x155c2aa88ef0b52 0x15c44da45a99402 0x262624e89889403 0x250c3b087590b51) (w 0x69c66f87010e0e 0x20c2d4cca51056 0x1682670c34f1096 0x182c26684c71166))) (q (q (w 0xef41dd85f713b6 0x338e00c8a0a9167 0x1262670cce10c7d 0x1afc29bc1d50a6e) (w 0x1e443ce823b0dca 0x339e4f288b299cb 0x170c178886719ca 0x1f7c46e890517ee)) (q (w 0x20ac44184e91096 0x23bc1fe849899cb 0x1554292449987de 0x12644948a1b0a1e) (w 0x276c262848b07c2 0x1e9c3b0895d0d52 0x219a24cc4e90f46 0x8ec4a18a4d0a6e))))) (q (q (q (q (w 0x1bfc380870305e2 0x212c46e882b19ca 0xbc62748bf71106 0x2afc43383931505) (w 0x79229bc8830192 0xf44192831f05d6 0x1c2437283bb077a 0x14dc49a850b0f3a)) (q (w 0x79641589c7034e 0x338406480e101ca 0x212c3ef88dd120a 0x232c564834f1106) (w 0x33861c7832e8a6f 0x33961f785ad0d29 0x14dc4258c990b51 0x126417845a98106))) (q (q (w 0x212c086813301e6 0x2fdc39681d485e3 0x8ec4c88943149a 0x332437f87010e06) (w 0x1f8446e874f10ce 0x1d3a24cc14f09d2 0x2804494472d8fc2 0x28844f28ce98b22)) (q (w 0x219c664870112ba 0x126460888ef0e5a 0x53c178818f0382 0x220c4258917021a) (w 0x7bc4e68a1a85e3 0x1e7438486e518a6 0x69c4c4850b11de 0x241444182f11056)))) (q (q (q (w 0x245c42587df11ba 0x17dc274899e85e3 0x15c420e4499899e 0x155458d472d87de) (w 0x1cb44948c538a1e 0x1d8c3ac850508da 0x1842675c7970f36 0x23bc67589e519d2)) (q (w 0x69c26784991822 0x30b41c5882b10ce 0x16a449a82f10662 0x100c425891709d2) (w 0xbc629b85350106 0x1f7c42581e51105 0x384072890511ba 0x2b2417880c901ce))) (q (q (w 0x110449d89aa83cb 0x12662678c5485e3 0xf420f2c1e51195 0x64e1dd81931986) (w 0x14de66083131751 0x79449045a98326 0xfb42d1843c83cb 0x16a2660ca011753)) (q (w 0x1c243ee88db1202 0x23542d44cc38dca 0x1b9438488f50fa2 0x33ae3ce850a99d3) (w 0x208a437c3b310dd 0x330c6754ce999d2 0x313c18e4cc39262 0x1dfc380894312ba)))))))) (q (q (q (q (q (q (q (w 0xc92627c1fd0bee 0x437286cd19c6 0x1e745ce8ce699c7 0x6bc52c86c119c6) (w 0x338e0fe82e51992 0x7542e085511609 0x26444a18a4d0c3a 0x338c37f87010e06)) (q (w 0xeec6278011138e 0x1f7c46e8905077a 0x308a627c5f7125e 0x299a673c391140e) (w 0x24d448b84e9189e 0x20c0868379194a 0x313e4418ac9029e 0x2af418880771415))) (q (q (w 0xb940fe896d0776 0x32b436189431392 0x1f7c46e89050a6e 0x1c044a1860506f2) (w 0x329644181a719be 0x16a638486e50b51 0x337e2858cad8f3a 0x337c49a8ca51591)) (q (w 0x24144418c4f1056 0x79442587df11ba 0xcc445a863e83cb 0x232c0f2834f01ce) (w 0x18fe5d489b483cb 0x24825d4c2310e7d 0x11f421241e583ca 0x329631781e4989f)))) (q (q (q (w 0xa6c0158b850141 0x22408482c70596 0x31a41c8871d0686 0x329c411885f01c2) (w 0x244c47385f719be 0x246447a87d111aa 0x13140dc471d948a 0x1714027812510c6)) (q (w 0x12745ae83fd0b86 0x23f43ec88d911d6 0x13e070892b124e 0x1d3a0dcc1c1017d) (w 0xff45a44b859972 0x216c5a4ca5d093a 0x25544784cb990ca 0xc4418988df0fc6))) (q (q (w 0x25b41928b870bd6 0x1adc4a1876112ba 0x3cc65c82e504ea 0x4341a08343047a) (w 0x255610284e906ba 0x31a43a78b8512d5 0x15440a7804f12aa 0x13e1ae8a451342)) (q (w 0x1f6446c8cdf104d 0xb5a4aac92b11fa 0x336455d496b8756 0x1d843a887a5077a) (w 0x1ce411d89870d7e 0x131c26684910e82 0x2d742e185c5024a 0x206c40e8cd7093a))))) (q (q (q (q (w 0x20b441487af103e 0x234466f4abb89d2 0x2d2447887cb11c6 0xd041a1823d01e6) (w 0x25ac1538abb1986 0x1c74274804f12aa 0x13e1ae89a10aa2 0x13c38ec3b300dd)) (q (w 0x2e1404481b8809f 0x1eec63489c30e9e 0x21445e3881310de 0x17dc274849d1652) (w 0x21ec43f88750a1e 0x15440278881110a 0xbf2027c35d1342 0x1ce43b087851826))) (q (q (w 0x131c26687270922 0xff42e185c5024a 0x13a4287849d16ba 0x2124423883d0bee) (w 0x1ecc419884d1086 0x1764027883f1076 0x15bc35c85e30bc2 0x26842a88ca50ac6)) (q (w 0x13e0f2835d0106 0x7940dcc60517b1 0x2e1409c45d9809e 0xd743a78c690382) (w 0x178e59488568bc3 0x3842f0486f919a 0x6940ca86f88bc3 0xde42f08819023a)))) (q (q (q (w 0x1f1c3e288bf066e 0x2d742e2849d09d2 0x233435c88bd1186 0x26842b188c90aa2) (w 0x1e4c05846f986ba 0x1c2058c5f713c6 0x122c4d583e108e2 0x2c426284c7099a)) (q (w 0x2b3424e84e90786 0x17dc086814f01c2 0x2d943c840b1861e 0x228c05888190cde) (w 0x170c2e2886f0df2 0x13a424e8b5d07fa 0x231c45e850f1186 0x158c2b786b91192))) (q (q (w 0x23342fb89a10aa2 0x1f1441c88710bb2 0x20c02788bf1176 0x2a9a027c1e506ba) (w 0x79c1a040b195f2 0x122c01a800f0bb3 0x291407386130666 0x20c02786f986ba)) (q (w 0x19e442f479383ca 0x246442189151226 0xff424e849092d7 0x2b3649388eb1577) (w 0x1c761ae8c2d0e39 0x25ae48c85f712d5 0x2be6079823d1691 0x23c45c2c6c70682)))))) (q (q (q (q (q (w 0x30b627489311256 0x69c11d875112dd 0x23ac4138acd093a 0x20a433c8810959b) (w 0x19e442d4cb9901e 0x2f1c24e883d11da 0x30b42fb8acd1972 0xd744b584e90e3a)) (q (w 0x19e238ecaa90aa2 0x2f6446488c70bee 0x256438e88571072 0x15bc2bd80e70666) (w 0x29142a887931942 0xd74041804f1552 0x179c4a9404f83ca 0xc3c097471d8bd2))) (q (q (w 0x1f5c2f088af025f 0x143c43e82050bee 0x162e2c586da8f27 0x18045dc85990e4e) (w 0x1e7415b8c13163e 0x1e4c41285a90ece 0x814654850f10c2 0x20c2fa856f123a)) (q (w 0x235c47c81e506ba 0x21f446285f70faa 0x21142ab8ca51246 0x13c48f88e9009e) (w 0x7941ae808314fe 0xf4405281b28f27 0x1e741de83bb0e12 0xb944f2859b13aa)))) (q (q (q (w 0x22c43c940a58bee 0x6ce0f2835d0106 0x143c594895b10c1 0x154448f856f123a) (w 0x17dc0d98aa91942 0x21143eb8ca51246 0x20c0f2835d009e 0x25fa0d9c573009f)) (q (w 0xd6451589ef148a 0x6ce494804f0366 0x30442ff80f314bd 0x1f7c49788ef1056) (w 0x30720f2c90511ba 0xff4274820b16ca 0x219c2878c110aa6 0xe9449788ef122e))) (q (q (w 0x220c0418c6507c2 0x79448b41b38366 0x271a0d9c04f0366 0x276409a81e581ca) (w 0x313a1d2c06b06b2 0x291460380a10afe 0x1ac20183a50212 0x20c02783590366)) (q (w 0x11b42bf84248367 0xfbc2bc8422874b 0xd641a0442580d6 0x13c0d985ff84ae) (w 0x32ac44241b39196 0x301c05047939026 0x4243f083590382 0x19439d48af94be))))) (q (q (q (q (w 0x1f841ac88af0272 0x1ac1d248af81c2 0x12743ac88ef0a0a 0x142c2678cab0f36) (w 0x13a4457882b034e 0x294449a8403122e 0x6cc02783590106 0xd6436e89211196)) (q (w 0x19843a841b3809e 0x19861ac86dc874b 0x24f2457c57d13d9 0x39c09a83330086) (w 0x104073846492a7 0x11961ac895300be 0x13e041804f0366 0x125a097c5fd025d))) (q (q (w 0xc4c33f41b382fa 0x13c49b49538622 0x1784653886a93ab 0x253c18e88b90bd2) (w 0x15bc49682050fd2 0x1786443835d1342 0x164c24b8c5710a9 0x28dc11d867d0b32)) (q (w 0x1f9c2f086db0dc6 0x4d4079855111c2 0x1fa45d880a1059a 0x127407081390382) (w 0x26842b7892d040a 0x18bc49c888706ba 0x20c027892507fa 0xb3435c88f2859b)))) (q (q (q (w 0x1aba166c04f06ba 0x14f45dc82e30b32 0x1e5c13d8a37037a 0x81411d87690cb2) (w 0x1b6c37089470a1e 0x24e42b785e1125a 0x23cc24e83fd0c5e 0x2494467890d11c2)) (q (w 0xb3402489a10aa2 0x24cc041835d1236 0x13c427888713aa 0x27541ae808314fe) (w 0x18045798790859b 0x19f657986da8bc3 0x81409a80f30bc2 0x16646098b3a826b))) (q (q (w 0x1b8451b865b12a2 0xc9417582e30dc6 0x1abe10289e9157e 0x16642c98855092d) (w 0x178436d8a370476 0x4cc17582e301e6 0x4d4024800b149e 0x81426786af0192)) (q (w 0x18bc49689390a1e 0x246c24e83fd0ade 0x243447087e711e6 0xd744d085510106) (w 0x20bc49281a71266 0xb3435c804f119e 0x221c4ea835d109e 0xd744d08563009e))))))) (q (q (q (q (q (q (w 0x2e5c52c400b93aa 0x1e5c5f1882e826b 0x148c56b8763099e 0x24cc435850f0b36) (w 0x24b449c88b112b2 0x268404d86f90aa2 0xccc19881ef126e 0x20c005834f01ce)) (q (w 0x2e02789250fd2 0x2c1ac86dd13a9 0x20e66783348017 0xb361dc83b31111) (w 0x8c6118821d0df9 0x972057c0af19b5 0x9762a6854703ce 0x24bc2f0c55711dd))) (q (q (w 0x11ae23583fe8d5f 0x12c437cc3b91139 0x1bf625888cb0016 0x2972444c19b1889) (w 0x8ac19a49d5848e 0x27be658833493db 0x27e2566c22b138d 0x91c54949f98432)) (q (w 0x37c1b48bde9527 0xcb6071832c81bf 0x18321f9c3f30a65 0x23fe466885711fe) (w 0x2b32594c00b0df1 0x219c566cb9118ce 0x2e462ba89b49677 0xc925cbc62f1651)))) (q (q (q (w 0x2eec4b68ce312a6 0x224444687bd10a6 0x2eee2c182f292a7 0x1e5c6188b9d1165) (w 0x254c6648947035e 0x224444687bd10a6 0x2174150843c835f 0x31a41c8800f06fa)) (q (w 0x223a5efc7bf12a7 0x22643928a010aae 0x279426684c70b22 0x7545ce860d0c16) (w 0x250c4ae8a4d17ee 0x1bfc38087031322 0x13a45ef8853035e 0x223444f88950bee))) (q (q (w 0xecc1de83bb059a 0x2c086814f0772 0x20520d7cb970dfa 0x2234448889f19be) (w 0x2c0d783b90f7a 0x37c16641af972e 0x2ca400583b910da 0x262444a4bdf835e)) (q (w 0x22b4500889b111e 0x18444f285911132 0xb941e8870112ba 0xb34198838b10a6) (w 0x39c1b481a7099e 0x224444f886d102a 0x2f7c1dc87bd111a 0x2ca437e800b035e))))) (q (q (q (q (w 0xee441a41af972e 0x6be00581af115b 0x2e5e31789899196 0x1da44bc86191525) (w 0x23fa30cc5550a1e 0x14ac26288ff8b62 0x2bac5ae4a938916 0x22f42d182a30aae)) (q (w 0xfe41f782f3001e 0x17dc3e3856f1526 0x2f7e46188c9119a 0x1e444a986011031) (w 0x143c30c886f0db6 0x22ec45f82050aaa 0xc342fb87c70f8a 0x18661df88a3119a))) (q (q (w 0x206429584cf11fd 0x2f7c2b780e1090e 0xefc4518619118e 0x222c18688c90bee) (w 0x1a4a243c8cd0016 0x133c40c46198192 0x186646680e10c32 0x2e5c4c486fd090d)) (q (w 0x178a243c1af1072 0x154446389590a1e 0x1f1c19989a30136 0x21c41b480e7119a) (w 0x262441c88c9090e 0x6bc5cb88cd0bee 0x28940f38aaa890f 0xbcc1fc800f0b46)))) (q (q (q (w 0x178e3e3855d1526 0x2332349c6db16c1 0x25e42888cbd03b2 0x231c10286931322) (w 0x22ec46184e90bc6 0x233418685350bee 0x22c41b488710c32 0x2e5c243800b1116)) (q (w 0x1bf40d788391312 0x121e1dc8896835f 0x6be0d788c50016 0x178e17e81f70639) (w 0x153230cc2170e3d 0x8a430c425184a2 0x7dc104867e8c33 0x1bf606181448d27))) (q (q (w 0x932437c1f70c89 0x23fe52c864f1756 0x25665928cbb1441 0x26265948b57035d) (w 0x268a543c365150d 0x73a543ca870afa 0x26dc36e4a939896 0x1b764c481af1196)) (q (w 0x307a4c4c5350805 0x1c2437283d10a6e 0x16cc2d282bc936f 0x1b7449b45a58c2a) (w 0x9462b582508b67 0x16922d9c62f0b65 0x28b21d1c3a309ba 0xb8c58045a5930a)))))) (q (q (q (q (q (w 0x73c2cd8c149653 0x2eae64788b6972f 0x14b2594c2eb1651 0x38c60d4bdf8aea) (w 0x22e41c58331065e 0xfe438540e3875a 0x31a42c8856f0a56 0x30ac06087ac97c7)) (q (w 0x2f8c49647ad861a 0x305659488b697c7 0x5cc60dc7e912a5 0x228446789370962) (w 0x307636e886b0016 0xb944a38703116d 0x167c5ab884f12da 0x1f9c30686110bf6))) (q (q (w 0x2e74186890d11c2 0x2eae1db8baa983f 0x24b4427837116a9 0x250c5aac1cf12da) (w 0x13342638bab0e02 0x23843f38b9d183e 0x307e18684b1121a 0x243447087e71829)) (q (w 0x16645f14c15876e 0x24b4555893297c7 0x29945b081ef0f5a 0x1c04373894318aa) (w 0x1f9c3938c150dfe 0x51a3d6c90d11c2 0x56460ac157019e 0x1a6c29b86e30cb6)))) (q (q (q (w 0xed417586730c9e 0x30b60d383b707a2 0x5ec34cc699028d 0x55c29b80cf0a0a) (w 0x1a7c4a18c550eb2 0x69c61687010e0e 0x110c2258be3105e 0x16445ab884f0f5a)) (q (w 0x184445c85f90bf6 0x23843f389e30c1a 0x228460f886b121a 0x3074417417b919e) (w 0x249460f817b099e 0x24e400588a1119e 0x5ee2d986dd126e 0x26da3d6c4b11835))) (q (q (w 0x22e43d6882f034e 0x2d541da83ad10d6 0x5ec3ce86e5076e 0x243447087e7061a) (w 0x2d5c42784b1124a 0x1b7445088cf126e 0x2c6c435417b8016 0x27543b5876101c6)) (q (w 0x23cc499892d0a1e 0x22c42a8891b0136 0x221c1b489a314fe 0x12c45ab884f02f6) (w 0x22842d98939126e 0x2c36e87e9119e 0x38e2c287268017 0x320a2d9c5bd0c29))))) (q (q (w 0x17b22dec56b04ae 0x19ec34846dd8b02 0x1d3c18086768ed7 0x28e45d0843c8cef) (w 0x7f42d047ad8722 0x13f405a47e9840a 0x2e742c280810c3a 0x25744ed8af5099a)) (w 0x1c0438287371322 0x2bf417580510dfe 0xc943348abd01aa 0x2062fb81ad0f2a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(5,139653010686105),(11,26598766346968594762637317),(18,130868728892618215167950853),(19,869295345141883030),(20,13023824702788266934294),(22,869292046204256390),(34,8486349053452958892182),(39,9371954901326381654143),(44,9740205152083120300036),(49,12654903335411828588576),(54,756688309946753156),(55,16711630906),(56,257519941175138855090450382916),(57,140203236565190),(64,28135322786097289802099921201561095216909733011462),(65,8449473580253670703168),(66,4219248809499319864733410924830853),(74,14942214005766452543494),(77,1121522213444591750),(79,252563344060155608334577418256),(80,95668115996806),(82,1416267478073605789964056086867844531921027078),(84,12986944728738331500553),(86,127558718398637),(87,12986944728738331762705),(88,9187509976388399964204),(90,128451320029296518781566984),(91,4543804502870635766708869174321300),(99,15827531609519291531283),(111,1121499123700441241),(113,119687751809974494458118210),(116,8412530538214551486492),(123,1396146123604959251),(125,1582191373794443236556237485244420),(129,562192663402419399950313298092191790596114),(130,421964425521693604898524719820097372340228),(131,1744480360882367976155257424183302),(133,10604445847),(142,38388006895683750492110877),(144,864760953953837120),(146,95044101629417819400720238472313508898909781978628102),(147,1540314091594899526),(148,7748194942241065255946335701008450),(149,70125113957525223174881433),(150,3252549),(151,563003833450930212),(154,20771337609745775615846075549136060422),(158,25942680003081725013854013281011702741382419578886),(165,10604470301),(178,14351864145614343290884),(181,128658431582372),(185,1144016568389738551),(186,12986944727638819987479),(189,1144037463540572213),(191,93095811537533775709282357),(195,10403119255),(201,980545229865414659284123492358),(215,9371954901325375021183),(216,126455314186407),(217,12617996333166656798751),(220,16980582464),(221,869290396399902854),(222,12618009845614873600070),(223,15053020595190753755202),(228,1013405584475791494),(231,1387164214124494893),(233,1008911880453062808),(234,51181281688473419846940243871830081560),(236,4686035995256739479588),(242,136350314733717),(245,139103590645948),(264,11419197076555677939049360733958707010131013451780),(266,864790645600198720),(274,1338772745269375909803418336673796),(278,1031427131153162388),(280,1031423831745798184),(282,1026919682631073957),(285,3383639),(293,12617969311017995509779),(294,119997251088368065554128902),(296,1121523314097201315),(302,8560329690579020873893),(303,1513262256791060496),(305,11806208963692498034720),(306,849258000516264605075458523177),(320,16020111928430140967780360),(324,70126146975197199200444552),(325,8560118009301034123397),(329,27404360062709763976092039114932252269254893764612),(338,128654404575399),(347,13134568225872584187940),(349,139648849395717),(350,139653681873022),(352,71636086715060426458071173),(353,507612242114560930430376452229),(358,102266796236865),(362,1720444884831944751),(363,8486349053453026123944),(364,8560329690579020873890),(375,58337570675921678262050950),(376,263407354616386067684144206338408100441627688632975366),(377,15705350341),(378,97318121750662),(379,106114751643782),(382,14647012061241271173124),(385,1387138925357015081),(389,7121289990348714778777),(394,14499438109751106387972),(396,119988027662287466500734994),(400,11363649242107258019859),(406,6936804533563640979589),(419,828762947891486873),(421,869298094457921700),(465,1144053405721010302),(466,1589822351414583318),(499,1459208065542299652),(500,1459221259950268420),(502,15369609417),(505,8707908163812029923461),(511,179227241021511),(512,1638599),(513,1884359),(515,871613154393576503571420618821),(530,8449581673792694198425),(539,14942340130748496445506),(540,7121289989798958964889),(541,106115490029721),(542,1917132),(544,12986944728738331992096),(554,9371977408877949911166),(557,163423802475829895813851561988),(562,972878136974057625),(563,58489946785110875032990513206867460183),(564,106115154387110),(565,252561531298705554139634515972),(569,1513254010118275088),(570,12913288357382577635358),(576,139104865714364),(579,1008906380612730945),(588,15385147560757058314260),(601,1387141124380196884),(604,7121289988698977632404),(607,12986944727088527310875),(609,15237560095721850101786),(612,106390158035981287140098077),(630,2576128492272046993798200480104454),(632,2576128491667288936085706539925510),(633,1648378493627318318),(634,17047486687),(635,15034212510),(636,17047478430),(645,1711437685778554909),(667,119997251088368065889673222),(673,37782916828106974120288297),(679,15237406969484752117785),(688,1040457421293019305),(691,127006882062505),(709,983017785213604111409704124420),(710,130307900014779),(720,269902968788186869195566759980),(722,1040457421494329478),(724,8782597818727640525625098340900870),(729,1139531665762648237),(732,106390158035981836896362528),(733,1117018614824018084),(734,9187518980838405775524),(739,1648386740300103726),(740,193140408490553001469529890820),(746,1144045712696983726),(748,101167352029347),(752,1117002665797935145),(753,983017480915911197967628943364),(758,1121523865061089449),(760,139102986404013),(767,127005875314841),(768,63144577091456966753701091441725644806),(777,9335174019112565645460),(780,1031424381568720950),(792,139104932053056),(799,15571132617),(800,2028404381750012634529708617285636),(801,14352044320389790793794),(802,14499438098204019703812),(803,1825580282690812405835944039596036),(804,14647012050793696116740),(805,1117013666484420652),(806,14794766178158820032578),(807,14610172612439680614406),(808,15089733908562725355524),(809,15089787958356128956422),(810,2398342471100536193044),(811,1040434329870999715),(812,3481897),(813,3514653),(814,14351918195407746891782),(815,3547417),(816,136901479964825),(819,3219725),(821,3350797),(822,1062181872851422762905601449992),(823,1711436584387567645),(824,128451984121095870547787811),(825,14794640053176776130566),(826,118779101842672837326028818),(827,8707705471039989588102),(828,37783433336942139713888297),(829,3481959),(830,1391660669208150038),(831,163418362088262686699541282820),(832,3252501),(833,1135035763789889564),(835,3252503),(836,93546062451159088094922321490890741448934485527674884),(839,3449113),(841,1338770269086955154129675729649670),(842,129757741654212),(843,3219739),(844,14610226662232278917138),(846,3350811),(847,3416349),(848,2531613),(849,14499618272979467206722),(850,3547421),(851,138554371776636),(852,3514711),(853,3449161),(854,7121289984300931088537),(855,1117019164847710249),(856,136354273919004),(860,16711753912),(861,103366442524829),(863,3547433),(864,3219755),(867,136901480063126),(869,3481901),(870,3547437),(871,517249968874847473924858423823256049025030),(874,3350833),(875,3252551),(876,3350847),(878,1121515067961434281),(879,1026915284315185189),(882,3547445),(883,3383607),(885,3449143),(886,3547447),(887,3383611),(889,3547451),(892,136351656697921),(893,1860056471669530677),(894,10404368998033204142101),(900,3547457),(901,139648849444990),(902,22972247214591635689095172),(903,15237839367827148701783),(905,125355198283876),(906,136351791104054),(909,89070911914012),(910,4538385488073688784932),(911,100066430844982),(913,129208187396292),(914,33551602663466231138893870),(915,14610298737421724516418),(916,262472305979671133941301526556),(917,89070643478552),(918,1031443075883933894),(922,1837513183288950800),(923,37783433354953237272592409),(925,824251650810183814),(927,123156175028320),(930,4612172439626294001684),(931,125907840114851),(935,842268248611356806),(940,3514721),(941,7527136376017900625984),(944,3416421),(945,3449189),(946,3121509),(948,3383655),(949,2941209),(950,419240837358325359305714266051415610802180),(951,846773498580123788),(954,119988322805688494725439494),(957,4605276767211846636697727248446603419751333892),(959,239464030323476874393068842513114963154172279781376004),(960,1860053723494785074),(961,563017030208028722),(962,229256362475570),(963,101167351980185),(964,58337570702943275355152518),(965,842273747243442339),(966,85838345315541998721253396),(967,89464237222574612355031048),(969,5111612925687156558599777856004148),(970,119997251088368065554096134),(975,3137845),(976,8707854107422362206348),(982,842268249416827037),(984,89464347821972611783745544),(986,1616840650576674838),(987,94568872706092),(992,126045163706886331727814662),(993,26598323548540835505274888),(998,2398315447853504561184),(999,12618253041644019048518),(1001,1582191373794258791633498526580740),(1012,2211045117290069552543043246432293),(1023,15680200859556904206344),(1035,26598766346961997491544072),(1040,136902688039081),(1056,139104865829085),(1066,2150175607069896720337866078683142),(1070,118761014403205),(1079,973040820109890091590711558148),(1084,1013405584475758726),(1092,123616244075262640916799494),(1097,869292046472691846),(1106,29319919527920164951162950),(1107,37782510945688660766023750),(1108,1441205211434917905),(1109,38388006945228295068098601),(1110,819747499681521704),(1111,9187307306157891420296),(1112,136904701575352),(1113,4237577170254507194884530585462283204624195590),(1114,1139547057851637887),(1115,435579043897361967706576557386363226685446),(1120,8523265057397478129798),(1129,869290396399935622),(1138,15906676909),(1147,1053968221651796116),(1149,972890232608497812),(1151,51177326554227825285614408649511403526),(1153,139654687867004),(1155,10330573015638824132616),(1157,139102986403884),(1159,1139531664890232896),(1181,106389051204313617468227613),(1182,99517145063558),(1183,1121515067961417897),(1184,193133457167108237248782532614),(1185,3416373),(1186,208915598770235),(1187,3449141),(1188,2150158270771006118228631549427716),(1189,169328482099220),(1190,106115154485405),(1191,169328750534692),(1192,3481957),(1193,972880335460343942),(1194,5111731767930927968618614777880617),(1195,15975560459756863954952),(1196,4259959583221098882871983233754762091514396738),(1197,828761848849571974),(1198,3416445),(1199,176480005865580),(1200,169328750534676),(1201,3121461),(1202,1387164214124494889),(1203,127558718169252),(1204,136904567005348),(1205,623991301446949508841667887190),(1206,1387137825644060713),(1207,106390084249006641569333277),(1208,102816485245085),(1209,103366241058973),(1210,255045572327589054522597621764),(1211,10330793722806957973526),(1212,227057339220018),(1213,4237311749177054565397398149657968363318591492),(1214,101167217803417),(1215,1031417234474451076),(1216,208923115102330),(1217,11400484171913575448596),(1218,125906229436550),(1219,3449175),(1220,1630311),(1221,3137847),(1222,71333560125763489614766213),(1223,127005942538403),(1224,3383679),(1225,37782916828106973113630756),(1226,129757741351045),(1227,1121526064956645539),(1228,1031427681110368429),(1229,129757741351061),(1230,228702781046816),(1231,37783433305411993916342304),(1232,136904768422041),(1233,136904768397465),(1234,11843246596168339816480),(1235,4612172457769041264672),(1236,127558718529700),(1237,2150158270771006118235229424582662),(1238,1031427680908771462),(1239,3137889),(1240,3800421132487614603289),(1241,105563988983872),(1242,129757943210185),(1243,589382020818824303714407374620712511971334),(1244,8560302678878136615048),(1245,127558718398628),(1246,125907571646628),(1247,125907571679401),(1248,2629941),(1249,98966919217204),(1250,97318120980524),(1251,16644325508),(1252,3416365),(1253,85838345315523856779345932),(1254,15369576612),(1255,1121523864054440089),(1256,128452205653178585480462344),(1257,846777897163497635),(1259,1044961020786057379),(1260,828762948092846230),(1261,208915733127260),(1262,136904768561336),(1263,1607853794636169308),(1264,15348127970173154623520),(1265,208915598639163),(1266,1711437685778587693),(1267,828761848581095558),(1268,2398315446753187594260),(1269,70126220757662197494259848),(1270,846776247359012997),(1271,1117018614287212692),(1272,846776247359135892),(1273,1139510223138218132),(1274,16980574445),(1275,139100771557530),(1276,71333560175307484032245923),(1277,6288121436927327965241196398657558),(1278,8412471985915394564120),(1279,8560118009301034098824),(1280,15839568073),(1281,136902688047273),(1282,828761848581169286),(1283,129205234262189),(1284,1031445275444060308),(1285,6085460710890110692861538700902412),(1286,1711436584656273453),(1287,156683964022804),(1288,103366643687583),(1289,26598766324441800062976008),(1290,31435650307131915578294289),(1291,103366643671197),(1292,208915598639155),(1293,1117018063993380901),(1294,4538367472023697268772),(1295,846777897163530403),(1296,208915733127276),(1297,1744450650320982405170890815881220),(1298,129208187412646),(1299,1117011468602327197),(1300,129208187412678),(1301,127558718136453),(1302,127008962584740),(1303,311984466093463846764452904966),(1304,89464311009554755215458312),(1305,102815746982039),(1306,208915598770275),(1307,11400650846886532259876),(1308,129205167038621),(1309,1387141124380270633),(1310,1116992224263118997),(1311,3514649),(1312,71334187369106840803901597),(1313,101167352062115),(1314,12349530247),(1315,84628386370159656615223316),(1316,2695489),(1317,129757876101284),(1318,3449129),(1319,31434469602905265302405128),(1320,127005942538409),(1321,200569863221943473470368251910),(1322,103366442524825),(1323,980486293957030778804621639746),(1324,14462598659850004201478),(1325,1117011467394457757),(1326,13208332683068834390054),(1327,100616656593046),(1328,828761848849703069),(1329,101167351906343),(1330,169328482099236),(1331,1117011467394326572),(1332,37783433354957087979618340),(1333,37782916828106975730884644),(1334,5152197557981082816339049771278437),(1335,812120101421584147896101642248),(1336,1013420430231576724),(1337,842272647731773588),(1338,209460522156052),(1339,17047724158),(1340,1396146124611698710),(1341,4612235508163019046932),(1342,26598323611591230288461832),(1343,136903694819512),(1344,12282150951),(1345,103366643785891),(1346,1144014369366483003),(1347,12148088985),(1348,52177918776150750376049100243536674834),(1349,8671001142324062691491),(1350,89464348038150891455676424),(1351,119997251088368065889599494),(1352,12617996333166656675865),(1353,4686036000204541804589),(1354,90673421170501635002310673),(1355,89464347758918368374235141),(1356,84628386437713650757304337),(1357,1121527164602753190),(1358,13208332683067894841382),(1359,108202698242202934377373737),(1360,30830265051100522454581254),(1361,38387896273766103391068230),(1362,13134969046789176180772),(1363,1121499673590669476),(1364,1121523865061089461),(1365,1121526065091354788),(1366,2810137),(1367,15827743316089871466528),(1368,1008892082800304153),(1369,107598382910851810972770345),(1370,128656552132660),(1371,15938455309578213556260),(1372,262470492148165809933201719312),(1373,12618036870511575359561),(1374,14610393306415956623366),(1375,2398315445104255696916),(1376,1022608598670229541841816715351),(1377,982950687764291910316884803588),(1378,128656552230976),(1379,49187115371848399461761879729485586440),(1380,12483289153),(1381,1117002661502328841),(1382,136351589965981),(1383,128656552034344),(1384,227057338966066),(1385,210015244730447),(1386,688333048816540419273290604562),(1387,41375933497942003888624442259685523548),(1388,1585320401054588960),(1389,15827743316089602965536),(1390,869298094457921684),(1391,1261056276323049479),(1392,13134568226422339739683),(1393,14462819353825609121798),(1394,1139514620110692417),(1395,89464347776934416151093256),(1396,138554170245244),(1397,129758144053359),(1398,71334740861516989100040349),(1399,10920940892388331905032),(1400,980472087565787576298069237766),(1401,1860035030454681622),(1402,980563363679120083354257047618),(1403,564532698138107373520033136656),(1404,413517613871491660146807595081),(1405,8264992624863697272860),(1406,1441187617638129681),(1407,554629177676250378731163729936),(1408,628911625031406149845175746576),(1409,144294678971646624732516993322805027389446),(1410,1071984270166646947),(1411,1071983718397567139),(1412,37726371496548079471665006867458304745435018952710),(1413,136904768413849),(1414,2576128490155799620174094574682118),(1415,2048768509300306193827614299308036),(1416,49187399129987718660760320031118868488),(1417,309521886043776919736875819033),(1418,75262716644993219815514176),(1419,3121481),(1420,1121496924677243028),(1421,107599010100150317097525289),(1422,169882935853115),(1423,208915598630941),(1424,49186486619650446055040655561557450760),(1425,209460522270756),(1426,14093884496544365551703),(1427,851279845912469569),(1428,5152044032257279179542126351687710),(1429,31132533327438582426968072),(1430,2892057),(1431,257519941175138855090450382856),(1432,842272647731773593),(1433,309521886043776935682948923472),(1434,1764762774112797123438590556241924),(1435,208915598680155),(1436,84628054184646193965113349),(1437,136351589834796),(1438,842274297536159913),(1439,11363649242107861958661),(1440,1121499123700572329),(1441,9887797121270665052173),(1442,255037713387289228518418022425),(1443,2892105),(1444,255046177048825342514161827862),(1445,84628386433217747979804692),(1446,31133049917325893372657684),(1447,100617462030499),(1448,1044961021121700003),(1449,118757188673605),(1451,16711491737),(1452,169882734575666),(1453,15237474524030059487254),(1454,38387453524891685003911241),(1455,1441205211434975257),(1456,1387164214258737193),(1457,106389051217826614904102941),(1458,1860038329056813126),(1459,1589822351414583366),(1460,1711436585126076507),(1461,12618469214426132832278),(1462,84628386370166254490329113),(1463,129757943210201),(1464,1720444884026638427),(1465,3121449),(1466,982954919263072627079889969158),(1467,108504929629537204097810440),(1468,990910678431932569),(1469,1582216129874555527191914881269764),(1470,127005875265686),(1471,869295345544568996),(1472,136904567193764),(1473,240189082819574328067079929862),(1474,41375953785313340523759939707852218441),(1475,14020912673430744506413),(1476,106390084249006641569308697),(1477,973114565064546966433114931204),(1478,1582191373794258791636246970105860),(1479,238047824592932),(1480,136905037226185),(1481,1582191373794627758048966672064521),(1482,1040432681274515600),(1483,4612140932570844381229),(1484,172881887523589297107181947861687311925254),(1485,12618036868861905264713),(1486,208915598762029),(1487,65288783381669163501232261),(1488,7564011842069960360093),(1489,107598382910851808959569961),(1490,982954919004746136508650536964),(1491,107605761608481292780216356),(1492,8449617691592382234720),(1493,435579043897361967706576557386363226660870),(1494,980554900165229994934651846662),(1495,1523770),(1496,7969822189595405746312),(1497,140203303690406),(1498,871613154393567495822410063941),(1499,314474552895314696800511041572),(1500,208915598762085),(1501,15369543787),(1502,1031427681110368419),(1503,84628386370159656816549908),(1504,1121523315305275561),(1505,108312969625734),(1506,1121523314097316009),(1507,37783433305411993647718429),(1508,76473708522465401131466796),(1509,84628054328772927114387461),(1510,84628386370172851560062996),(1511,70125113957525223174865041),(1512,16710893632),(1513,136900070375488),(1514,136902083592256),(1515,16711139392),(1516,16711123008),(1517,866596112463541223880080810014),(1518,139100771754138),(1519,1121526064956907684),(1520,1144013822497169534),(1522,125907571744937),(1523,70126146975193350909526149),(1524,68626101276831692108021158116906950720),(1525,304564685535939171768556896278),(1526,37782916796574630708518941),(1527,1044961022195302549),(1528,99516675170438),(1529,11363649242107862163476),(1530,2231322579063310946032723608133657),(1531,1720444885033402462),(1532,1540300898059354179),(1533,2150185509078721673959301611405318),(1534,101167217877149),(1535,980563363679120080605477978178),(1536,824251650810101777),(1537,100616656593040),(1538,106389051208817216156344337),(1539,101167352111273),(1540,71334740848001240066564236),(1541,12618144956902229598230),(1542,136350314766485),(1543,136354811158693),(1544,136345952133193),(1545,107598235323386771469148165),(1546,386607625975242043053318344109611473346572),(1547,12961453738225985678134984434667036678),(1548,208923115102300),(1552,5152276789468475225108085965226110),(1553,16644915404),(1554,136904701305001),(1555,129208119943341),(1556,138554371317884),(1557,119988322805682997972582406),(1559,567611759686263561220191520715571594469382),(1560,517250301749810843667535316035428029693958),(1561,1711436585126076493),(1562,1711436584656314445),(1563,1026920779122245697),(1564,1144039661892304961),(1565,819749151499649078),(1566,129208187396260),(1567,12953501750),(1568,13540261456164526620678),(1569,84628386437713650757320721),(1571,980486294067751773994257760301),(1572,37783433323401100503883788),(1574,38388006913675606127575060),(1576,1044962120432017571),(1577,13134644787066249257001),(1578,1878069770264682516),(1579,812120101421584147896101838865),(1580,136904499511396),(1581,17114792032),(1582,16644030560),(1583,2398315446753187569689),(1584,38551993393280761172110226224818987170),(1585,42207613631932265999132208283949236244),(1587,99517413482653),(1588,102815948365981),(1589,8302034751047790231709),(1590,8707800064226497896588),(1591,15532644956004581916708),(1592,10330573015638824132628),(1593,136904768544952),(1594,1116981778567078037),(1595,16644940005),(1596,144294678971646624732516993322805295824902),(1597,136355348316333),(1598,16644939820),(1599,1121502422705283236),(1600,129757741424773),(1602,90673421260580225223573545),(1603,4612172460517820334109),(1604,11437229051169768382483),(1605,1117019713530421380),(1606,238048227270692),(1608,1116996074030407849),(1609,89464348029142592689324040),(1610,815246651384152198),(1611,11806353092075116109849),(1612,1139513522411446420),(1613,846777347407552660),(1614,1387137825308483604),(1615,824258248618221716),(1616,1121523315305275573),(1617,136351589933221),(1619,37783433323414844936134697),(1622,7727912519337753663579841274028038),(1623,14056905430107817541668),(1624,136354811256997),(1625,136351589900388),(1626,65803925462006429344747210160036397088),(1627,1116992224263086229),(1631,4259615216634621960670646817851614657538818054),(1632,1876169),(1634,106389051217824415410790417),(1635,1540282755513507871),(1636,1441187617906696224),(1637,314474553411791998519423279133),(1638,38388006895680451890389021),(1640,103366643802279),(1641,1441187617906622481),(1642,1540282755513507847),(1646,106397278479195388294733841),(1647,21104029974469940051260169932947824646),(1648,1139513522411446436),(1650,16980418761),(1651,1117004870324691101),(1652,130871975929439041580605481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472020,get4 s2472020 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472020 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31e2054c0a9022d 0x10c0224705973a 0x259e2be89668087 0xcc24eac3510661) (w 0x542e44b5586ce 0x306e172878e97c7 0xf7c1ed852711b1 0x307e1a68c90983b)) (q (w 0x41a616cc691479 0xe2c4cc41078076 0x31161dc889e9333 0x30b64338c2d1055) (w 0x14b2625c75915b1 0x169c21e4c4f843a 0x1fd41c587ee98cb 0x1940e6813898f3))) (q (q (w 0x2aca0e6ca450e76 0x8c239dc50f0aaa 0xe344074231844e 0x328c4254837906e) (w 0x320e2ab884a9567 0x32ba4dcc57f1371 0x323e4f2859b0402 0x271a648c1ef1631)) (q (w 0x2a72652c22b0432 0x4e2531c76914c6 0xac09c4ca980ca 0x96c12c8879046e) (w 0xbd45e780a090f3 0x9455b42f58afe 0x9603c820d009a 0x2752106c4d702e1)))) (q (q (q (w 0x218c1c68c6901d2 0xe3405840e9904e 0x2c607489991022 0x2242074c05704f1) (w 0x7240b644d78772 0x8ac10c8712956f 0x1c4e413839f154e 0x2a7a0cbc19715e1)) (q (w 0x8ac5394a9f96ee 0x2dde103864895e3 0x19d40ef81e304ed 0x1afc57e83bb14b2) (w 0x118455141df8e12 0x14920f1c45f08c6 0x18342f587970ec6 0x225233ac5f703b2))) (q (q (w 0x16c05f4bcf8772 0x2fe540854480b7 0xff411d812714c5 0x217c5308822824f) (w 0x5c404489c68a8b 0x836044820c94c3 0x308a16dc29b05b5 0xa844e381c9041a)) (q (w 0x31a43f0837d0536 0x8360d183d08393 0x1a9a531c313063d 0x16d461445ad8b5a) (w 0x2b62ad80ac8b6b 0x2a82353c38b13f1 0x31a461049f9807e 0xf7e1ef8b0e9503))))) (q (q (q (q (w 0x229a0e6c3590399 0xf9401248a7898e 0x7261c881c8804b 0x212550c22312cd) (w 0x2b641784085812e 0x96068802485e3 0x492382c2e10e09 0x31d45304125893a)) (q (w 0xdf40198c3a94c3 0xb341c78ce11932 0x87c5394b0f8772 0x30a61a68a509843) (w 0x220c4258abf10cd 0x326612b83489877 0xfe01f803d0a81 0x1fbc63c8219154d))) (q (q (w 0x122410e8b809957 0x32aa65cc56f1552 0x32e440286790766 0x32ae2fb80ef0e56) (w 0xff42748b670a05 0x2d9e554849b1002 0x201433c83b318f1 0x32ac4ea8b670ade)) (q (w 0x18dc40181a7099e 0x17dc35c87fb0aae 0xe341d987f496cf 0x2d9c63cc7eb0d76) (w 0x29144ad4b679012 0x19e62aa867892b7 0xccc4ad88671966 0x1d943064cab81ce)))) (q (q (q (w 0x1d962aa850f0a4a 0x2d9c00586371955 0x2d9e2fb8617079a 0x13a42fb8bc718f1) (w 0x172c179852a98f3 0x2002655c5470bae 0x200c24d8c7998f2 0x202440386371942)) (q (w 0x18dc0d74ca196ce 0x21e41a04cb38c2e 0x32c44978a4504c2 0x39c199895b0956) (w 0x2d9c6508cb3035e 0x21e61308617079a 0x2024405c62f1015 0xf34659495b90f2))) (q (q (w 0x2a5b3c95b04c2 0x24d430b83cd0c66 0x21e643c895b16ce 0x126c2548c791005) (w 0x256c2be8aa892b7 0x21e4404880b0fda 0x12c42328cb292b7 0x13a5b3c95b079a)) (q (w 0x2d9c42584650956 0x185c1e6887912b6 0x11961dc87f2809f 0x2c3c6224879809e) (w 0x2c3e31b800a92b7 0x21e45b3c617079a 0x21e402786f890f3 0xd441b48464809f)))))) (q (q (q (q (q (w 0x20241a786f890f3 0x42a027c04f10f2 0x136c045816d030a 0xd0c51c8187087a) (w 0x329c3f7816d8722 0xee42fb87eb0fe6 0x1ff43fc87ab19be 0xecc3fa84ad0ff6)) (q (w 0x202c2548803100a 0x9d45b286b490f3 0x8ca63cc55707fa 0x175c555852b07f2) (w 0x31e4403898f0a8e 0x1fbc11e82e503fa 0xecc3fa816d0682 0x1fec200849b04c2))) (q (q (w 0x1ff466f87eb095a 0x1fcc2b787ab0ff2 0x200c40084e90772 0x202c3f888790952) (w 0x315c52488a88467 0x2d7445385c3161a 0x3ac39547f387fa 0xfdc60481d690f3)) (q (w 0x5bc0b8872b0292 0xe442db84db0116 0x10f2524cc6910f2 0x30263fa8a491472) (w 0x201465383b30fde 0x337c3f585f7079a 0x200c3d587f90ffa 0x170c266812498f3)))) (q (q (q (w 0x155c1fe8b5d0fe6 0x17cc11941258776 0x1fec2b78c788467 0x8cc2fa863714fe) (w 0x10c4a947f38fe2 0x16445c840438722 0xf341d98c089943 0x17dc40286790fde)) (q (w 0x1ff44018cdf0fd6 0x302640387ab0ff2 0x2004659c49d0249 0x200c3fe87f90f56) (w 0x1cb265cc637100e 0x1fec5c884030bba 0x302631b8c091972 0x23da63cc63718f1))) (q (q (w 0x31442a388790b96 0x151a43cc55d0802 0x136c21e85cb0802 0x101463c855d10f2) (w 0x18dc4018cdf0fd6 0x21e63d587f90ffa 0x1e7400c87090efd 0xb944f28c4918c6)) (q (w 0x10f200cc5f70c2e 0x643f78c271492 0x20144fe83b30fea 0x337c3f58261079a) (w 0x14d43d587f90ffa 0x200431f880309d2 0x302443c87fb0ad2 0xf343f983730c6e))))) (q (q (q (q (w 0x202c11982610fe2 0xef466e8c308033 0x1bfc3a887910b8a 0xff42a98b6516ba) (w 0x126c3fe87f90f56 0x200427484ad0ff6 0x201a119c4a91006 0x12b42008233178a)) (q (w 0x15dc515872a8467 0xd6c1198a43100a 0x202c00c87ed08ca 0x18fe2be85ec8467) (w 0x8cc00c84650fda 0x12dc0054019809e 0x665b380188467 0xc72232c0e5173d))) (q (q (w 0x1da44a185410bd6 0x7f413a86b50d6e 0x328451044b785ca 0x1dfe30d853c8e57) (w 0x100a3d5cc6910cd 0x12d403589b913d6 0x1540d18a4e896b 0x7220d1cb1f1356)) (q (w 0xc923f5c82b01c2 0xc4c37285a90cfe 0x7643ce83e50622 0x1fbe2ac89db0cea) (w 0x1e745dc8b030345 0xef42d484cb09a2 0x1fbc3f585590776 0x23744948ca710ce)))) (q (q (q (w 0xf340bd89050fbe 0x17dc44188090c2e 0x13c42588ef126a 0x1fae1d98baf0032) (w 0x7542a88c510d5d 0x724007840110ce 0x20ac064867f0022 0x1b9435f85a9064a)) (q (w 0x7643ce83110626 0x24143ef88dd13b6 0x185c1e6817b0fc2 0x212c44189351012) (w 0x641dc889d009e 0x68a0eac3b3175e 0x170c0d1c5a105ca 0x24bc35783fd0a7a))) (q (q (w 0x146447783bb077a 0x75426884cb0fd6 0x16a43ce8a210ee6 0x212c3ef890511ba) (w 0x13c00c8883126a 0x14ac6288bc28fdf 0x68a3f8c55b1496 0x24bc35787ef0a2a)) (q (w 0x1f8448b84010fe2 0xee444e83bb077a 0x132c3f5851911de 0x28842c881d509a2) (w 0x241446e85a90f3a 0x220c49a884b0fbe 0x31aa0d1c04f0032 0x173c27c80a108fe))))))) (q (q (q (q (q (q (w 0xa8c1c1858f0292 0xfe40078c230b46 0x714070848b07ea 0x75426281a31056) (w 0x1f841d98baf0fd6 0x185c1e6817b0956 0x64404804f1106 0x1c9c34281028347)) (q (w 0x29ac17e86450b26 0xf8c1f283110626 0x276c33a81d90f22 0x93407182b68207) (w 0x1da437287630a7a 0x143c3c8879d0f2e 0x300458640e38aa6 0x132c26880e31772))) (q (q (w 0x237449485530206 0x24d43f089050fbe 0x24bc1fe804f1106 0x227448b835914a2) (w 0x23bc0d188090772 0x12ac0e640e38032 0x46c2b982888207 0x40c07289c713b2)) (q (w 0x185c1e6817b01c6 0x22741ac804f1106 0x640d188090772 0x20ac07081cc81c7) (w 0x12ac1dc889d01c6 0x220c30b83cd02f6 0x68c00c8809009e 0x40e072848a81c7)))) (q (q (q (w 0x2c3408dc2eb0419 0x2ee430089470e06 0x7a451983488347 0x39429889c703ce) (w 0xfbc1d9848b175e 0x112426281a31252 0x28843068b1f0b22 0x23740a785a90f3a)) (q (w 0x5ec25589050fbe 0x220c4048617079a 0x212c07189350bee 0x1eaa0d1c04f0032) (w 0xfc449489c7014a 0x3845d78a7107de 0x212c0d1882b0766 0x5ec27d89050fbe))) (q (q (w 0x24d430b83cd1012 0x38c02780191106 0x26e42ff8402814b 0x185c1e6817b0956) (w 0x2024035804f1106 0x1be407180a50032 0xfe408140a58032 0x5ec31980a481c7)) (q (w 0x13c4418617079a 0x20aa052c0191012 0x131426a89db195a 0x5ec48287df11ba) (w 0x24d430b83cd1012 0x40e02780191106 0x1682071c0e3138d 0x183458f851509a2))))) (q (q (q (q (w 0x1dcc3ce85411442 0x20ac0f685a9047a 0x17dc3ef8c69053a 0x292c49780e3040a) (w 0x7bc0fe88670b62 0x29450d890511ba 0x5ec25589350206 0x13c4418617079a)) (q (w 0xff456480191012 0x292c49786af122e 0x286c0fe88670b62 0x220c05281ef1096) (w 0x38e00c88ef009e 0x22743c581e50399 0xf340bd84ab0772 0x82c43388090c2e))) (q (q (w 0x13c44180a51252 0x40e56480e30032 0x15cc0b5cc3d02d5 0x2940f780e30206) (w 0x15fc25a86f881c7 0x20240bd8a1b1096 0x2940f78617079a 0x38c00c804f1106)) (q (w 0x2940f780e3139a 0x220c404817b0c66 0x185c1e6804f0032 0x2a9c1c58ac88033) (w 0x2962cd8bb6809f 0x150a071c59b1625 0x40e2ac83e30b32 0x2fec11d84ef0921)))) (q (q (q (w 0x276c18883130f22 0x1564102867503b2 0x2bf43ca8abc8347 0x12443a087090dca) (w 0xff40d18729097a 0x15c40b88ab0b26 0x1e520d1c2050206 0xeec58841c58b16)) (q (w 0x1e7400386bf0d66 0x276c188831307ca 0x156410281d90cea 0x7362db8aec800f) (w 0x49e4ed81270f21 0x64c08b82411585 0x1da4384865f14ba 0x276c1f287910f3a))) (q (q (w 0x128402b85f70eca 0x170c58641d5833e 0x2cd20f6c7690a7a 0x2ce408b82770482) (w 0x13440f6868b0d6a 0xb8c17581d50996 0x1554287819f149e 0x7561fe84a100ae)) (q (w 0x2c320f6c4bd0921 0x8365dc8b1f0b32 0x1a343b0895d056e 0x67c527811705d6) (w 0x1b1a120c0570aaa 0x90443d824d81e6 0x1dac56f424183aa 0x15542878241007e)))))) (q (q (q (q (q (w 0x12844884241833e 0x2d7447c42898946 0x1d921f8c46311ea 0x9041ed88d7099e) (w 0x15541f882890bee 0x208c1a88bfc8483 0x1aea1fac87b12d6 0x21f44128afb06a2)) (q (w 0xec01e8b4888ff 0x13be1328bf8896b 0xbac58684f987b6 0x267c2e184cd096a) (w 0x13a45ae88a7149e 0xfd41fe847f035a 0x98414483f10482 0x17dc33c85550a6a))) (q (q (w 0x2ff440e424180ae 0xd44274849f178e 0x21d442d88e911ce 0x17dc33c86370482) (w 0x1c241318a5c8483 0x98e3c8879d0ed2 0x99432480f90929 0x2c7c28f85990e4e)) (q (w 0x67c131860b1772 0xff425081f5040e 0x21ec027896a83eb 0x235c0fa426584c2) (w 0x994131850b0faa 0x7bc29a85f7033e 0x98e2aa83f10032 0x13a425a84f90249)))) (q (q (q (w 0x98c1fa847f07fa 0x98431b828907e2 0x17dc33c85550a6a 0x182a092c0190482) (w 0xbac346895d041a 0x67c2fb8a13022e 0x21d4027885a841b 0x6412081ef024a)) (q (w 0x2252092c5f70cf2 0x224444687bd03aa 0x1ef40fa41d58772 0x7542fb8bcf1362) (w 0x23d45fa889083ab 0x2a7a0fac46308c2 0xf6c46a888d0942 0x90602b855507ba))) (q (q (w 0xe7c6338c9512e5 0x21b43df8853102a 0xeb45d742639362 0x7541318bce84cb) (w 0x155428781f50482 0x75600c85f70cf2 0x7540fac3b9111d 0x9341064125824a)) (q (w 0x1f4447a80570512 0x1e4a0eac87b0c6e 0x90631b887d09d2 0xf4126c7ff0d21) (w 0x1b1c079820d022e 0x98e0cf855900ae 0x2194077898f0f6d 0x7bc100804f1632))))) (q (q (q (q (w 0x18dc57f43f586a2 0x10a42178431178e 0xb8c17584610122 0x9041fa8a4f04c6) (w 0x15c2fb81d50942 0x640cf814f0ab2 0x128466588d683ab 0x640ea88d50c6e)) (q (w 0x2c9c35d41d58bee 0x21ec411835104c7 0x1a344ae8c3089f3 0xbac0798117077a) (w 0x209452786c705c6 0x12842ac80571562 0x18dc13187af103e 0x20a228fc3510032))) (q (q (w 0x3b41a0871b04b2 0x147c0f78b1901de 0x1444637425986a2 0x30c458687970b26) (w 0xbac1de84cd098e 0x13a4527899f05c6 0x17dc31b887d035a 0x1ee4250855900ae)) (q (w 0x16dc33b451f90ee 0xecc5d78ab50a87 0x80442885631452 0x204c440851f03de) (w 0x13e420082590f76 0x2ff442c42598032 0x21cc40d8c8f06a2 0x4940ea825907b6)))) (q (q (q (w 0x23e410641d58ab2 0x33343ea889701fe 0x333446b4259979e 0xa2412c84f991aa) (w 0x226a12cc0570c6e 0x319c16c458b8772 0x225c40a80e310a6 0x147c1dc82610bee)) (q (w 0xb662c58563179e 0xb3228fc3b91119 0x205442980ed14e6 0x7bc10083b910da) (w 0x96431b851f05b2 0x49400c81d50802 0x3334131881c824b 0x239c31b88e9093e))) (q (q (w 0x7d41a881d58032 0x2d92092c12510ea 0x1e4412cc7690efe 0x162e28782d993ca) (w 0x162c430821f009d 0x154c488884507fa 0x14fa027c0190512 0xd0411e858b8c36)) (q (w 0x142c5e387910ed2 0x143c2fb8351009e 0x13e00c82890aa6 0x13c43d8ccd10f9) (w 0x3242027c0190512 0x20942e7c0a501da 0x173c411447f88fe 0x15161a888430a8a)))))))) (q (q (q (q (q (q (q (w 0x11fc2a284e91709 0x11fe2a9850f06a2 0x1d4458680af16bd 0x2d942e184cd0dfe) (w 0x2d740d688a7133e 0x21ec43e83fd09d2 0x13c23f87b910e6 0x154c31b828907e2)) (q (w 0x247a027c5f70032 0x210a23fc915199a 0x11fc6128845199a 0x20a41ad826288ff) (w 0x20da2a2c8491102 0x309440786bb0766 0x309441945cf86a2 0xa2423f85450b9e))) (q (q (w 0x49400c804f0c6e 0x20f41ad81d4809f 0x13e092804f10ea 0x7565e78ccd090d) (w 0x205423fc38d0d75 0xd9c2a2c3b9059a 0x17fe1df8bae8b9f 0x21b20eac1d50b9d)) (q (w 0x22b40ea85cf8772 0x752322c0190512 0x21d447388e9093e 0x6431b8645107a) (w 0x105a027c04f024a 0x18a092c507168e 0x2c34031c1bd098e 0x170c092846f08e2)))) (q (q (q (w 0x1554322c3fd16ba 0x15c24f84e9035a 0x218c4b787128ceb 0x284c34782e50eaa) (w 0x226436380f3022e 0x24740d684e90772 0x15c48984a10c6e 0x2e6a33bc8eb0032)) (q (w 0x1d4449386858476 0x13a42508b89184a 0x1a4413188268d23 0x18dc48e836711d6) (w 0x244c00c8677108e 0x13c43f86171872 0x8f41268116809f 0x2e141a080f307ea))) (q (q (w 0x156402b84a10d8e 0x13a400c81ad06a2 0x98e1728a4e849b 0x248c478824d1231) (w 0x13c49588850c6e 0x24c2126c04f188a 0x13a41b38c25170a 0x23c449586371246)) (q (w 0x2214126884d1232 0x21341b3895b009e 0x13e0278885049a 0xbac3ce8b1f1619) (w 0x247a126cc5f0b52 0x235c47c89110346 0x30c20d1c2890faa 0x1f441fac08112c6))))) (q (q (q (q (w 0xef410288f511aa 0x12d433a46778776 0x164c51b467589d2 0x1f744d586918102) (w 0xeec1de81030cea 0x15c0d68a4f05d6 0x236a359c559040a 0x13be1ee83db09de)) (q (w 0x13bc35983f11201 0x19dc274899f098e 0x68c0d68a4f05d6 0xa2440b85590bee) (w 0x1d3a0d1c057040a 0x8e401a845908f2 0x22c2db83f18a86 0x28e463484c5087a))) (q (q (w 0x1f5c4308825000e 0x98418d87d511ae 0x13be2fb8ca7066e 0x150e10286911619) (w 0x1a4622e845f0249 0x1ace56f8aad19a9 0x10cc3be84f31545 0x1acc2a1809507ba)) (q (w 0x13a44cf84c70d22 0x6b452782eb0cee 0x2ebc0d1853509de 0x17dc1d983bd0776) (w 0xa2440b85590206 0x10ce00c8057040a 0xfd2277c0eb0e7d 0x1c0457e83bb077a)))) (q (q (q (w 0x1f2c4748c2f19be 0x18dc21988e311a2 0x13c2fb8019040a 0x65c3e086b687eb) (w 0x64a219ca4f04f6 0x64e34782fd0e06 0x251c4c8879712b1 0x1a4627485f70db6)) (q (w 0x1db445484711349 0x1a44040820303e6 0xef41dd84cd098e 0x337c65984e9133e) (w 0x128431b891d035a 0x236447e88eb1226 0x17dc00c83f50fb2 0x131c34843f5809e))) (q (q (w 0x225c29a8081000e 0xee40d187bd112a 0x205c28f810309ae 0x18dc02b82050512) (w 0x185c1fa8c3903ea 0x2af2003c04f0032 0x17dc0268053038a 0x13c430e41a38a1e)) (q (w 0x28845dc859909e6 0x1b6c4a389910f2e 0x2af404a87950efa 0xfd61dd83bd0bee) (w 0x135e1dd8b351699 0x96608c82590d15 0x2ee458f83130421 0x250c4ae831f1442)))))) (q (q (q (q (q (w 0x14c05289408423 0x2d7c08b850f0aa6 0x1c0434680f3122a 0x6b4617834314a2) (w 0x210c3e8891106b6 0x2c32278c2890bee 0x110428385c308e2 0x13a45ae88a70ea6)) (q (w 0xff42fb81ad185e 0x13bc05b451f8aa6 0x209426281870722 0x290c40b81270686) (w 0x211443081a306b6 0xa2408683cd0a3e 0x2941de83bb09e2 0x12d205bc5530a1e))) (q (q (w 0x13c405b87d509d2 0x278205bc3bd0776 0x17dc61784e908e2 0x309448f41278352) (w 0x49c1fa44b5908a 0x12d40d684e90d66 0xef414484f1016e 0x78c47a40b78776)) (q (w 0x8f452e88da83c7 0x1cf41a08a510cf6 0x20ec46b8bf906b6 0x2ebc05b88d509df) (w 0x17dc14481e30766 0x162c05740b78032 0x1a3c4a087690eaa 0x12408b8a130d16)))) (q (q (q (w 0x3cc2878553115e 0xd041a18915047a 0x217c1ad8a51035a 0x210c47a87d11222) (w 0x78e1dd83bd0512 0x2ac441280d304b1 0xd6c45787ad0092 0x29f2278c84510c2)) (q (w 0xbf43248053019a 0x1acc2c5c727161a 0x2d744cf85c3099a 0x13c40d684e9114e) (w 0x17dc28783fd0aa6 0x1d64057876c89e3 0x1e743cd87370dca 0x162e2c58bb90b26))) (q (q (w 0x1acc4cf84cd098e 0x13c425a81ad09d2 0x12d61dd83bd0bee 0x23e43d381ad1895) (w 0x12d2278c5f715a6 0xecc5d781e309de 0x7ec00c828909e2 0x2dc0f7820b041e)) (q (w 0x44c0578be2816f 0x1a343a98b5f022e 0x1e120f1c1ad0e02 0x30bc5ff820f05fa) (w 0x3cc28781e312ba 0xeec528834311da 0xd6c24f84e9077a 0x23443e588e711d2))))) (q (q (q (q (w 0x18dc05b883d11c6 0x1c02785f70032 0x78e56886da816f 0x154c26b805304b1) (w 0x12d6250850f07fa 0x49e093851f07e9 0x49c10781fb0b15 0x13a44cf84cd098e)) (q (w 0x1ef444a8897035a 0xee41de83bb111a 0x7d414484f10bee 0x13c00c80b70c6e) (w 0x2d6c3458112816f 0x7d60578940824f 0x1d44277cb5f0e0a 0x1ce411d870912ba))) (q (q (w 0x3cc1fe84970e82 0x131c5288343124e 0x267c1de83bb099a 0x18dc48e81ad09d2) (w 0x23643ec85f706b6 0x244c250884711fa 0x2dc61c88eb0032 0x842003c617000e)) (q (w 0x2de0fd820f0416 0x1e7432786e50f29 0x1db2108c9e505d2 0x41a28fc3bd0776) (w 0x2f3408b8afd019a 0x1b8c4a38a3f0e06 0x162e25181ad00ae 0xfc235bc0eb02e1)))) (q (q (q (w 0x1a0c57485b50116 0xb944348c691472 0x20b413087e5149e 0x205c0d685590636) (w 0x15c49582050946 0x18dc1d98baf1246 0x13c00388f10032 0xd0457c8930809f)) (q (w 0x24642748a510686 0x3114478892306b6 0x13c42686371256 0x80c0c94007800e) (w 0x34c40b8a7d0232 0x334547404f833e 0x2af40c9c7951856 0xfc638486e515fa))) (q (q (w 0x2ea2058c3510161 0xd441c68aa7177a 0x1c7a2dac87d104a 0x142c40e425184a2) (w 0x1c0402b895d11d2 0x1a0e55883d11426 0x3cc430870585ca 0x21141a886c71332)) (q (w 0x255c363471390fa 0x239c43d879d00ae 0x1c6e666850b1086 0x220438fc4e91575) (w 0x1b1c11d887510f6 0x1a0c1e880f30dfe 0x1c6c38946839562 0xb94341471b9562))))))) (q (q (q (q (q (q (w 0x16d4409880f0162 0x2c624d85190e36 0x1912341c35108fd 0x220402b855709d2) (w 0x21cc43a883310f6 0x16d40d686830f72 0x126c27880b1029e 0x2c944d78b888163)) (q (w 0x1c12322c5f709d2 0x1b1c42f870581e6 0x210c43d83511332 0x19160a787130c8a) (w 0x266436387051021 0x126c409880f06a2 0x36c00889c28d8f 0x3042388abd0d02))) (q (q (w 0x1d645e681170a0e 0x2c943d487a70cbe 0x20cc43d805709d2 0x1a0c3dc887710ea) (w 0x19142da81ad0d8e 0x151c2e0849b0bee 0x1004058855d18a2 0x211402b804e8163)) (q (w 0x1e7206dc7d511d2 0x3334285884319d2 0x13c40a784f901b6 0x161428a853c81b7) (w 0x11140f6872909f3 0x1e7420a8a2113b6 0xff439087410ee6 0x247c1f880570aae)))) (q (q (q (w 0x1f5446b88e91222 0x25a442f464589e2 0x162c04081ef03fa 0xcdc47388d50fa2) (w 0x25622c5c3bb077a 0xfc4659879d0f52 0x2742363c4e90bee 0x2fe446d873d0aae)) (q (w 0x15c36383dd07b6 0x267c26384cd0d66 0xf762fb81ad09d2 0x22cc363c9c10101) (w 0x288459285c30fd2 0x23b41f8879d0f52 0x133426383dd11a2 0x162c27486b3133e))) (q (q (w 0x17dc28c8645035a 0x104a1eec0db09e2 0x197c3558bcb07d2 0x11c4283875d0eaa) (w 0x1c9c4d5812d00a6 0x2d7c5ce81f487d3 0x1e9c384895d0eb2 0x170c30e87a90f46)) (q (w 0x267c45384cd07d2 0x7d60d684e907fa 0x20f442288431092 0x14641ee87b31076) (w 0xeec1de84f10bee 0x28842c88b6e87bb 0x1f5446b83f10f3a 0x2fe21f4c49b09e2))))) (q (q (q (q (w 0x1ea43d383f10d52 0x162c27486b3164a 0x13c42fb83e9035a 0x15742a385c10936) (w 0x1d6427743e98802 0x1334263870912ba 0x267c3d487a30f4e 0x210c0d684e9164a)) (q (w 0xfa43d9883b108a 0xf742ae85470b82 0x10042fb83bd0776 0x2c424d80db09e2) (w 0x11bc2388b988163 0x155c031812516ba 0x26a2031c4e907fa 0x226c06dc55d04ba))) (q (q (w 0x225c02b81ad00c6 0x223c44687bd112a 0xee41de83bb106a 0x2c424d84f10802) (w 0x18dc00380191592 0xa24341871a8163 0xfa6474887d0b6a 0x208a277c14f0e35)) (q (w 0x2aa22c5c87b0d06 0x15c03145b58ade 0x16d443988751102 0x13bc2c584e90d66) (w 0xef41f481ad09e2 0x127c47344ef8776 0xfa4277858b8512 0xa242c588e887d3)))) (q (q (q (w 0xa241ee83e88513 0x13be2ae8caa87d3 0x15bc55483dd1065 0x100414484ef07d2) (w 0x15c0d6806287bb 0x1ef444a88971136 0xeec41a888f111a 0xa2427883b9077a)) (q (w 0x9742eb8aaa80c7 0x1004031855d0a8e 0x640588ac907ba 0x14aa031c637000e) (w 0x2fbc58c40b18b5e 0xf762bb85ed044e 0x29141f4ca2b001d 0x162e2bb835b1486))) (q (q (w 0x226a0fac5f703e9 0x225451581f504a2 0xeec447888d0f7a 0x98428c83b9077a) (w 0x1512128c4010aee 0x1a344ae8611099e 0x177c14680490232 0xccc064852d0b22)) (q (w 0x9442e7822706ce 0xa242788487035a 0x18dc031858b0aee 0x2b1a031c0070032) (w 0x179432f86bf05ba 0x2c340de85ad0e82 0x17042e1856f035a 0x227c236846f08e2)))))) (q (q (q (q (q (w 0x155c4d8812516ba 0x1f8c46f890907fa 0x23c402b84a3035a 0x14aa092c91909d2) (w 0x13bc49841bd8b5a 0x1c4918401024a 0x213400c80630c6e 0x145c324412580c6)) (q (w 0x3342078abd0a82 0x44c5e5850700a6 0x197c33d8751022e 0x125c3a0873d0476) (w 0xd041a1823d01e6 0xff427484a3035a 0x158449883dd110a 0x1f8c46f890906b6))) (q (q (w 0x248c48c840111e2 0x18c31b8125188a 0xd22003c019000e 0x14f411e861b0f9e) (w 0x143c11d876914ba 0x1cbc12f406387fa 0x6a456341258cba 0x105c1f1812505d6)) (q (w 0x1a2c35a8717082a 0x128402b855900c6 0x24141dd83bd07fa 0x18e48b87df0032) (w 0x219c0cf8acd1055 0x97e175812484a3 0x23bc49484fb00c5 0x7b45864063800e)))) (q (q (q (w 0x1c644ae8bb913b6 0xeec1de8125082e 0x105458b860a824b 0x49220ac3e30b32) (w 0x15c250841515fa 0x105a277c5f70ab2 0x29343558ac704be 0x105427787030d1e)) (q (w 0x128402b85590bee 0x72212fc3bb077a 0x13be433882b185a 0x97c20a81a90249) (w 0x17dc48287df11ba 0x128402b855909f6 0x2ee2092c019122e 0x25e427981df0f3a))) (q (q (w 0x2cd424785130c3a 0x1df44c885f701f2 0x77e1dd83bd012a 0x427983190f01) (w 0x3e424781df0c3a 0xb943be84ef041a 0x2bf41e88abd012a 0x17dc48287df11ba)) (q (w 0xef419b801906f2 0x2564c8831b0776 0x4a40efcb1f09dd 0x288408b8599091e) (w 0x257434789e51772 0x237404a87010e06 0x2564c880190bee 0x9444f28b730f1d))))) (q (q (q (q (w 0x83600c8057079e 0x156411d80950249 0x6448b84a100ae 0x77c5864095841a) (w 0x27945dc8a210b32 0x25437f879115fa 0x24143ef88dd0032 0xfd41758432812b)) (q (w 0xeec04a88831436 0x156448287df11ba 0x245c00c80571252 0x1c477893500c6) (w 0x18e003884b0df2 0x219a04ac20104c5 0x12841fe8b3d05b2 0x154c287834d0032))) (q (q (w 0x245c092cc29125e 0x77e003893511de 0x1b941e88795032d 0x82c3ce82110e12) (w 0x8361dd83bd13ca 0x1340d181fb0969 0x12840cf80d304b2 0x68e1fe85530a1e)) (q (w 0x308c5d08221138d 0x8461c88a3918d2 0x83443381a31056 0x6446e87df120a) (w 0x250c05b83248347 0x67c06981130d1a 0xa6c0458ab684a3 0x135451c83811846)))) (q (q (q (w 0x61c128882b0722 0x68c4978c9901e6 0x1f84086820d10ce 0x241413089170942) (w 0x23bc00c88dd0fbe 0x1c0ef8883126a 0x1be403180071252 0x289a031cac9000e)) (q (w 0x20ac6138c2318d2 0x12ec33a8ccd125e 0x241446e810d122e 0x38c43388ef0946) (w 0x24a403189210bee 0x212c0038019126a 0x299a0d1cac9000e 0x4944158883041a))) (q (q (w 0x43448b84bb199a 0x24a448287df11ba 0x18c49084a3126a 0x68c00c800711de) (w 0x4961a6847e80c7 0x1c37c80631591 0x9cc0f082ae80c7 0x5440df865103e2)) (q (w 0x276c5ce8b1f0b3e 0x293408c8b391442 0x1c0c4e4895d0d1e 0x284c1e880f90e02) (w 0x24143ef88dd033e 0x245c2508057126a 0xb9400388ef0032 0xe34658897282a3))))))))) (q (q (q (q (q (q (q (q (w 0x3bc54189c68347 0x786116838b03bf 0x219c0d181511055 0x546003806303c2) (w 0xb9421987f10d5d 0x100403187e103fa 0x15c3ef890511ba 0x1c44188ef1096)) (q (w 0x61c1a141a38032 0x3034045816f045b 0x219c634839119ce 0x1284027882b0346) (w 0xeec4778057122e 0x16441e6810d06ee 0x1e744ed84c51442 0x1f7c48288dd07e2))) (q (q (w 0x212c0a888830032 0x6fa0a8c007126a 0x1ca20d1c59f0b2e 0x28844ed8b9d0892) (w 0x5460a88ac884a3 0x271c4ec80f3024d 0x20ac06480ef033e 0x89c1a681250666)) (q (w 0x245c25083b3175e 0x158449788ef0032 0x18c00381510802 0x7dc28b81c4824f) (w 0x14c55e84d7038b 0x34c0cf85f7009a 0x1c0c66984d684b3 0x205c34783110412)))) (q (q (q (w 0x34c12c811914fa 0x71212cc4a1033e 0x19f428f41c58bee 0x14c55e81c5166a) (w 0xff425083bb009a 0x2af40e28b3484bf 0x197c1e8811705d2 0x9420e2c3bb0e12)) (q (w 0x1d043ce89db03da 0x12845e581c483db 0x7dc28f41c58cbe 0x65c3ca82518412) (w 0x7b437281c50352 0x12841dd825904be 0x25041e8419787fa 0xc4418f89470e06))) (q (q (w 0xef4026805309ae 0x6a6069819f0776 0x125430d80f3017d 0x17ac11d87690922) (w 0x6a408c8a7d0d16 0xff4250819f01a6 0x31a460681c8817f 0x65c43380bf1056)) (q (w 0x49c44181f51242 0x24d448287df11ba 0xeec1de82610a32 0x245c25083b3175e) (w 0x158449788ef0032 0x1c03181510802 0x2fe26381a280c7 0x14ca093c0ef138d))))) (q (q (q (q (w 0x18c37c415185e6 0xa941a44007800e 0x18541be81870b1a 0x18e26e839513ee) (w 0x1f6446c88fd009d 0x1492027c817040a 0x3e41ef840f081a 0x44c22084c90a0e)) (q (w 0x1b8451f875912a2 0x1f0c192804d0dc6 0x1a026c4e901a6 0x34c3e141978c5e) (w 0x716102894e8353 0x2d520e4ca2905e5 0x18cc00341ed81da 0x65c45a804483eb))) (q (q (w 0x13145574259800e 0x27d413b86150d7a 0x2fc411e833503de 0x61c12c8b7d0692) (w 0x4341dc8bdd113a 0x128427480570fc2 0x6b448b88b511de 0x1c0cb884b0032)) (q (w 0x248447789290ab2 0x2b240cb884b03ea 0xe5404a864a84b3 0xecc41586b1175e) (w 0x9644418a1b102e 0x15640fa8921035a 0x1c302884b00ae 0x23bc00c89170942)))) (q (q (q (w 0x25c212cc1971252 0x2d3c4e3425f9946 0x1f841a689e701de 0xb6660f86f884c7) (w 0xb6418cc38f1591 0x96612c8197000e 0x219c415820b0099 0x24143ef8393072a)) (q (w 0x18c415440f8942 0x1f7c153820b009a 0x24840d684a1120a 0x245c12c888303ea) (w 0x227400c810d000e 0x65c47789290772 0x18e5e48866809b 0x6b42078605009a))) (q (q (w 0x96444181f51242 0x65c47789171252 0x1365648019000e 0x13a412ccb650db5) (w 0x331405a8756881f 0x14c174847100ee 0x7dc26b40b5835a 0x6b420783250412)) (q (w 0x13a405a83fd01a6 0x30ec2b0892f0942 0x20ac1dc80d3113a 0xe4c1ca888310ce) (w 0x241446e8007071e 0x13447789170802 0x7d44908019035a 0xb6442540b5832e)))))) (q (q (q (q (q (w 0xf4406982e51106 0xdfc433813b02aa 0x1d743528709140e 0x640d684e90a06) (w 0x7ac26288410d62 0x18140fa8921016a 0x6448b84a1000e 0x2b24026819711de)) (q (w 0xe341c58810800f 0x204c1c88850809b 0x15d44dd404d809a 0x65e2cc824c816b) (w 0x21620f5ca211772 0x7d63e4881b12a6 0x17dc07183b910a5 0x121c61b82cd0716))) (q (q (w 0x12b45548019115a 0xb6600386370af6 0x127c5d78ccd0099 0x38c43d80190766) (w 0xb6443f883310fa 0x13631b80190bee 0x1344428aa91889 0x13600384ad0af6)) (q (w 0x28845dc81971049 0x2ebc430879d0722 0x641d9820d07e2 0x81447c88d70faa) (w 0x208a0cbc845123a 0x1f4442f8cdf0722 0x22a216cc8f511aa 0x30bc2a183958e02)))) (q (q (q (w 0x20a440d840f8aaa 0x219220ac2050bee 0x10541c88859081e 0x103e10285f701c6) (w 0x1acc66686910101 0x13a44cf84c7099a 0x10ce24f85f7035a 0x123e40d839110b1)) (q (w 0x123c2198535081d 0x1acc4cf84cd098e 0x127c27484f1199a 0x8141d98baf05b2) (w 0x640d685f701c6 0x103e4e08cc885b3 0xe4436f88630102 0x255466f83b3175e))) (q (q (w 0xb643ec88d911fa 0x20600c8197035a 0x33344188391101d 0xecc24f820d175e) (w 0x1ecc41d88471086 0x640cb8081107e 0x65e0978bae8103 0xb6628580d314e9)) (q (w 0x202247c0a71395 0x108a040c04d0c6e 0x1243b084b5954a 0x81466480950e02) (w 0x1243b384b48993 0xe44416804f0b52 0x143c2aa84c910d2 0x1c00c84031262))))) (q (q (q (q (w 0x2ebc3f188df1212 0x12d649582050766 0x250c18e85e91581 0x13a466486ff0e02) (w 0x141c22087348993 0x16a4028875d0ca6 0xe44416804f09af 0xeec25a84c910d2)) (q (w 0x246424f84e9077a 0x237c4848007080a 0x8141d98baf0fc6 0x15ec4958019035a) (w 0x1340408923109a 0x13631b8007095a 0xfbc39685dd0a55 0xfb42d18ab4809f))) (q (q (w 0x12b42ba8aa90a56 0x1694201408187de 0x2042e7804f008e 0x1c256804d0aea) (w 0x1f5446b83f08103 0x2644569879d108a 0xe0a25ac5f70f22 0x175c0b18a9b054a)) (q (w 0x14ac0bf83ab0b46 0x15d40278403015a 0x2ebc18d83ef095a 0x1cac3ce86e50766) (w 0x13400383cd0102 0xfbc2ba81bc8103 0x1360268081000e 0x2f3a040c637090d)))) (q (q (q (w 0x18dc04081d5093e 0x160425685ed0032 0xb32040c007009a 0x83440a88530722) (w 0x13c4359811d111a 0x2f3c24f84e90772 0x173c24381ad186e 0x17b400c86370102)) (q (w 0x1c0268581095a 0x11040578a528103 0x225424f84e90a0e 0xef41dc83bb0f7a) (w 0x1c243ac8ad307a2 0x1e743cd81ad1322 0x20439584870f22 0x17dc00c8637080a))) (q (q (w 0x1342c084ad0bda 0x123c47f4081800e 0x1c0437286a507a2 0x133c2858c550f3a) (w 0x17b4622416381a6 0x1342c08081095a 0x15ec554404d800e 0x136317804c8103)) (q (w 0x2ec4d680ef00d9 0xfbc211841d0082 0x11c2d240418aea 0x2ebc4a98814808f) (w 0x5fe1d98ccd10a6 0x1efc44a849f01c6 0xee42fb8019112e 0x6f662288ad186e))))))) (q (q (q (q (q (q (w 0x13408684030082 0x12b431b80810032 0x11c0274041800e 0x2040208569037a) (w 0x10600384ad0c6e 0x21445d780430f25 0x38c1d9849f09d2 0x6443d887d10fe)) (q (w 0xe5433b40478bee 0x1f444888cdf185e 0x8142fb88f511aa 0x9340218824809f) (w 0x22ac5dc88610b32 0x23e448f84b5041a 0x10e10287d511ae 0x1160228a170215))) (q (q (w 0x267c26684c7082a 0x13a416c84f10d66 0x13c02181ad093e 0x6408683b3175e) (w 0x2eba021c2050bee 0x24744aa83b3008a 0x13408680470086 0x1c31b84ad0032)) (q (w 0x11440740438082 0x127c2748baf023a 0x211442181ad0766 0x64026810d0086) (w 0x254c12040438c6e 0xecc24f8851175e 0x1eec43e887f01c6 0x17dc256801910f6)))) (q (q (q (w 0x1d3c4124047800e 0x28c175886118be 0x23e43eb83f5041a 0x13c10287d511ae) (w 0x13c40fa84328103 0x204071849f05b2 0x641d9804f175e 0x1b7a027c2050bee)) (q (w 0xecc2198baf12a6 0x247448987db12aa 0x11c02788d911fa 0x10c29a84ad0032) (w 0x11e31b8041000e 0x2b3c1f584770399 0x20c4613880f098a 0x8345d7811d133e))) (q (q (w 0x6b41d9849f09d2 0x21144218833108e 0x11c41f87b31076 0x18dc00c80070086) (w 0x29fa021c0410bee 0x4341e6804306e6 0x1c02084ad0032 0x1b401589ba8087)) (q (w 0xfbc211841d0176 0x17745838c608057 0x14ac1b985d70b62 0xac2018c73145a) (w 0x11e256857507de 0x43400380410086 0xbc2021c3cd0032 0x1d743b9853f0b86))))) (q (q (q (q (w 0x317c2d4805104d2 0x13a424f81ad102e 0x20b2027c3bb077a 0x1554287804f008a) (w 0x237c484810d1262 0x641dc889f0fc6 0x81448c83b3175e 0x135c40b4045909a)) (q (w 0x640d68007080a 0x13c4a9882c809f 0x1142b484c910d2 0x12b402683bd0776) (w 0x1f8c46f89090fca 0x2ebc274849f035a 0x24ac10289190766 0x640868007008e))) (q (q (w 0x21340208885079a 0x10631b80431246 0x102021c2050649 0x15d401540418c5e) (w 0x20840034045895a 0x24fc02040478082 0x5fa026c007095a 0x223444c849f041a)) (q (w 0x225443688910f7a 0x13e44b889f0f7e 0x10743cd846d15b5 0x127c27483ef0e56) (w 0xee444f8895009e 0x18dc0268487035a 0x11c00c80410b02 0x18bc00384ad0806)))) (q (q (q (w 0x13c30c8a2c809b 0x24fc02380190c6e 0x1340038041095a 0x58a020c62f0772) (w 0x11e1dd83bd035a 0x1041d98ce7175d 0xfb461e8c22809b 0x27ba027c571043a)) (q (w 0x13e1c6804f147a 0x313c65883f3138d 0x3bc12789c680db 0x15fc6518333050a) (w 0xe340b8408185ba 0x67c41580ed09aa 0x31241e88075031e 0x2041e840bb85ca))) (q (q (w 0xd34502882b033e 0xecc5d780bb1096 0x1c2fb87e10032 0x24d44f2879d0e12) (w 0x20602086f90082 0x1f845f88ca514e5 0xecc5d7838b1506 0x10404088670082)) (q (w 0xcba040c0411252 0x7aa05dc38b194a 0x6450d83f10f3a 0x24a448287df11ba) (w 0x1a62085c0411106 0x83c18984cb05fa 0xc9418f815902a6 0xe0a0a9c6e50d4a)))))) (q (q (q (q (q (w 0x27464c85d50542 0x14340e881850306 0x17942e0861d09c2 0x276c51084c50b22) (w 0x29c0a9879d0f52 0x185c1e689410146 0x67c5d785f7021a 0x1c2bf847b01a6)) (q (w 0x834433882b05f6 0x6446e87df120a 0x1c0204ec0411096 0x2741e88c5f016e) (w 0x20ac0cf80d30216 0xef41dd8baf14b6 0x219c00384a70766 0x24d40408883041a))) (q (q (w 0x23743ef89051252 0x10437c80410032 0x28842c886948103 0xfbc0208935013b) (w 0x28b205bc0070102 0x11ec39684031962 0x1040408007094e 0xc9417482508217)) (q (w 0x23740cf80d307a2 0x6402089050fbe 0x58e4eb8c0c82a7 0x15e40a9882b14e2) (w 0x1c2437283f11096 0x237400c80b70f3a 0x2041f789050fbe 0x27205bc041000e)))) (q (q (q (w 0x237400c83f10f3a 0xfbc49a89050fbe 0x27602080070102 0x219c42582230b75) (w 0x2041f780b7013a 0x220a040c0070082 0x20602080810216 0x38c42581251591)) (q (w 0x333441585f70032 0x2044908935122e 0x20ac59d80410936 0x248449a8917199a) (w 0x1be4020849b0102 0x127c666409d8082 0x20ac085c917016f 0xecc5d7812502a7))) (q (q (w 0x24842fb80e31096 0x10400c89350102 0x2ebc52d8152824b 0x6404089210766) (w 0x494433809d126a 0x27602086f90082 0x1e7417e81ef171d 0x1746188abd006e)) (q (w 0x440a481d70146 0x22c4e3816f02e2 0xe440268c0d07d6 0x20ac5d784c518d2) (w 0xecc4cf83bd0776 0x126c48b84e9199a 0x17dc003810d079a 0x219c0408921035a))))) (q (q (q (q (w 0x24d404e8883041a 0x6446e87df120a 0x296c41540118082 0x24841d98047175e) (w 0x220c10688670102 0x1f7c4828935013a 0x44020801911ba 0x1b2008c0411252)) (q (w 0x20ac26786110b22 0x1c044ae8571009e 0x78443382e516be 0x20449083b3175e) (w 0x445f2884b126a 0xde00c8041000e 0x237466481fd0d8d 0x2dc0d689050fbe))) (q (q (w 0x24d404089211106 0x26a2023c0190082 0x1f842bc8a2b12fe 0x2c942c285a0809b) (w 0x11c3ce87a91442 0x131c026884b07e2 0x245c274899f099a 0x1f7c46e80070936)) (q (w 0x24840d685f7120a 0x4428c80190102 0x1360208883126a 0x20449a810b1241) (w 0x245a027c0410032 0x122a023c041008e 0x13a44cf84c502c6 0x212c2bc8917093e)))) (q (q (q (w 0x20ac52d8867008e 0x17dc1d98baf009e 0x640408921035a 0x1c00883ef126a) (w 0x4601b804d0082 0x4201bc38f0c29 0xc6400840478c66 0x13e24f85b8809b)) (q (w 0x1d6424084c5122e 0x212c17283d10e0e 0x67c008804d183e 0x13602089210032) (w 0x21045648a0710cd 0x13443383a10be2 0x11ca026c0410022 0x13a4283805d8882))) (q (q (w 0x19743978917093e 0xba417083bd0eb2 0x82c19289e90dc6 0x10141c9886700db) (w 0x4448287df000e 0x67c06983b3175e 0x13444189210032 0x2060208929008e)) (q (w 0x1f7c003840500d9 0x640cf80d3120a 0x11c02688831242 0x20403180411252) (w 0x4430283b3175e 0x17ac29340198082 0x12045728010808f 0x181400c86b11056)))))))) (q (q (q (q (w 0x4467280410022 0x1e02086f9000e 0x2422008c5e30c91 0x28ba00ccad30bee) (w 0x1842020c179014e 0x5dc638404d8b3e 0x1b614a8a8880c7 0x20605582e50b91)) (q (w 0x108204ecbe1065d 0x91459a406980d2 0x14c205bcaef04f2 0x83c5d2410b91ca) (w 0x54e1c681ec824b 0x1db20b1c62518b5 0x29940fb8a650412 0x166c10582b682ff))) (q (q (w 0x99412f884a837b 0x1b3c4b1817e839b 0x7461db83b505d2 0x68c4a484cd134d) (w 0x19243288af50bf6 0x2e740fb8209019a 0x250c4ae8a651296 0x7440d68b5f0e02)) (q (w 0x24d40e6888303a3 0x241446e8867113a 0x73631281630fbe 0x75618f80cd0021) (w 0x17a42fc81e18e4e 0x5c4a184cd098e 0x7ae38089a70e6e 0x18442f484cd03c1)))) (q (q (q (w 0x17ec0f0cb9d0c16 0x7d61058a6483db 0x28120e6c6230399 0x21ba106c7e1069a) (w 0x253c52c80d5019a 0xb8437283b112c2 0x182c39b879d05d2 0x102c02c42418bfa)) (q (w 0x1d6424b81170a0e 0x1e743cd823b0cbe 0x182a02cc49f0f22 0x13ac331805903da) (w 0x7dc59a876d02ca 0xc7c18e80d5019a 0x2e0c6638a2e80b3 0x182c3c881658476))) (q (w 0x1b6a0f6c49f0bd2 0xb840f6805902ca 0x16624f81ad05d2 0x6b402c81eb16bd) (w 0x59893e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1040449),(5,139653010686105),(8,983017480915911197966488092676),(11,26598766346968594762637317),(12,210023633379407),(18,257522057164194992526507319301),(19,869295345141883030),(20,13023824702788266934294),(21,70126147119322284827148440),(22,869292046204256390),(27,1139540462862295221),(31,1612345848116297735),(32,2555776746237655846213993910870022),(33,1387164214124421140),(34,9187509983536232071320),(35,13134568224770857787428),(38,1711436584052170797),(39,106390158035981836828803097),(44,772471298567414918956320370855758566377630734428024283142),(45,62870636594534725597626501),(46,7140240105511707274676081808113680),(49,1261056276255940628),(52,70125372288515545213771921),(54,427441510614269046411437111562647818698770),(55,16711630906),(56,257519941175138855090450382916),(57,140203236565190),(64,1582206232097339944674742583238660),(65,8449473580253670703168),(66,515045020690834944425465094277),(74,31435797845041965414219784),(77,1121522213444591750),(78,9371792767341615718526),(79,252563344060155608334577418256),(80,95668115996806),(82,38388006927212796845596708),(84,7140101456227307312058351917121553),(86,127008962584749),(87,12986944728738331762705),(88,127558718431428),(90,136904567234724),(91,27038940069582819687243708848268124998504821096452),(93,1116995524274593965),(95,1010196855010560369844457848877),(99,15827531609519291531283),(109,75264155698216344906809512),(111,1121499123700441241),(113,309521885785522502704942096409),(116,89464347903039054343880729),(123,1396146123604959251),(125,1582191373794443236556237485244420),(129,4612140924325849374761),(130,421964425521693604898524719820097372340228),(131,212949262803023434589264822288),(133,125907236135076),(141,1441187617638162449),(142,38388006895683750492110877),(144,864760953953837120),(146,119989614136321549866778630),(147,136351589875861),(148,7748194942241065255946335701008450),(149,70125113957525223174881433),(150,3252549),(151,563003833450930212),(154,20771337609745775615846075549136060422),(158,25942680003081725013854013281011702741382419578886),(165,10604470301),(168,1062978170491019428),(169,1121499123700539549),(177,2089056),(181,15571132580),(182,6899911046515733536920),(185,1144016568389738551),(186,12986944727638819987479),(189,1144037463540572213),(191,419240837358330313181934381312629085962246),(195,10403119255),(201,119997251088368065889640454),(203,837738256744751140),(209,123315045777652445849600045),(212,26598323548540835773751304),(215,9371954901325375021183),(216,126455314186407),(217,12617996333166656798751),(220,16980582464),(221,869290396399902854),(222,107599010095646715792498733),(223,15053020595190753755202),(226,1387164214527172649),(228,1044962122512515269),(230,77075736389980892097216537),(231,1387164214124494893),(232,170157301932109500653736174942016376086534),(233,1008911880453062808),(234,8052879203663144556274313274114052),(236,4686035995256739479588),(239,9150431840106368573589),(240,34714098371528648029330223711369305666582933979140),(241,169882734321714),(242,136350314733717),(250,1387164214258737197),(262,1116993325049913501),(264,1116995523536298141),(266,864790645600198720),(274,1338772745269375909803418336673796),(278,101167351947416),(280,125906229436456),(281,1144051209113960601),(282,1026919682631073957),(285,3383639),(288,170159130005999198245986421669447245963270),(293,12617969311017995509779),(300,1391663967810281542),(302,8560329690579020873893),(305,136351724249257),(306,12482781239),(320,16020111928430140967780360),(324,123158724812825),(325,8560118009301034123397),(329,27404360062709763976092039114932252269254893764612),(338,128654404575399),(347,13134568225872584187940),(349,139648849395717),(350,139653681873022),(352,71636086715060426458071173),(353,507612242114560930430376452229),(362,1720444884831944751),(363,8486349053453026123944),(364,38388006895661207014055961),(365,8781492448984833564838),(375,58337570675921678262050950),(377,15705350341),(378,60755311621173496046141574),(379,106114751643782),(382,14647012061241271173124),(385,1387138925357015081),(389,7121289990348714778777),(394,14499438109751106387972),(400,11363649242107258019859),(406,6936804533563640979589),(419,828762947891486873),(421,869298094457921700),(465,1144053405721010302),(466,1589822351414583318),(494,1121522213579038889),(495,250093812170447533423001124868),(499,1459208065542299652),(500,1044961018974060678),(502,15369609417),(511,179227241021511),(512,1638599),(515,871613154393576503571420618821),(519,1391648022005620768),(530,8449581673792694198425),(539,14942340130748496445506),(540,7121289989798958964889),(541,106115490029721),(542,1917132),(554,9371977408877949911166),(557,163423802475829895813851561988),(562,7969822190145161535621),(563,58489946785110875032990513206867460183),(564,106115154387110),(565,252561531298705554139634515972),(569,1513254010118275088),(570,12913288357382577635358),(575,102816686710941),(588,15385147560757058314260),(601,1387141124380196884),(603,257522660594051107315461201958),(604,7121289988698977632404),(607,12986944727088527310875),(609,15237560095721850101786),(630,2576128492272046993798200480104454),(633,1648378493627318318),(634,17047486687),(635,15034212510),(636,13208359707966274592838),(645,1711437685778554909),(667,119997251088368065889673222),(679,15237406969484752117785),(691,127006882062505),(710,130307900014779),(720,269902968788186869195566759980),(729,1139531665762648237),(734,9187518980838405775524),(739,1648386740300103726),(748,101167352029347),(752,1117002665797935145),(758,1121523865061089449),(767,12483289143),(768,63144577091456966753701091441725644806),(777,9335174019112565645460),(792,139104932053056),(799,136903694672041),(800,2028404381750012634529708617285636),(801,14352044320389790793794),(803,1825580282690812405835944039596036),(804,14647012050793696116740),(806,14794766178158820032578),(807,14610172612439680614406),(808,15089733908562725355524),(809,15089787958356128956422),(810,2398342471100536193044),(811,1040434329870999715),(812,3481897),(813,3514653),(815,3547417),(816,136901479964825),(819,3219725),(821,3350797),(822,1062181872851422762905601449992),(823,1711436584387567645),(824,128451984121095870547787811),(825,14794640053176776130566),(828,4612235514213554298921),(829,3481959),(831,163418362088262686699541282820),(832,3252501),(834,15237474527328661594185),(835,3252503),(836,93546062451159088094922321490890741448934485527674884),(839,3449113),(841,1338770269086955154129675729649670),(843,3219739),(846,3350811),(847,3416349),(848,2531613),(849,14499618272979467206722),(850,3547421),(851,8707705475438841536675),(852,3514711),(853,3449161),(854,7121289984300931088537),(859,8117414157133615825029),(860,16711753912),(861,103366442524829),(863,3547433),(864,3219755),(869,3481901),(870,3547437),(871,517249968874847473924858423823256049025030),(874,3350833),(875,3252551),(876,3350847),(878,1121515067961434281),(882,3547445),(883,3383607),(885,3449143),(886,3547447),(887,3383611),(889,3547451),(893,1860056471669530677),(894,10404368998033204142101),(900,3547457),(901,139648849444990),(902,22972247214591635689095172),(903,15237839367827148701783),(906,136351791104054),(910,4538385488073688784932),(911,12618144960201368461385),(913,129208187396292),(914,33551602663466231138893870),(915,14610298737421724516418),(917,14020647018234045784189),(923,37783433354953237272592409),(925,13134568225872583958569),(930,4612172439626294001684),(931,125907840114851),(935,842268248611356806),(940,3514721),(941,7527136376017900625984),(944,3416421),(945,3449189),(946,309521885859327508243240263716),(948,3383655),(950,419240837358325359305714266051415610802180),(951,846773498580123788),(954,119988322805688494725439494),(957,4605276767211846636697727248446603419751333892),(961,563017030208028722),(962,229256362475570),(963,101167351980185),(964,58337570702943275355152518),(966,85838345315541998721253396),(970,119997251088368065554096134),(975,3137845),(976,8707854107422362206348),(984,89464347821972611783745544),(986,1616840650576674838),(993,26598323548540835505274888),(998,2398315447853504561184),(1001,1582191373794258791633498526580740),(1012,2211045117290069552543043246432293),(1035,26598766346961997491544072),(1066,2150175607069896720337866078683142),(1070,118761014403205),(1092,123616244075262640916799494),(1097,869292046472691846),(1106,29319919527920164951162950),(1107,4612122917624928198726),(1108,1441205211434917905),(1112,136904701575352),(1115,435579043897361967706576557386363226685446),(1120,8523265057397478129798),(1129,869290396399935622),(1138,15906676909),(1149,972890232608497812),(1153,139654687867004),(1155,10330573015638824132616),(1157,139102986403884),(1159,1139531664890232896),(1181,106389051204313617468227613),(1182,99517145063558),(1184,193133457167108237248782532614),(1185,3416373),(1186,208915598770235),(1187,3449141),(1188,2150158270771006118228631549427716),(1189,169328482099220),(1190,106115154485405),(1191,169328750534692),(1192,3481957),(1193,972880335460343942),(1198,3416445),(1199,176480005865580),(1200,169328750534676),(1201,3121461),(1202,1387164214124494889),(1203,1121522212907851940),(1204,136904567005348),(1206,1387137825644060713),(1208,102816485245085),(1210,255045572327589054522597621764),(1211,10330793722806957973526),(1212,227057339220018),(1213,4237311749177054565397398149657968363318591492),(1214,101167217803417),(1216,208923115102330),(1217,11400484171913575448596),(1218,125906229436550),(1219,3449175),(1220,1630311),(1221,3137847),(1222,71333560125763489614766213),(1223,127005942538403),(1224,3383679),(1225,37782916828106973113630756),(1226,129757741351045),(1227,1121526064956645539),(1229,129757741351061),(1230,228702781046816),(1231,37783433305411993916342304),(1232,136904768422041),(1233,136904768397465),(1235,4612172457769041264672),(1236,127558718529700),(1237,2150158270771006118235229424582662),(1238,1031427680908771462),(1240,3800421132487614603289),(1241,105563988983872),(1242,129757943210185),(1243,589382020818824303714407374620712511971334),(1245,127558718398628),(1246,125907571646628),(1247,125907571679401),(1250,97318120980524),(1251,16644325508),(1252,3416365),(1253,85838345315523856779345932),(1255,1121523864054440089),(1257,846777897163497635),(1258,1121499673590669460),(1260,828762948092846230),(1261,208915733127260),(1262,136904768561336),(1263,1607853794636169308),(1265,208915598639163),(1266,1711437685778587693),(1267,828761848581095558),(1268,2398315446753187594260),(1270,846776247359012997),(1272,846776247359135892),(1273,1139510223138218132),(1276,3763460089245669244944),(1277,6288121436927327965241196398657558),(1279,8560118009301034098824),(1280,15839568073),(1281,136902688047273),(1283,129205234262189),(1284,1031445275444060308),(1285,6085460710890110692861538700902412),(1286,1711436584656273453),(1287,156683964022804),(1288,103366643687583),(1289,26598766324441800062976008),(1290,31435650307131915578294289),(1292,208915598639155),(1293,1117018063993380901),(1294,4538367472023697268772),(1295,846777897163530403),(1296,208915733127276),(1297,1744450650320982405170890815881220),(1298,129208187412646),(1300,129208187412678),(1301,127558718136453),(1302,127008962584740),(1303,311984466093463846764452904966),(1304,89464311009554755215458312),(1306,208915598770275),(1308,129205167038621),(1309,1387141124380270633),(1311,3514649),(1312,71334187369106840803901597),(1313,101167352062115),(1315,84628386370159656615223316),(1318,3449129),(1319,31434469602905265302405128),(1320,127005942538409),(1322,103366442524825),(1323,980486293957030778804621639746),(1324,14462598659850004201478),(1326,13208332683068834390054),(1327,100616656593046),(1328,614084757342382404476081512601),(1329,169328347611155),(1330,169328482099236),(1332,37783433354957087979618340),(1333,37782916828106975730884644),(1334,5152197557981082816339049771278437),(1335,812120101421584147896101642248),(1337,842272647731773588),(1339,17047724158),(1340,1396146124611698710),(1341,4612235508163019046932),(1342,26598323611591230288461832),(1344,628940037776913478527738871934),(1345,103366643785891),(1346,1144014369366483003),(1347,12148088985),(1349,8671001142324062691491),(1350,89464348038150891455676424),(1352,12617996333166656675865),(1353,4686036000204541804589),(1354,90673421170501635002310673),(1355,89464347758918368374235141),(1356,84628386437713650757304337),(1358,13208332683067894841382),(1360,136904567005353),(1361,38387896273766103391068230),(1363,1121499673590669476),(1364,1121523865061089461),(1369,136351589900328),(1372,262470492148165809933201719312),(1375,2398315445104255696916),(1376,1022608598670229541841816715351),(1378,128656552230976),(1381,1117002661502328841),(1384,227057338966066),(1386,688333048816540419273290604562),(1387,41375933497942003888624442259685523548),(1388,1585320401054588960),(1390,869298094457921684),(1391,1261056276323049479),(1392,13134568226422339739683),(1393,14462819353825609121798),(1395,89464347776934416151093256),(1397,129758144053359),(1400,842272647731642501),(1401,1860035030454681622),(1402,980563363679120083354257047618),(1403,564532698138107373520033136656),(1406,1441187617638129681),(1408,628911625031406149845175746576),(1410,1071984270166646947),(1411,1071983718397567139),(1412,37726371496548079471665006867458304745435018952710),(1413,136904768413849),(1415,139654688407705),(1418,75262716644993219815514176),(1419,3121481),(1420,1121496924677243028),(1421,107599010100150317097525289),(1422,169882935853115),(1423,208915598630941),(1424,49186486619650446055040655561557450760),(1425,209460522270756),(1426,14093884496544365551703),(1428,5152044032257279179542126351687710),(1429,31132533327438582426968072),(1430,2892057),(1431,257519941175138855090450382856),(1432,842272647731773593),(1433,309521886043776935682948923472),(1434,1764762774112797123438590556241924),(1435,208915598680155),(1436,84628054184646193965113349),(1439,11363649242107861958661),(1440,1121499123700572329),(1441,9887797121270665052173),(1442,255037713387289228518418022425),(1443,2892105),(1444,255046177048825342514161827862),(1445,84628386433217747979804692),(1447,100617462030499),(1448,1044961021121700003),(1449,118757188673605),(1451,16711491737),(1452,169882734575666),(1454,38387453524891685003911241),(1455,1441205211434975257),(1456,1387164214258737193),(1457,106389051217826614904102941),(1458,1860038329056813126),(1460,1711436585126076507),(1461,12618469214426132832278),(1462,84628386370166254490329113),(1463,129757943210201),(1464,1720444884026638427),(1466,982954919263072627079889969158),(1467,982954919004692093314195931142),(1468,990910678431932569),(1469,1582216129874555527191914881269764),(1471,869295345544568996),(1472,136904567193764),(1473,240189082819574328067079929862),(1475,14020912673430744506413),(1476,106390084249006641569308697),(1477,973114565064546966433114931204),(1478,1582191373794258791636246970105860),(1480,136905037226185),(1481,1582191373794627758048966672064521),(1482,1040432681274515600),(1483,4612140932570844381229),(1485,12618036868861905264713),(1486,208915598762029),(1488,7564011842069960360093),(1489,107598382910851808959569961),(1490,982954919004746136508650536964),(1491,107605761608481292780216356),(1493,435579043897361967706576557386363226660870),(1494,980554900165229994934651846662),(1495,1523770),(1496,7969822189595405746312),(1497,140203303690406),(1498,871613154393567495822410063941),(1500,208915598762085),(1501,15369543787),(1503,84628386370159656816549908),(1504,1121523315305275561),(1505,108312969625734),(1509,84628054328772927114387461),(1510,84628386370172851560062996),(1512,16710893632),(1513,136900070375488),(1514,136902083592256),(1515,16711139392),(1516,16711123008),(1517,866596112463541223880080810014),(1519,1121526064956907684),(1520,1144013822497169534),(1522,125907571744937),(1523,70126146975193350909526149),(1524,68626101276831692108021158116906950720),(1525,304564685535939171768556896278),(1526,37782916796574630708518941),(1528,99516675170438),(1529,11363649242107862163476),(1531,1720444885033402462),(1535,980563363679120080605477978178),(1537,100616656593040),(1538,106389051208817216156344337),(1539,101167352111273),(1541,12618144956902229598230),(1542,136350314766485),(1543,136354811158693),(1544,136345952133193),(1545,107598235323386771469148165),(1546,386607625975242043053318344109611473346572),(1547,12961453738225985678134984434667036678),(1548,208923115102300),(1549,89464237222583958203867144),(1550,1603406818917769252),(1552,842272647731814548),(1553,16644915404),(1554,136904701305001),(1555,129208119943341),(1560,517250301749810843667535316035428029693958),(1561,1711436585126076493),(1562,1711436584656314445),(1566,129208187396260),(1567,12953501750),(1568,13540261456164526620678),(1569,84628386437713650757320721),(1571,980486294067751773994257760301),(1572,37783433323401100503883788),(1574,38388006913675606127575060),(1575,1062977070777671843),(1577,13134644787066249257001),(1578,1878069770264682516),(1579,812120101421584147896101838865),(1580,136904499511396),(1581,17114792032),(1582,16644030560),(1586,15906472109),(1588,102815948365981),(1590,8707800064226497896588),(1593,136904768544952),(1594,1116981778567078037),(1595,16644940005),(1597,136355348316333),(1598,16644939820),(1599,1121502422705283236),(1600,129757741424773),(1601,1116985073611890761),(1602,90673421260580225223573545),(1603,4612172460517820334109),(1604,11437229051169768382483),(1605,1117019713530421380),(1606,238048227270692),(1609,89464348029142592689324040),(1611,11806353092075116109849),(1613,846777347407552660),(1614,1387137825308483604),(1615,824258248618221716),(1617,136351589933221),(1618,136351589965989),(1620,65288783422205408773832849),(1623,14056905430107817541668),(1624,136354811256997),(1626,65803925462006429344747210160036397088),(1627,1116992224263086229),(1631,4259615216634621960670646817851614657538818054),(1632,1876169),(1636,1441187617906696224),(1640,103366643802279),(1648,1139513522411446436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472020 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a439384c7133d 0x5960d6831d0f2a 0x125c08b840b08e5 0x28bc351817d0e62) (w 0x1d642838503098e 0x1b6c371823b147e 0xb84155885502ca 0x165c24f81ad05d2)) (q (w 0xbf40ea41658b3e 0x1c9c2fd8af483ab 0x250c4ae81d503d7 0x5945af80170e02) (w 0x127c02c85970b3e 0xcdc30b8379122e 0x24d41068883035a 0x212c3ef890511ba))) (q (q (w 0x131c1d889aa83db 0xba41708855133e 0x7de2cf85970bfa 0x250c4ae81d515e9) (w 0x7dc5af80170e02 0x9042cb8917093e 0x6b40f68baf0bfa 0x237448287df18b6)) (q (w 0x219c49a820d1106 0x73631181cd1096 0x73202cc24100b1 0x7dc0b241cd8c4a) (w 0x2f944774165835a 0x175c0a841ed8946 0x140c2708c3d0c3e 0x18443cd875903da)))) (q (q (q (w 0x67c2b98c5b099e 0x15cc2964151844e 0x89c0a8859103db 0x316a0a8c82b126a) (w 0x1f7c0a8888303a2 0x24d444e88dd120a 0x45a0a8c867039a 0x14840fc840d01f6)) (q (w 0x154c15b802517da 0x269c17082e90946 0x1d8c3ce865f033e 0x166c26786110f2e) (w 0x34404041d18a1e 0x3fc24f8b4b022e 0x197c46e81d1122e 0x269c1708905076e))) (q (q (w 0x133c308879d033e 0x24a462d882b0b36 0x734433893502a2 0x127c48b4081913a) (w 0x7de2708b8903a3 0x20449785d10c3e 0x133c308879b0eb2 0x166c0e6882b18b6)) (q (w 0x24d40a8892910ce 0x212a040c6230c4a 0x2582040c0810c4a 0x26720a8c9e312c6) (w 0x133c02c8c5502ca 0x166069819f093e 0x3172058c2f30161 0x24d4131888300b2))))) (q (q (q (q (w 0x1f7c04083370c2e 0x219c42588dd120a 0x188c48b81cd1056 0x34c4a540598c4a) (w 0xe2c0ef8a728103 0x24820b2c3ad175e 0x2ac3158a7d093e 0x16415386551282)) (q (w 0xebc18789050fbe 0x87c0b241cd8762 0x77e4c1894a82cb 0x8844c68ba118f5) (w 0x20ac1c88c69138e 0x3fc24f81df01a6 0x18ac49082fb122e 0xeb45d781651106))) (q (q (w 0x59644e884b00b2 0x185c106c1ad18b9 0x290c4e3416582ca 0x87c19980ef0483) (w 0x25d4497421f869a 0x133430f89790ba2 0x2bc28484e109c6 0x1d641e889410166)) (q (w 0x1e443ce879b0e12 0x16448287df054e 0x24a2126c49f126a 0x1f7c0f781ed12f6) (w 0x164449088dd120a 0x25d409741ed8c16 0x138430f85d1125e 0x1c0c1e88941015e)))) (q (q (q (w 0xc7437189470eb2 0x278c26684c703da 0x73406a80cd049a 0xebc1d88917093e) (w 0x8445d785fd061e 0x24143ef82a71056 0x212c0b2821f1106 0x18ac490893500b2)) (q (w 0x29c0bc876c839b 0x272c3c683110036 0x1b943528325063e 0x1e3200dc2cf01a6) (w 0x1b8c32d89cb0082 0x6c3ce8a19063e 0x54438083d1059e 0x73406984cf18aa))) (q (q (w 0x1f7c30b862b1242 0x220c19b88dd120a 0x1644258165043e 0x188c30b820d126a) (w 0x31944c6401b8c4a 0x266a020c2211742 0x8243ca405991ca 0x31042e3416583aa)) (q (w 0x5dc48341cd88c6 0x7b6102827a83ab 0x179c38087610a4d 0x8042cd80e3192e) (w 0x228c2cd8944841b 0x84646388cd10ae 0x87e0d0804f1185 0x2c3cd87f70eb2)))))) (q (q (q (q (q (w 0x2f4431b84cf0a16 0x1024248424d919e 0x126c46188bd09d2 0x149c1ad85ed0d72) (w 0x29942f5888b014a 0x8ec3728763039e 0x82c3c8879d0f2e 0x28ac463859b13ca)) (q (w 0x156458d42518afa 0x168c2d78ac484bf 0x9a62b782638a56 0x26ca13ccb9d15e9) (w 0x18dc465428581d6 0xa4416f82b0852b 0x1a943668a95027a 0x166c2fe860f0f3a))) (q (q (w 0xa465ec88ca827b 0x243c46684cf0279 0x684242837d1146 0x22fc45d8295118a) (w 0x39c3fb80c90f8a 0x76c41c80ed1032 0x7a442b88c71366 0x26cc10e82190656)) (q (w 0x4f60f782150066 0x232a10ac2171365 0x168c562421d8ade 0x874155c3ed136a) (w 0x131c27f8cbe843b 0x28844ed8b9d0892 0x1e5c36d89910bee 0x86c42b8bd5128e)))) (q (q (q (w 0x2efc54c81991366 0x1f1445f88bb0946 0xc943718a3f0066 0x32409e887103de) (w 0xb3431b88c4859b 0x2c3a166c8390fee 0x87445e82cd0c4a 0x876465862f119a)) (q (w 0x872166cb4b1185 0x2a4210ac033042a 0x31345ec421d89d2 0x7bc4d9821310ae) (w 0x4f443880330192 0x232c10a88c717ae 0xc665eb88ca85e3 0xa02148c6050521))) (q (q (w 0x1440d58145018a 0x1b1414b865306f6 0x193421b81bf0d36 0xc3c1e083c3098e) (w 0xa5446240c58bee 0x1d1422480c4828b 0x1e5c0a289db1772 0x12cc36d89470dde)) (q (w 0x38463487f71146 0x1f1445f88bb029e 0x76c15388390192 0xa540d740c5919a) (w 0x185c14880c501e2 0xbc411a82390632 0x854463803303de 0x3c2062c13d10e2))))) (q (q (q (q (w 0x31a414240f18066 0x6be1f5843c828b 0x1b943b180470639 0x166c4f2879d0f2e) (w 0x8560d383d0808f 0xe44469829b0701 0xa8417782c6846b 0xa1618781ce8503)) (q (w 0xa461cc80ed02e1 0x183422484f90b41 0x16bc21e42958c16 0x13a424b42978b46) (w 0x2c30b8bd685df 0x26c446442f18c6e 0x30f419380828633 0x14ba041c56f0bea))) (q (q (w 0x15bc04182f3130a 0xe9402740838f8e 0x206444581a101fe 0x127c26284dd0c26) (w 0x231427482f10fee 0x163401b431f8c6e 0xcae1df88a3071e 0xd0458c81e71785)) (q (w 0x114401b432f86a2 0xefc19588a3087a 0xc7c245832f1116 0x1f1c46686311186) (w 0x25746218c30806f 0xf143a087390cbe 0xc7e2748493078e 0x127c3e288bf1176)))) (q (q (q (w 0x222c5eb88c301fe 0x231c01b87c7065e 0x1fdc31b88c50106 0xc7c5eb432b85e2) (w 0x1f1445f88bb01fe 0xbc43fb849f118e 0x143c2b188c8863f 0x8ac42b859b15ae)) (q (w 0x2c640f385511366 0x222c1a883411552 0xcac24584c5063e 0xdc31b88c51186) (w 0x1e4201bc083118e 0x2944f2850f17d2 0x215c5eb85f709d2 0x79c2ac89b30456))) (q (q (w 0x26141a08839118e 0x12b44f388c5117a 0x7bc1a887c70952 0x2962f7849b1632) (w 0x128c1a8870f0f21 0xbc627482f10fee 0x31606284891701 0x2f6406280a51185)) (q (w 0x2961a8856f0bea 0x231c4f282f11185 0xd4435c80a5117a 0x215c5eb8bd117b2) (w 0x31631783a7014b 0x314178c3bf1115 0x228a062c8a317ae 0xbc45eb431f85e2))))))) (q (q (q (q (q (q (w 0x9444d9432b9146 0x2752128c35b1486 0x21c409ecaa7027a 0x33456a425184a2) (w 0x128c5df81291886 0x14413d88bd0aae 0x26ac0d582e70e56 0x84413c8b9d0d0e)) (q (w 0x19643cb83c30782 0x13342638991147e 0x1b6c37186e1128e 0x7f451d830f03b2) (w 0x94441c813d10e2 0x2f443e288bf1176 0x215c5eb8bd90bee 0xcdc062862f1146))) (q (q (w 0x309441c40c58656 0xadc2f588c904be 0x1e5c3728763063a 0x166c4f2820b0f3a) (w 0x15bc0e48268827b 0x168c1518aea8393 0xfe41798aa31366 0x472108c56f04c6)) (q (w 0xff410842518342 0x4f446381c91192 0x22f4461840109d2 0x2f4442b8bd90bee) (w 0x2c3fb80c517ae 0x9a209ec6370c4a 0x1cec5f441c987de 0x27943c887970ec6)))) (q (q (q (w 0x13a40e488c70b36 0x1b7441c857b0bee 0x2f6409e88c3095a 0x4f65eb8bd110ae) (w 0x2c3fb849f1185 0x18944388bd1027a 0x14e450a413d8c6e 0x1e940bf833d164a)) (q (w 0x1d044c386e50dda 0xc342fb83fd092e 0xf1c07f849f09d2 0x262c19e417f878a) (w 0x15342e0823d164a 0x10040bf88c90a8e 0x1f1445f88bb117a 0xaac07f830d0bee))) (q (q (w 0x258c0e7417f8ade 0x231c0bf88c28393 0x4f4445830d1526 0x2f5c5ec8bd110e2) (w 0x18dc312800b0fee 0x3064627413d90ae 0x3bc40c89b3099e 0x17cc041417f81da)) (q (w 0x8461c680ed0d76 0x5fc3ce865f0599 0x36c18c417f8192 0x230c45e82271072) (w 0x17cc2568c730666 0x84440c817f0106 0x4f45e88bd90ade 0x189400587f7018a))))) (q (q (q (q (w 0x87a041c3370c6e 0x1d6400587f7099e 0x20e20bfc9e50f36 0x1aec0a985f3006e) (w 0x5fc40c838d01da 0x2f645e88083118e 0x1fdc062885717ae 0x4f431b86250016)) (q (w 0x20e052813c806f 0xde04180371115 0x169c16383010e9d 0x20e3e38ac50eb6) (w 0x21740b785f30459 0x26cc044808309b6 0x2c6348391028a 0x1ad464940838c4a))) (q (q (w 0x15c4b48b65118e 0x8f40f3855707fa 0x290c1a088c91072 0x230c3fb89b3131e) (w 0x2ffc06a8ba4814b 0x1b6c3c88961063a 0x25a446340c5861e 0x1c9209ec1ef040a)) (q (w 0x161c59285a10a1e 0xf0451089791186 0x1b6c4a389910f2e 0x76418e84cd098e) (w 0x22ec31f8839027a 0xc3c15385f7117e 0x2c5443880831146 0x18dc5e88bd7006e)))) (q (q (q (w 0x14ec464414597b2 0x25e42488ac1164a 0xc7436d823b1322 0x54e274830f0bee) (w 0x2d245b280f90189 0x231c464823d07fa 0x271451585bd0516 0x54c0f7813d1072)) (q (w 0x230c45e84e9014a 0x126c2f985ef095a 0x21c404188a3028a 0x1f1445f88bb162a) (w 0x189400587f70bee 0x2f445eb8037054e 0x2062041cbd90c6e 0x18945ec8083049a))) (q (q (w 0x1141b98c728107 0x22c2022c56f137e 0x230c4d888c901b6 0x222c41c837318e6) (w 0x29645e800b0fee 0x114052899707d1 0x2c3e3856f0b62 0x26ca022c31b0c4a)) (q (w 0x206463483910082 0x18945ec89c5049a 0x4a2020c037054e 0x264432c8a310242) (w 0x1b8426684c70b26 0x2d840ec89930db6 0x20e4102855900ae 0x22f417888a30082)))))) (q (q (q (q (q (w 0x2c3fb85f71176 0x231c445830d0c4a 0x2f5c01b8083008a 0x1165ec863717a2) (w 0x2c02083730d71 0x18dc041831b0c4a 0x20c5eb831f008a 0x1061c58a828017)) (q (w 0x1044d980ef13d9 0x2c438831f0716 0x2e041803717ae 0xde1bf82b90705) (w 0xf140808517182d 0xcf42a08a31078e 0x1b8437387690cb2 0x91c186831d0db6))) (q (q (w 0x3a2020c3fd0aae 0x13f420b40458aae 0x20e39c87190922 0x45a052c0d31695) (w 0x29a2062c0530356 0x36e4c9871d0bd6 0x246a074c00b1195 0x111c29441218036)) (q (w 0xc8a09ec59d056a 0x277a0a2c20b04b2 0x25220a9cc530b36 0x19fa0bfc1f103fe) (w 0x33453142118496 0x124407c846a843f 0x4943ca422d8926 0x183405f860a849b)))) (q (q (q (w 0x9663128932817f 0x962131c0890d6d 0x18e44644259800e 0x269a12cc92f04b2) (w 0x193a134c59b05ca 0x1a8a145c9410326 0x1334263869700da 0xeb452c8107166a)) (q (w 0x22a41d883af13c6 0x28fc3818797022e 0x1b6c37189470dde 0x29f406680d50bfa) (w 0x6a2036c30f035a 0x9e2083c4a300ae 0xc3c1bd427982ca 0xa6c0ad82c68547))) (q (q (w 0x2f9a11ac8d3046a 0x1dd419242ab80be 0xb3609287268573 0x278a178c4af0849) (w 0x4d61d883af026a 0x1e12023c20b008d 0x35459f43018a36 0x2a60d580a88633)) (q (w 0x96218fc0571519 0x156c12c432b8ac6 0xde62e88258865f 0x9621c7c54704b1) (w 0x152412c43938a9a 0xe962a58258872b 0x9621d3c56504b1 0x15b412c43ab8abe))))) (q (q (q (q (w 0xef62b582588773 0x9621f4c55d04b1 0x172c12c425784ae 0xfc62e9825887db) (w 0x96212ac25504b1 0x28b412c425b84b6 0xfd6582825887e7 0x962201cb0704b1)) (q (w 0x1cc12c44099182 0x102e512825880e7 0x96220ac65704b1 0x2b412c441d984e) (w 0x108e5e08258815b 0x9620d8c5350361 0x294412c44259916 0x10de5ca82588867))) (q (q (w 0xb5a12ec25d04b1 0x159c12c42d78a6a 0x114651482588883 0x962235cc2504b1) (w 0xe145d742599766 0x1894003870a88e7 0x1f84006800917a6 0x362fb82788013)) (q (w 0x1a2007c009001d 0x1a22034c57f08fa 0xc7418c85fb03f6 0x2e1c50c860d0c22) (w 0x222a18ccbb9043e 0xec511447b987e 0x12061fb8c6c8077 0xb2c14d80850141)))) (q (q (q (w 0x5240ae88930586 0xe4422684530112 0x2405040858012 0x576004874e8143) (w 0x1e22161c00905ed 0x2444942f78012 0x10260048408890f 0x24f2244c00911a5)) (q (w 0x24016448f8012 0x26e004809a805b 0x6ea259c00917e1 0x244f341bb8012) (w 0x132600489ac896b 0xbd2265c00912a5 0x245e142f58012 0x13be004898489af))) (q (q (w 0x8d2140c0090501 0x13a412840098012 0xf5466881ba846b 0xd1612b834484a3) (w 0x24921eac05314dd 0x42405044f18c4a 0xdac1a3802c89f3 0x4540ce80fa868f)) (q (w 0x72c60141198232 0x1960328c02833b 0x13c21d5c3ab1369 0x13c631c88c5000e) (w 0x45a27ec4ef1351 0xda452a44ff8d16 0x13c627889208a1b 0xbc2095c36b0255)))))))) (q (q (q (q (q (q (q (w 0x113421342f19312 0x85c26b444d889e 0x15cc2d18c3d0a56 0x145e1a98432889f) (w 0x102228fc4af084d 0xe14198452f8396 0x72e0e58ca88a6b 0xcb229cc34d0665)) (q (w 0xd7409c432d86c2 0x3bc578453b8962 0x6a610281a88a7f 0x5ba166c2cd0b41) (w 0x3c0eb80890292 0x5be1c88c691502 0x1b640b806d129d 0xe4417d898d001d))) (q (q (w 0x16442cd886b18d2 0x2e0c0d98a2e8a83 0x1e5c5ce86cf026a 0xb8436d89470476) (w 0x32d20d9c2e505d2 0x8ec4ae8751173a 0x3f427584970e72 0x229c0d981650c9e)) (q (w 0xb8425181ad07fa 0x2434278891b05d2 0x3f647087e7101a 0x9e42fd8c4703c1) (w 0x250c4ae8165173a 0x3f45af80170e02 0x6b447087e7121a 0x3f640684f10946)))) (q (q (q (w 0x6ce23784cd0a11 0x7bc42789671259 0x7ac3ca8193049a 0x23843f3890d09e2) (w 0x203410f886b126e 0x7860bd80e9000e 0x7bc1118b45109d 0x7845dc892d12d2)) (q (w 0x250c4ae87590366 0x6b45af87010e0e 0x3f443584f10946 0x1c0bd880d126e) (w 0x8bc22a454381d2 0x24dc4b480e9000e 0x29ea22ac0e9000e 0x36a2a2c4cf01a6))) (q (q (w 0x115449685530b26 0x1c0bd80fd10d6 0x2f6c1ea454781d2 0x1d2c176808d015e) (w 0xb3c10f824d0da6 0x1e6c37286ab0eb2 0x2ee4102879d0f2e 0x2be21a84a30aa6)) (q (w 0x7bc05789691259 0x13c447087e70a8e 0x203449b80fd10d6 0x150c074800702f6) (w 0x18c6028940815f 0x31543468753059e 0x18e25184cf01a6 0x87c1fe89430105))))) (q (q (q (q (w 0x301426389491236 0x23843f3890d00a6 0x20e0d684a30366 0x3340a180c70dc5) (w 0x1924351821f01ea 0x250436986d105fa 0x24340d9808305da 0x128c0d688e10fce)) (q (w 0xc6426681e08107 0x1d743a986e512ba 0x7ec10782cf0106 0x25a44968553040a) (w 0x1f9c48684f103de 0x24dc07e886b11c2 0x3a4003817b101a 0x65a041c0af0a86))) (q (q (w 0x213c031882f0a82 0x36c27887e7121a 0x5ec0748007101a 0x116423c816e80c7) (w 0xd4150843d09b6 0x3c0448a6d0ede 0x2ebc0648c690722 0x41c03687c3105e)) (q (w 0x36c2c8806300ae 0x1f9c48685530a1e 0x13c425181ad11c2 0x5ec40680fd10d6) (w 0x150c16e80e9000e 0x21ac22a892d0106 0x3a4003817b01fa 0x3a400389371206)))) (q (q (q (w 0xeb42658bae80c7 0x3a40038937095a 0x20344a580d3105e 0x20e074817b000e) (w 0x2be102855501b5 0x1c0fa808310d5 0x132c417408381d2 0xba42678baf10d6)) (q (w 0x1e5c3678611128a 0x24342788083128e 0x1b7445088e10fce 0x1c49b84ad109e) (w 0x7d40f0408381d2 0x13342fc894312ba 0x2d7c4d387370e02 0x213c36e88a10106))) (q (q (w 0x13c440681ad015e 0x5ec3178939095a 0x1c49b806311e6 0x25740f040c781d2) (w 0x1a844a540f59286 0x150441780d31396 0xeb44a08baf014e 0x1c045af83b7059e)) (q (w 0xcdc1b9826101ea 0x6b43f3831b121a 0x1c278817b101a 0x164c2cc859b01d2) (w 0x354025811081eb 0x4b451783e702fa 0x2d7c0f5813505c6 0x1c0c3cb85251152)))))) (q (q (q (q (q (w 0x1b844a38a3f12a2 0x3f610281ad0dc6 0x35438684c70ec9 0x10c2f483110e4e) (w 0x3f410f831d0326 0xd6c42782050aaa 0x16642c980f51142 0x2434278850f018e)) (q (w 0x1ae447087e7101a 0x23cc0bd862f1272 0x3a4003893700c6 0x2e442d782bc8087) (w 0x10c49683ef0e46 0x24dc03188f30af6 0x24e2021c0e9000e 0x18e074800714ee))) (q (q (w 0x2152063c21f0499 0x3f628485030166 0x50e0e2846b109d 0x65e15e83e90161) (w 0x25740e78bb903c1 0x3fc19e86e91286 0x110411e88a1061a 0x24b415e843f0726)) (q (w 0x10c1958063032e 0x3a4003880d126e 0x20c50941cf82f6 0x109c07f80f50092) (w 0x12b40d784771142 0x73c639840106b6 0x24b415e81ad04c2 0x10c1958063032e)))) (q (q (q (w 0x203448d849f126e 0x13c40bd80e9000e 0x20bc06488fa8107 0x109c02481a90f86) (w 0xaf425681af08ee 0x120411c40f5840a 0xe440458a4108f2 0x21ac16e816f18d2)) (q (w 0x136c0648baf0b22 0x1b406d8095149e 0x15c2ac882f0f86 0x81407a88f3020e) (w 0x246c24f8083109e 0x6b447087e7121a 0x18c0cb892d057a 0x13c40bd880d0636))) (q (q (w 0x1c49b80430656 0x1e5c09a408381d2 0x50c036894700a2 0x127c056892d040a) (w 0x1f9c486891b0802 0x160c20e8baf11c2 0x1c49b832b08a2 0xc742f4827880db)) (q (w 0x3324380894312ba 0xdcc036886b03fa 0x23843f3890d04c2 0xcac2288c73035a) (w 0x1c406831b126e 0x13343818baa80db 0x7d45cb8947098e 0xeb45d7841d10d6))))) (q (q (q (q (w 0x228461e830d125a 0x1b4427842304fa 0x11442058c730be6 0x18c04185830656) (w 0x1f9c47089370086 0x5ec0748007121a 0x133452b404389e2 0x4aa031cad9175a)) (q (w 0x155c597406d860a 0x118422f845d00ae 0x243400388be8107 0x25648286270c76) (w 0x10a07ac6391209 0x3d604a80f50c4a 0x22fa0a1c09509e1 0x5be0d6890d0c52))) (q (q (w 0x1d443d28ad90032 0x254278823b130e 0x3fc1a288908033 0xa2400c849701e6) (w 0x118422f89dd11ea 0x5ee3028095077a 0x104c1f085d70a55 0x65e02b845f08ba)) (q (w 0x1d545fb816f15b1 0x118c38b86ab1322 0x25604a84f108c2 0x10a039c40100e5) (w 0x13c2021c6230c66 0x12a4278416f894e 0x73e25584f08353 0x13c20f0c63709e1)))) (q (q (q (w 0x135427842798c7a 0xa2627d84f484fb 0x74a18cc4fb09ed 0x13ec25d41d389f6) (w 0xef627d84de868b 0x10a0ebc4fb03ad 0xdac0e540438c6a 0x1b62bf806c8397)) (q (w 0x10ca062c4a30189 0xf411243d586d6 0xc7e2ab831e844b 0x24320cbc4a3032d) (w 0x22fc48280070c42 0x117c5b243e98c6a 0x1ae4482441388c2 0x3fc0148ad88847))) (q (q (w 0xd4445f8891035a 0x21dc230845f06c6 0x50c24f890501ea 0xd8e47a84230053) (w 0xd8c3fe83690d71 0xd8e48280f510ee 0x15440388b531149 0x117425880e71346)) (q (w 0x3d443b846108be 0x238c47a849d120a 0xcaa211c14306c6 0x24142be883f0106) (w 0xd8c47188f5093a 0x10d621187fd0286 0x43c56c84130ea1 0x242404a845d082e))))))) (q (q (q (q (q (q (w 0x108c3fe8019092e 0x23d424e890507d2 0x117c0a1836311c6 0x154c47e410f88c2) (w 0x21dc484817b07ba 0x125c07f889101ea 0x127448283e90032 0x1ff4230845f0286)) (q (w 0x65c1c7401991ea 0x20fc041855915ee 0x10d404a810f0032 0x127421187fd0052) (w 0x24404788f50802 0x10c421784290126 0x24140a183e91212 0x28bc00cc36311c6))) (q (q (w 0x20e00c80fa8053 0x1c9a047c0190c9d 0x643e940918032 0x25600c8a588127) (w 0x194a07ac0190ce5 0x640df40fb8032 0x50e00c86a2821f 0x190a0bdc0190c99)) (q (w 0x6414941978032 0xa4e00c85a0837f 0x2b8a1b1c0191355 0x6436743dd8032) (w 0x104e00c88b687d3 0x1db2211c01916f5 0x645c644298032 0x10c600c8af4885f)))) (q (q (q (w 0x2ffa21ac0190c01 0x645c9443f8032 0x115600c8b088883 0xf7a22ec0191111) (w 0x644db43df8032 0x118600c87e888bf 0x2502231c0191755 0x644a4446b8032)) (q (w 0x68e00c81a288f3 0x5fa05bc019016d 0x6455c417f8032 0xa5600c82948903) (w 0x10204fc019013d 0x6409a40418032 0x3600c800c826b 0x2fa145c0190515))) (q (q (w 0x6408c40bf8032 0xb3600c82cc8233 0x24200cc01903d5 0x4520f5c3e7025a) (w 0x314c42741158042 0x1d8c4d1857d0656 0x17f430584978f2e 0x129e31789390b36)) (q (w 0x20bc26784970c21 0x24e445c859b01be 0x24b40f0862f094e 0x4fc065815481bf) (w 0x125e033840882ab 0x13bc19944a78272 0x7a426b44a981ce 0x30f439185a30b1e))))) (q (q (q (q (w 0x1de427944ab87da 0x146c1898978895b 0x133c0ec44bb824a 0x1e5c51a852683b3) (w 0x2994370894712a2 0x5e406186468997 0x7cc23085890546 0xb9c04140c3803e)) (q (w 0x1143d881ff05be 0x1161238057063e 0xc62151c401071d 0x68c61941898312) (w 0x118606e870a863f 0x8e01180210649 0x30f226acbe119c1 0xe6c04e4227844e))) (q (q (w 0x13540b9409d86be 0x27604e88cf1142 0x24e404e8367126d 0x68413c88ce813b) (w 0x5ce543880d033e 0x3b449b83670969 0x12d20b9c173105e 0x1c0c34781130192)) (q (w 0x280c47984a102e6 0x228448d80ff06ce 0x27ea1cdca87101a 0x45c0688049062a) (w 0x12d634786eb0226 0x1d54308893b0345 0x78426784b50f2e 0xba407d80950afa)))) (q (q (q (w 0xed41db83d105ba 0x2d04417886b0736 0x3fc1d688b908fe 0x280c479891b0942) (w 0x23843f3893706ce 0x20340b9809d1142 0x18e449b409d950e 0x1c2a04ec09d119e)) (q (w 0xd3429c80ef1486 0x221a04ecbe1013a 0x36a0b9c0430746 0x81c54b41a38416) (w 0xaf626d82bc840f 0x10ba1a6c1bb0271 0x24c06581170322 0x68a08cc23f0232))) (q (q (w 0x2dd400c41918b36 0x1d844ae831d174e 0x68e06d85931286 0x7b602a82eb03d9) (w 0x8fe03584af0271 0xe9219cc3390925 0xe6e11e833b16d6 0xc2a1d1c4530879)) (q (w 0x77453c430b86c2 0xba4170808e83bb 0x11142218410874b 0x3c11489948823) (w 0xcfc09182828453 0x8a2221c359068e 0x245c52e89291302 0x1ed4016828d0bde)))))) (q (q (q (q (q (w 0xff4579879117d6 0xa342a885ef122e 0x24d2114c49b005a 0x23bc11484458c6a) (w 0x48c016828d0bde 0x93c52f80f30212 0xf541ac8443047a 0x1941414123895e)) (q (w 0x4ca114c359068e 0x6ec1ac81cb09f2 0x93c072800e8267 0x8a412981230266) (w 0xd6413f833e81cb 0x27640f2412381ca 0x9c0dd81230262 0x48c09b84b106b2))) (q (q (w 0x9e1ac80270376 0x17140a283130449 0x1d8433d8c130a7a 0x1ce439e850f1692) (w 0xbbc43389290aa2 0x84c10b89ff09d2 0x24dc1fe888303b6 0x245c6088ab3138e)) (q (w 0xd6419b826111ba 0x9c084802d01e6 0xf5407280330192 0xd6409c862d0c72) (w 0x196032819d04f2 0x6f422241238962 0x4c617787390ec2 0x984559888307fa)))) (q (q (q (w 0x245c6078929039e 0xf5401380f30936 0x394110886700ca 0x18b449b41338246) (w 0x24da099c1230266 0x84c433862d0262 0x24a40e78133138e 0x2acc1fe8883181e)) (q (w 0x19424d8123122e 0xf54130802701e6 0x79c036402781ca 0xd640ce823e80cb) (w 0x792036c02711de 0x9c477806d00ca 0x1a4a013c63901ca 0x15cc15540658496))) (q (q (w 0xd644d0891680db 0x3942be891681cb 0x1a401a82f481cb 0x1a61a78786806b) (w 0x48e1158219001d 0x39c58c80df10d6 0xd64120409b8136 0xff460884948263)) (q (w 0x4ce52e87710d52 0x3174099806d1251 0xc1c4c4803511de 0x3cc084823d04ae) (w 0x301c1a081311806 0x1c07283590686 0x3172013c0271196 0x212a01ac8cb000e))))) (q (q (q (q (w 0x6c49b4027804e 0x145c465406d800e 0x212c013880900da 0x202403688ca81cb) (w 0x49c29c406d804e 0x212c182806c8263 0x4c45a7884a8267 0x8d2098cab31096)) (q (w 0x11a40364137893e 0x4dc48b41459096 0x20ac24483d8833b 0x9e40218935033a) (w 0x220c49b825306a6 0x279437d87908397 0xe241ce8baf10ce 0x67449b41cf8a1e))) (q (q (w 0x9e449b81cf1056 0x84e0218934839f 0x220c49481cb039e 0x15cc51589c68397) (w 0x51412788090396 0x9c072813300da 0x4c4036862d1096 0xefc23983d8804f)) (q (w 0x2acc09384b880db 0x396425835f13a6 0x18e4435800710ad 0x2772093c8670c4a) (w 0x15d405a84c9064e 0x4ce0cf8b388263 0x10a20a2c4851215 0x61405041cb95fa)))) (q (q (q (w 0x73e18b8c88830b 0x85e2fc85fb0121 0xd32110c3450915 0x8961b080e700ce) (w 0x1b9c11d83390679 0x4ae12a812a8453 0x202211ac0271139 0xf5c14842418946)) (q (w 0x6e431a88ca849f 0x1c31289028373 0x50a12acbd904a7 0x171c0e6877709ce) (w 0x2a7429e82d309da 0x2dc201fc50f007e 0x19ac08741cd89ca 0x1894443407f80fe))) (q (q (w 0x95e31c8871000e 0x49a13fc4cf16c5 0xbfc0934283870e 0xa465dc8362851b) (w 0xf1c1ee842f1715 0x136266804c8557 0x141a169c2571105 0x23ca0bbc4eb02ee)) (q (w 0x2c6435c80c9148e 0x1e74450865f06a2 0x213c2fe860d075a 0x49a17ac007013a) (w 0x2b4409a42238446 0x2e7409a43058bfa 0x251c36587971416 0x5400983250dc2))))))))) (q (q (q (q (q (q (q (q (w 0x601c80030002 0x17f418781e30269 0x108c5054003929e 0x25436080050856) (w 0x17ec18f8412800b 0xa400281e3817e 0x117410a8b9d0006 0xe404a86c10002)) (q (w 0xa2001c3d10336 0x1b84532894f000e 0xf440cd803903fa 0xa183c8a905ca) (w 0xc744a38797000e 0x1b04000800505fa 0xc1c04a808f0d96 0x66c454821503fa))) (q (q (w 0x601c82e507a2 0x160cb85fb017d 0x65e46e862511c1 0x65c17e8b230009) (w 0x1f433486650cd6 0xac4009844b0b2e 0xe40fe86cb055e 0x223429d87f8800b)) (q (w 0x131c266847911ba 0x5418983111432 0x2e7464e831d0192 0xeec00287990dc2) (w 0x8540fe83b505a2 0xf440c78b5f1152 0x16024803905ca 0x253c1d989630005)))) (q (q (q (w 0x1418380010d96 0x645481fd05ca 0xc0c139803d0051 0x1b9451d81fd0002) (w 0xf440cd88a90d7e 0x78a001c2e50e12 0x127c5094005973a 0x962009c1ad01fe)) (q (w 0x5611e82470aa2 0x127c0d6854f09fd 0x2c744a7403981fe 0x1f61d18a088093) (w 0xbca0cbc21b024d 0x8f463b852b0816 0x7620cdc551048e 0xc3454941d9861a))) (q (q (w 0x66c109892903c7 0x462109c015126e 0x202448b865f093e 0x10ec3ce807900ee) (w 0x17dc2cd860f1892 0x90c13c8635126a 0x24a446e826d04d6 0x232c1c284c50336)) (q (w 0x220c00a8937000e 0x5449b85ff0426 0x2c942e0839a8233 0x202448b84e9093e) (w 0x524161830b0437 0x1e4411d899106fe 0xefc5d782790c12 0x131449485f70b36))))) (q (q (q (q (w 0x24dc00388cb0732 0x91c08c882b088a 0x24dc00388cb0aa2 0x84c441819b002a) (w 0x232c1c285fe8233 0x1c465843b000e 0xc40f489c6855f 0x25c41eb817106fa)) (q (w 0x232c1c2847f01da 0xc64158937000e 0x197c21780cb0221 0x1e403b83c70676) (w 0x6844f28c490f3a 0xabc40485f711ba 0x232c13c8635126a 0x220c135826d000e))) (q (q (w 0x24dc0cd89290426 0xc42ff4077802a 0x84c441811900ee 0x24da018c015126e) (w 0x271a03bc0150bfe 0xb6a08ccc6904c6 0x2600484890bae 0x1314267882b0232)) (q (w 0x18d449a827905fe 0xbfc0044119870e 0x16dc6114009870e 0x2140b341e9883a) (w 0x271c26b80330f42 0xe1c520808b18d2 0x240f48c2305fe 0x2600388cb083a)))) (q (q (q (w 0x1a9c165802f138d 0xd8410d402f994a 0x1e44036823b1322 0x17dc13c85910c12) (w 0x1c4658635126a 0x32940178a728067 0x46417f8033070e 0x2441581d91106)) (q (w 0x23bc018812700ee 0x8f412385510ab2 0x232c13c8635126a 0x24dc0cd8929000e) (w 0x2ea017c267002a 0x24dc00388cb07ae 0x20ac0ec8883005e 0x18d449a80770012))) (q (q (w 0x99c123823d04f2 0xc4093855911de 0x5449b80071196 0x18e4004c19b1252) (w 0xc62a889a2805f 0x31a423082bd1501 0x20bc5d78005024e 0x8541d6818f08ba)) (q (w 0x24e447081e107a2 0x251c3818797000e 0xc412b862f14ca 0xbc0058007101a) (w 0x90c11e803d0816 0x5413582670aa2 0x231a018c2470012 0x246a019c92d000e)))))) (q (q (q (q (q (w 0xe4c00383fb0072 0x154411e800b03c2 0x91c004801504da 0x1792004c02f0062) (w 0x2b409340158612 0x11f40338426805f 0x140c34287508063 0xf62d881268073)) (q (w 0xe626781a70071 0x30a036c0b10879 0xe840934077899a 0x2c60e78104815b) (w 0x49a05dc3610951 0x80c05841058216 0x2c6186831d1296 0xc3405881f30639))) (q (q (w 0x42e1fc800e8163 0x41a08cc29b024d 0x1d0424a41078342 0x7a662182aa8337) (w 0x49a109c05115cd 0xe7c093421b872e 0x99e1c881268487 0x49a135c39d024d)) (q (w 0x8bc093426d85f6 0x8ae1158126845f 0x49a10cc219024d 0x16dc093429b8716) (w 0xabe2d381268557 0x49a15ec2a70751 0xb1409342cb8596 0x22e0458126858b)))) (q (q (q (w 0x49a163c2c7024d 0xa9c11b42c98592 0xb4617c8126846f 0x49a14ec29d024d) (w 0xa9c2df40898112 0xbe62d5812685b7 0x49a15fc2bf024d 0xa84093429f853e)) (q (w 0x21e04381268543 0x49a0aec15d024d 0x28e409342fb93e6 0xc1e503812685ff) (w 0x49a17bc2f7024d 0x1ab40934309890e 0xb0616081268617 0xa9218bcb31024d))) (q (q (w 0x2dfc09342a5854e 0xc7e3a38126854f 0x49a193ca83024d 0x1dbc09343399516) (w 0xcfe63481268677 0x49a1a2c969024d 0x29840934347994a 0xd4e5508126869b)) (q (w 0x49a0b6c16d024d 0xa04093435993e2 0x21604281268503 0x49a131c263024d) (w 0x1054093435f883a 0xe2e50f8126870f 0x49a02cc059024d 0x14fc0934037806e))))) (q (q (q (q (w 0xcb619681268723 0x49a1c9cc81024d 0x308409343978b66 0x48e09181268737) (w 0xc9c00741279632 0x8ac00743918722 0xe421acc359066a 0x8ac19a43918536)) (q (w 0xbec00740ef81de 0x2b40a280ad01de 0x2ebc5538a84815b 0x189400383910246) (w 0x2284259812681df 0x3bc14d8baf075a 0xbd2093c625000e 0x20340938219099e))) (q (q (w 0x20bc1d688a10136 0x3bc14d8243175e 0x1c31280ad1272 0x86c63f40ad83c2) (w 0x2d2a056c0ad0016 0x13e0d0804f165a 0x2282056c1230159 0x3be003809b8136)) (q (w 0x163a093c5731879 0x34c24c4145853e 0x8ae01e8b6e8343 0x4ba14fc6490031) (w 0x2b7c06142f5840a 0x1c0c4a1868f129e 0xa2a061c0d30e02 0xbee347894715be)))) (q (q (q (w 0x1964381800104f5 0xb9418e86e1128e 0x14544bc400183fa 0x3ec26684c7021e) (w 0xec41d788a913c6 0x1b6c4a387030f2e 0x9ee4a785fd061e 0x95a1cec1970689)) (q (w 0x3bc287893905ea 0x18bc0058033000e 0xc72077c6250c72 0xfc20342f596b2) (w 0x1ae4479891b07fa 0xfe1ae862511c2 0x1c0c45482f50c0e 0x251c11d87690eb2))) (q (q (w 0x143c18e86db0dc6 0x16642c98555040a 0x18bc49c8bd7015e 0x22a401f439f8c4a) (w 0x8ec3b487090eb2 0x18343c8879d0f36 0x2bc2cc85930aaa 0x1894317893917ae)) (q (w 0x2de4417403f8bd2 0xe7c01f84c5099e 0x24e431c823307c2 0xaea01fc6250c5e) (w 0xc4c4178479067e 0xbd426784c70622 0x166401f8a1d0eca 0x24e405781910b26))))))) (q (q (q (q (q (q (w 0x189447087e70c5e 0x1bc10285550a1e 0x1894450892d01de 0xfc04d8256807f) (w 0x18e4005403f8c4a 0xfe01f80070137 0x1c4508661109d 0x18e401f86250016)) (q (w 0x1c58588a0807f 0xfc19586390016 0x2c0201fc1e10c4a 0x7b41db83b5166e) (w 0x36c32c87970b26 0x81408186e1128e 0x2be49c855916c2 0x2bc12b80df0159))) (q (q (w 0xcc00388f3109e 0x78431c862f0016 0x12057c03f0c4a 0xb9466483b508ba) (w 0x2cdc5948412800b 0x7845dc83b7186a 0x189400388e10fce 0x2d844a387030f2e)) (q (w 0x273c12b80431272 0x2c0198007109e 0x189405786390af6 0x14aa01fcb57007e) (w 0xe7408580af807a 0xdc442785570002 0x95c186862f1272 0x7841ae88a106d2)))) (q (q (q (w 0x15bc31c800b000e 0x14b206fc625007e 0x37c1c7825d0bae 0xd7401f856f0802) (w 0x2c00388f306e2 0x2ba06fc6250c72 0x1c0c3cb800507de 0x1647087e7128e)) (q (w 0x25b40f7803d17bd 0xc3406f800514ca 0xda4450884f04ae 0x24e40f0835d06e2) (w 0x1c01f856f0c5e 0x1631286390016 0x18e400282330be9 0x16312803f0ade))) (q (q (w 0x29344508b21177d 0x1c0c00980f30d1e 0x15c64b82e51426 0x6b4003809d109e) (w 0x2e740d98018807f 0x250c4ae87590022 0x1c043838017019a 0x6b464b82e5157e)) (q (w 0x6cc0088090802f 0x87c59b8b9d1796 0x250c4ae868f0eb2 0x2be38087030e0e) (w 0x21544508b9b0865 0x1e5c0d98b9d07d2 0x1b8c4a3823b0eb2 0x6b447087e70db6))))) (q (q (q (q (w 0x37e16782e9109e 0xd040c382a50705 0x22840378343089e 0x5941d283b70762) (w 0x213c0578b5f01be 0x1f9c01f8257002e 0x246c35c88f311c2 0x18bc49c85f50936)) (q (w 0x20340f081ad0ade 0x8ac3128005000e 0x95a00bc56f0bea 0x23843f3809d018e) (w 0xcc0038005101a 0xfe31283cd002e 0x306c056819304ad 0x293401f884f00ae))) (q (q (w 0x1f9c38087031286 0x1ae4479880d11c2 0x5c0198007000a 0xd8a037c625079a) (w 0x1e5c17181d5166e 0x2d7c57e8593147e 0x40c06d86e3128e 0x2b412b82050326)) (q (w 0x15c2ac8253192e 0x5c01988e10fce 0x20340f084a3079a 0x1c00286b911e6) (w 0x4ba063c06f0c4a 0x3e41e5812507be 0x2f2c04680c501fe 0xb3c0d684a30366)))) (q (q (q (w 0x3be21988a081bf 0x37c17683e9037a 0xb3c08786d50db2 0x2d7c0d98b371772) (w 0x28fc3ac89510f2e 0x1b8c37089471236 0x27401f825504ae 0x1f9c03780c7109e)) (q (w 0xf3400b803311c2 0x20340f084a3035a 0x1c00286b911e6 0xedc077403f8c4a) (w 0x1f9c0c883a50aa6 0x10fc58b841680df 0x10cc2fe855307fa 0x1bdc47088a10796))) (q (q (w 0x1d545dc8062818f 0x314346868f12ba 0x14c23880c701fe 0xb3c03782ed011a) (w 0x6b447087e716be 0x14e42786d30946 0x18e21f8c35042d 0x246c029870112ba)) (q (w 0x213c04e825504ae 0x1ae4479880d11c2 0x5c0198007000a 0xfc0f08625079a) (w 0x754171808e80a7 0x1c2432f8b5f15fa 0x23843f380630f3a 0x14c02b8253000e)))))) (q (q (q (q (q (w 0xcc0f084a3007e 0x203435c88f3002e 0x1431283cd000e 0xfe0fe8106802f) (w 0x1a1200bc0170135 0x2574006405389d2 0x363a087390dca 0x250c4ae824d00c5)) (q (w 0x11ac0e483e880df 0x2361db83b5061a 0x1a341e881170156 0x334130806f0e02) (w 0x1f9c18d81df06e6 0x24e440681ad11c2 0xedc580409b866e 0x17e402884cd076a))) (q (q (w 0x38c00989a70bf6 0x2b442782e50b36 0x3fc04d8257013a 0x203424f8939035a) (w 0x1ba028c00b000e 0x2d7c4f48701019a 0xc84037409b835a 0x1204283406f9286)) (q (w 0x164c07e84c710aa 0x15c13880db0b32 0x4d2055c205093e 0xbec01487971772) (w 0x1d4c17580ab03aa 0xb94171806f0d1a 0x213c12b82050136 0x144450835b06a2)))) (q (q (q (w 0x6b447087e7093e 0x2c0038939101a 0x1be17f843c80a3 0x1400b80511235) (w 0x2c312800702e6 0x592028c1e10c72 0xba41d283e912c6 0xd6c45083b706a6)) (q (w 0xcc47087e7109e 0x24e40d683d100a2 0x18940b98005101a 0x78431c800b000e) (w 0x8bc00740ab802e 0x144019839d068a 0x325c062c6250c72 0x784002880d0156))) (q (q (w 0x18e4005800704ae 0x1dc4a240ab8c4a 0x17f44a7896113c6 0x2e742f4843080ef) (w 0x1f9c0c980c512da 0x784002880d11c2 0x1c0b9893904ae 0x250c31286390016)) (q (w 0x316055870112ba 0x2bc07f81dd0c81 0x2d447984a31236 0x29944a581ef01aa) (w 0x314427835b1142 0x1c043738943043e 0x5c12b80ab0dfe 0x20340d688e10fce))))) (q (q (q (q (w 0x1c0b98939000a 0x14401981e10016 0x246a055c6250c72 0x4c447980570026) (w 0x3b442782e51142 0x2ac04e80ad06a2 0x203400b80510066 0x2c3128005000e)) (q (w 0x20a009c1e10c72 0x24c1da827303e2 0x15c33681331426 0x1c1c17281ad0946) (w 0x325c3818a4d0d1e 0x4c419480b480a3 0x166c019805111e6 0x325c380895d0c22))) (q (q (w 0x228405688e1099e 0x5c481800706a2 0x20bc0f08005101a 0x18e400580070026) (w 0x9bc50740338c4a 0x5f40bc81110f1a 0xf44167802900a3 0x1c0434681510236)) (q (w 0x18bc49c81a1099e 0x34c0f081ad0fce 0x4c417880d04ae 0xcdc312800b000e) (w 0x98400b803306e6 0x482019c0050c72 0x2043718a3f014a 0xd9c1ad82571142)))) (q (q (q (w 0x4c4178033109e 0x18e40058007101a 0x1894002801703c2 0x14ac1f682f2800b) (w 0xcc41c584b28017 0x65c082401386ea 0xce002882a802f 0xd32049c52f05ed)) (q (w 0xabc140409d867e 0x2240b38085087a 0xcfc04e8c75138e 0x144048baf0386) (w 0x2760cc8362810b 0x1b2052c0e706b1 0x23a036c32f0956 0xec40e540ab82ca))) (q (q (w 0x253c10181f3075e 0x26604c8224815f 0xca05ac005126d 0x69c55f40c581da) (w 0x37e01e8a00818f 0x2c2076c33f0065 0x1e443ce86e70dca 0x3be13580328163)) (q (w 0x122c070c0e10065 0xd8a07cc4c5099e 0x1c07440fd88de 0x41616a84ac8207) (w 0x26ea083c2310665 0x264204410b89de 0x446002884a8133 0x25b208dc0071195)))))))) (q (q (q (q (q (q (w 0x17a44af4121881e 0x148a097c12107a2 0x612099c5110b2a 0x4d61a0834304b6) (w 0xd600282790069 0x87c19280d50021 0xd5423284088023 0x136c04587a082cb)) (q (w 0x5ce00380b482cf 0x6640bb873300b9 0x2a41ff89f90dae 0x26202ec4e905de) (w 0x11f400a4099895e 0x9ac1468438802b 0x23bc2ac89288153 0x61614b817d800a))) (q (q (w 0x17840c2800b0545 0x2e0be8551000a 0x16320c2c2f90725 0x114c1de8c230712) (w 0x197c0f441878c0a 0x32c3a8875d0dce 0x3fc0278b8901a2 0x13e26784e9093e)) (q (w 0xeaa0c9c1730371 0x253401941bd98ee 0x72e1df889d026e 0xb6c22b824f08fd) (w 0x2ebc0c383850b1a 0x31f409b80330396 0x1b940114187926a 0xc44305822d0f3a)))) (q (q (q (w 0xb4c5498047001a 0x127c63e8187001b 0x10142c8891709d2 0x24a42fb87df11ba) (w 0x5cc4658809037a 0x64c49a80b50016 0x23740064187800a 0x127c27485f70fbe)) (q (w 0x110408a400d8b36 0x3dc19e81e90a4e 0x133408786ed0a22 0x18245b480fb0e82) (w 0x1d7c3c88c4300ba 0xf1c114868b0ea2 0x227400480ff078a 0x4dc019800d129a))) (q (q (w 0x2374202859b0402 0x6f449485f70fbe 0x24d400581731196 0x127c05a84e90326) (w 0xd8a006c005122e 0x6ac26384cd0b06 0x141c28081771846 0x17042f2846d08ee)) (q (w 0x1d443d282d5164a 0x1f7c46e823b130e 0x17624f84e90bee 0x12441ff86d700c5) (w 0x6f449488dd080a 0xa3402e849f09d2 0x18e1f5816680bb 0x13141fa8c0d0915))))) (q (q (q (q (w 0x11b41df8501113a 0x17945d7841b0832 0x308c1f6835f08a2 0x13a45c4803300c6) (w 0x257402e4063893e 0x3414680630ea6 0x2c05a8551122e 0x64c49a81731196)) (q (w 0x360c380051012 0x7641e980850065 0xb4c50d889d077e 0x14465836106aa) (w 0x17608680b502e6 0x9ac44e83bf0109 0x1446580b50152 0x1022031c10d02e6))) (q (q (w 0x2d842e0889d002a 0x1e744c886e5164a 0x18c019850b0f22 0x245c00685f70aa2) (w 0x31f40b988cb016a 0x24d4005802f1252 0x3a00ac0050326 0xb4c10d832d0716)) (q (w 0x232c017805d002a 0x340c9893502e6 0x2eba00ac0050016 0x22741df805d8a6a) (w 0x18e04c80e706c2 0x944042c1650849 0xa145d740a98682 0x1b945b0889d0152)))) (q (q (q (w 0xb4c25789e50f3a 0x64c49a800d00c6 0x2c00281731196 0x22741aa8015016a) (w 0x27943ce86e516c2 0x18c16981bd1252 0x2c0b988cb001a 0x64c49a8015016a)) (q (w 0x308a006c035000a 0x31dc500401588ee 0x2a64c4842080c7 0x342aa80631251) (w 0xc5a005c00b000a 0xeb40d38baf04d2 0x232c01a800d899e 0x39c494833306c2))) (q (q (w 0x96444e81e716a2 0x2c1bc85510806 0x10dc26b803080c7 0x1132018c34f193e) (w 0x122c00783bd00c2 0x18140b1800d09ae 0x22740858929029e 0x18c65b84af0062)) (q (w 0x232a006c5510016 0x36005800d0c5a 0x2ebc018c3ad1139 0x104c171836280c7) (w 0x4de1a38c9e8217 0x4da0b2c1710065 0x32dc199413781ce 0x5c614d806282cf)))))) (q (q (q (q (w 0xd1c0b3821912f9 0x1554006817c82cf 0x232c0b880a4801b 0x29609b816706c2) (w 0x2272018c0311195 0x59e16981379296 0xc3c5dc88a90609 0x251c3cb87030db6)) (q (w 0x18b405a4171838a 0x5de002892882e7 0x2b420c3c0d31939 0xa2a0c9c5fd061e) (w 0x58c05a40ab8156 0x72e150858e837b 0x2c7c5dc8c3500fd 0x75608c837c80ff))) (q (q (w 0xca0ecc38d0065 0x178403941dd84ce 0x11e2005ccc10016 0x42a039c0d7019e) (w 0x3a085cc35166e 0x13641cb41df84c6 0x79e00288dc83c3 0x20220f4c6230169)) (q (w 0xaac21e41ed800a 0x87e24185308433 0x23ba112c0051269 0x2efc64b892901be) (w 0x1c0c01a81ad02e2 0x25843718947147e 0x32400380b50036 0x1c0c5af40df8fbe)))) (q (q (q (w 0xb9464e8947006a 0x6c06f8baf067e 0x30340648007016a 0x30d40bc836281bf) (w 0x17ec32d87970f1a 0x251c17582e30bf2 0xc9404d85450dc6 0xc6c4948a1b006a)) (q (w 0x1f7c00380b50036 0x15c40788532806b 0xf43468b6d11de 0x43418d80c70342) (w 0xd400380b50036 0x3240f380df0066 0xf600380b502c6 0x1c05a80510035))) (w 0x1c045af868d035a 0x518342 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,309516445471616162499169460265),(1,8782595357053584033469011673325609),(2,249),(3,1040449),(4,57728051781671),(5,136354810634281),(6,5030602137073067002800482157928477),(7,1327236),(8,983017480915911197967696207878),(9,614076294861685644914402197548),(10,136355147030729),(11,125907236053036),(12,119697676230352541602906178),(13,140192094945305),(17,169329421623301),(18,257522057164194992526507319301),(19,16644497448),(20,38083303383393039970074630),(21,70126147119322284827148440),(22,106114751733918),(23,125907571097644),(24,136352328237115),(25,1277980),(26,5030602120144895524482278473539604),(27,102816216727596),(28,2535556245424471101235251376562205),(29,212945636025510547506212257796),(30,74960632610888971293466649),(31,29319144589005041095122969),(32,21103583736698347771483683312695017478),(33,2072629),(34,49183545469678380495379195807093956631),(35,4686036000205548462125),(36,563000534916046884),(38,1711436584387715117),(39,21104029974472660134309260254442102790),(40,309514328670786160889136619540),(41,124826276812129278353924169),(44,125905088454700),(45,62870636594534725597626501),(46,869295895300177978),(49,136351925583937),(50,3813547222798667113799067780396969226167033862),(52,100617461948569),(54,1876070),(55,112162736676908),(56,257519941175138855090450382916),(57,2150158270166174214993048353546246),(59,4237569033551484474709184923450749948560375814),(62,8744810659159710703764),(63,63140865351077167243674691114094403588),(64,1387138925356883993),(65,163424709612943488351884935172),(66,614083548601079781724775456870),(67,86321394720812),(68,86321126219820),(69,112710479093804),(70,170157966931473175581054364902743313874950),(71,1783450743219552262),(72,1783483732595408962),(73,7121285486197787639852),(74,1765436344710070278),(76,7416460412976784154726),(78,17614238560733868625125095324390653958),(79,30829600855720030204313616),(80,11678236816),(82,136351589802028),(84,8560226109437798056039),(85,6247145582029975258767177392717830),(86,16711589932),(87,6491133664182408696024939721072646),(88,7727811004627348921133997612007430),(90,2080894),(91,3300651863962746514136990435403236947538280452),(93,125907034874009),(95,123324453689205225219964973),(97,240229400428735010560327290557437791382236848214712341),(98,12147925020),(99,29318849441099861742297108),(109,4612172464368526991396),(112,10268876828),(113,309521885785522502704942096409),(114,1116998823077912616),(116,1572928),(118,102815276302364),(119,106115556016156),(122,1805968741356404742),(123,1396146123604959251),(124,7969876229490519842909),(125,1841997538375368710),(126,17614238560735380040744109782501294086),(129,1572991),(130,980563968215816869713065853022),(131,1031425481885515816),(133,34714232175999506987217092645053049297590116548614),(135,1837526928123854914),(136,1376296),(138,84628054310743134770888709),(140,102816082649132),(141,16644571263),(142,38388006895683750492110877),(144,2398315447853303275552),(145,12148056108),(146,119989614136321549866778630),(147,129207985578148),(148,7748194942241065255946335701008450),(149,574464933872088024874136838246),(150,3252549),(151,309517653216790110466289770528),(152,1121522214786998420),(153,13134563722822712401956),(154,828762947555819622),(155,1387245036886204436),(158,881503981245039526144649830436),(161,1769972933713297474),(162,1071986469458173996),(165,10604470301),(168,563000534916046868),(169,37783433332437439970910249),(170,85837127659278206108901395),(174,102814874468396),(177,2089056),(178,8117414157133011845148),(179,1387245036887244820),(181,15571132580),(182,6899911046514659754028),(183,14564270176),(184,309515538777251454826024607750),(185,1581182),(186,12986944727638819987479),(187,1867876),(189,1806001730732261442),(190,125357748199465),(191,2150158270166174178968100162125830),(194,129207985283116),(195,11363433064927097757721),(196,14966546529),(200,563007134804385837),(201,1860055370077528117),(203,125905155678252),(205,1945603423374721046),(206,9150157086438600187929),(208,15385147560757058314265),(209,567611759321180188354387697640571591229446),(212,16711884896),(215,15705120965),(216,94019519832167),(217,106390084249003342296588320),(220,2072640),(221,106114550341785),(222,1032288),(223,3345258796717459895782673628447339088464445444),(226,1387164214527172649),(228,1715926986922541101),(229,1071986469458370604),(230,1720444884026663003),(231,1396146123604926483),(232,136345952133145),(233,864779649611399265),(234,103366643802156),(235,7084274890716094791777),(236,103916399665180),(238,103916398542876),(239,8117414158233328918572),(240,139101979770924),(241,4686036000204676046893),(242,136350314733717),(243,67),(244,2072702),(245,32039854976034099578814468),(246,1245208),(250,1387164214258737197),(251,106394622715519370201899033),(259,89464348029135995418124293),(262,309515538777264968922904731673),(264,465520901220540419164224213318597483741188),(265,89464347776934416151158801),(266,1441205211434975261),(267,1783494180170465346),(268,15906717740),(269,106115557138476),(270,103367843486943064868970521),(271,129757741785252),(272,74961518284327128849875041),(273,125905424130092),(274,2064508),(275,1058473471150301353),(276,124825059259460919339827222),(279,125905155432492),(282,16643440680),(283,8412471993069535789101),(285,3383639),(287,7416419872882147139732),(288,1116976276981882953),(289,103915996815404),(293,12617969311017995509779),(301,100617059360870),(303,107599010086637867270250537),(305,8117414157133615767596),(306,12482781239),(307,103916399468588),(310,11879653420),(316,1581152),(317,20771276762508803931905537695642058758),(318,14832345184),(319,106390084249006641032732701),(321,106115557187628),(322,1387164214527172653),(324,17047478369),(326,12953460780),(328,63140865351075051992524335525820235782),(329,32947139744651717296799788),(330,517288683208241128711558074111705192349740),(331,1941733),(333,103916399665196),(334,102815814148140),(335,63140865363456568005562457277992058884),(336,129205167022124),(339,869295345544495148),(341,15906480172),(343,15906725932),(347,13134568225872584187940),(348,983017480915911201266231091206),(350,9298023808194401501229),(351,130304812867628),(352,71636086706040582014279724),(353,12953460894),(354,8707709976289287110700),(355,8707709976289286914092),(356,8707709972990349377580),(357,8707709976288884260908),(358,18112881600839644942529369742768226310),(360,106114751733804),(361,1474612),(363,6936818046012461744231),(364,38388006895661207014055961),(376,1031434826929086567),(377,15705350341),(379,7121285486198257819692),(381,573050128741584276843137867992385116643344),(382,14647012061241271173124),(384,15385134056558467366949),(385,1387138925357015081),(387,129205234262060),(388,106114751643692),(389,7121289982101303795756),(394,14499438109751106387972),(396,14966571105),(399,125907840032812),(400,11363649242107258019859),(403,103366643703852),(412,8671001142324062609452),(413,846773498378551340),(415,102815277228076),(421,869298094457921700),(428,103366240927788),(431,129205166456876),(433,262470491963644309505084358662),(444,17114718310),(451,842266049990410284),(456,12550840364),(457,129757741097004),(458,130857454321766),(461,842272647463206956),(467,15638012006),(476,128106594902118),(494,1765480876608716806),(495,30529029805961730265759748),(499,1459208065542299652),(500,63140865341164277717445697984006324230),(504,16040452198),(505,125907571605606),(515,871613154393576503571420618821),(516,869295343665283174),(520,99135939067030405934293062),(521,53171270007002193249724695823788670982),(532,51176616607988650182734148460234194948),(536,119697676230361338300080194),(538,7708078258234492957876059268947974),(541,106115490029721),(542,1917132),(546,16644579452),(554,4605269958074453046198134035985106732216090630),(557,163423802475829895813851561988),(559,71945804071840637702660987189910020102),(561,53171270007002193249724695823788646406),(563,58489946785110875032990513206867460183),(570,12913288357382577635358),(572,262470491963644302907209203716),(573,12214337590),(583,12148088997),(587,7416460412974904975462),(595,4381498184622013556914801528176742),(601,12148031637),(603,257522660594051107315461201958),(605,8377618127575591820382593001758726),(607,12986944727088527310875),(609,15237560095721850101786),(613,37782916814578032423903268),(638,127558718529717),(645,1711437685778554909),(646,136901815607449),(655,8560226109437798195336),(667,119997251088368065889673222),(748,101167352029347),(767,12483289143),(804,14647012050793696116740),(808,15089733908562725355524),(812,3481897),(813,3514653),(815,3547417),(819,3219725),(822,1062181872851422762905601449992),(823,1711436584387567645),(824,128451984121095870547787811),(828,4612235514213554298921),(831,163418362088262686699541282820),(832,3252501),(839,3449113),(846,3350811),(847,3416349),(850,3547421),(863,3547433),(869,3481901),(870,3547437),(882,3547445),(883,3383607),(887,3383611),(889,3547451),(893,1860056471669530677),(894,10404368998033204142101),(900,3547457),(902,22972247214591635689095172),(906,136351791104054),(911,12618144960201368461385),(913,129208187396292),(923,37783433354953237272592409),(940,3514721),(944,3416421),(945,3449189),(946,309521885859327508243240263716),(957,4605276767211846636697727248446603419751333892),(961,563017030208028722),(966,85838345315541998721253396),(975,3137845),(976,8707854107422362206348),(993,26598323548540835505274888),(998,2398315447853504561184),(1106,29319919527920164951162950),(1107,4612122917624928198726),(1108,1441205211434917905),(1157,139102986403884),(1181,106389051204313617468227613),(1185,3416373),(1186,208915598770235),(1187,3449141),(1189,169328482099220),(1191,169328750534692),(1198,3416445),(1200,169328750534676),(1202,1387164214124494889),(1211,10330793722806957973526),(1220,1630311),(1224,3383679),(1231,37783433305411993916342304),(1235,4612172457769041264672),(1240,3800421132487614603289),(1246,125907571646628),(1251,16644325508),(1252,3416365),(1253,85838345315523856779345932),(1262,136904768561336),(1265,208915598639163),(1266,1711437685778587693),(1280,15839568073),(1286,1711436584656273453),(1288,103366643687583),(1289,26598766324441800062976008),(1292,208915598639155),(1293,1117018063993380901),(1294,4538367472023697268772),(1311,3514649),(1315,84628386370159656615223316),(1318,3449129),(1319,31434469602905265302405128),(1330,169328482099236),(1333,37782916828106975730884644),(1340,1396146124611698710),(1342,26598323611591230288461832),(1347,12148088985),(1353,4686036000204541804589),(1375,2398315445104255696916),(1381,1117002661502328841),(1390,869298094457921684),(1391,1261056276323049479),(1392,13134568226422339739683),(1406,1441187617638129681),(1425,209460522270756),(1429,31132533327438582426968072),(1433,309521886043776935682948923472),(1435,208915598680155),(1441,9887797121270665052173),(1443,2892105),(1448,1044961021121700003),(1454,38387453524891685003911241),(1455,1441205211434975257),(1456,1387164214258737193),(1460,1711436585126076507),(1462,84628386370166254490329113),(1467,982954919004692093314195931142),(1475,14020912673430744506413),(1476,106390084249006641569308697),(1483,4612140932570844381229),(1486,208915598762029),(1489,107598382910851808959569961),(1494,980554900165229994934651846662),(1495,1523770),(1496,7969822189595405746312),(1498,871613154393567495822410063941),(1500,208915598762085),(1501,15369543787),(1503,84628386370159656816549908),(1510,84628386370172851560062996),(1526,37782916796574630708518941),(1529,11363649242107862163476),(1538,106389051208817216156344337),(1541,12618144956902229598230),(1543,136354811158693),(1544,136345952133193),(1546,386607625975242043053318344109611473346572),(1550,1603406818917769252),(1553,16644915404),(1562,1711436584656314445),(1569,84628386437713650757320721),(1572,37783433323401100503883788),(1577,13134644787066249257001),(1578,1878069770264682516),(1579,812120101421584147896101838865),(1580,136904499511396),(1598,16644939820),(1601,1116985073611890761),(1602,90673421260580225223573545),(1603,4612172460517820334109),(1606,238048227270692),(1611,11806353092075116109849),(1613,846777347407552660),(1615,824258248618221716),(1617,136351589933221),(1623,14056905430107817541668),(1624,136354811256997),(1632,1876169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472020 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x196c07b81470f19 0x1b8c123869b166e 0x2ac01480f50f3a 0x2bf4171805108be) (w 0x68438086e916be 0x79c00380b50036 0x1401e409b835a 0x2ae1db810a807b)) (q (w 0x24a41a08bb9113a 0xb2c163822f0362 0x1e5c5af8afd05ba 0x2d400d82610e06) (w 0x59a06fc7df000e 0x31f406f894705ae 0x99c19f800f0112 0x2afc5d7809b0066))) (q (q (w 0xddc3ef81e7035a 0x6c130831b000a 0xf340868007016a 0x7bc1f98a1a8137) (w 0x251c5df832511de 0x2d400d831b0d1e 0xca06fc1ad000e 0x28c014805102da)) (q (w 0x187c0c5825b0142 0x2ebc44e83430682 0xddc3ef81ad157e 0xf3408682610636) (w 0x37c3818b5f05c6 0xa600380b50036 0xbc4948bb90155 0x1b8c51f8bbf11de)))) (q (q (q (w 0x1e5c0148afd1296 0x26c1bc80df0e06 0x2afc0f380050fbe 0x1c05a801b035a) (w 0xa600380b502c6 0xbf2017c0070379 0x1a3c0f3843115be 0x1c0c2f4859712ba)) (q (w 0x325c090812f0e02 0x1c05a801b05ca 0x11640374051835a 0x26c160837c8137) (w 0x28440eb80b9017a 0xf34007808904c6 0xcc133833f021a 0x126c0288baf01a6))) (q (q (w 0x354017803d0916 0x257450c40518052 0x2d7c3e6809b8e02 0xb1c16482dd03de) (w 0xa840078089055e 0x13140d68267067e 0x482055c4db087a 0x13140558c970136)) (q (w 0xcc01781ad00a2 0x6c5d7802901a6 0x1f7a014c007016a 0x1b940578051800a) (w 0x1e443ce81930e12 0x26e00380b50036 0x28fc1bd86fd0225 0x1b8c2c4869b01e6))))) (q (q (q (q (w 0x2bc1b180f50686 0xf343ef8377113a 0xc3c130810d0636 0x6c1d783b115fa) (w 0x1bc40028007016a 0xebc0f383ad05f6 0x17f45af8afd0762 0x2d400d81ad0242)) (q (w 0x251459b830f000e 0x1314245849b099a 0xf4014809b13c6 0x250c06189608173) (w 0x1bfc38086ef0326 0x17f400380b50036 0x13344a28b37035a 0x2e205ec09b13c6))) (q (q (w 0x122c24d80bd0cde 0xf404d89e3098a 0x3cc38a40b98052 0x134c25e8493075a) (w 0x1e5c4f189450892 0x1b6c4a387490476 0xddc48b80af01f6 0x126c0d488dd0fbe)) (q (w 0xf34019827d0916 0xf4130810d0636 0xebc1d88afd0172 0xa400380b50036) (w 0x5bc5658a7c815f 0x1314245849b0352 0x6c069819f02a2 0xc3c01e8007016a)))) (q (q (q (w 0x87a05ec0b90052 0x25140f78a1b0b22 0x250c4ae81a9129e 0x2bc13e87010916) (w 0x6c18d80bd0066 0xa401e8007016a 0xfdc00740298172 0x24a201ec33f00de)) (q (w 0x6c106806f98b2 0xa41f08007016a 0x1ba057c02f044a 0x1440b8406f800e) (w 0xf45d7806f0173 0x1c05a801b015e 0x4340e982250052 0xa4179802f079a))) (q (q (w 0x173430f403d844a 0x1c05a802f0632 0x5745d7403d807a 0x6c106805102e2) (w 0xa41f08007016a 0xf3408681d3044a 0x1be01e8097005e 0x25e13382a10701)) (q (w 0x17a417e895d0861 0x2afc090870101aa 0x160c0d6801b192e 0x1c05a802f05e6) (w 0x1bc0bb805103ce 0xa4a057c2250052 0x2cdc4f18945099a 0x2bc04b8baf0136)))))) (q (q (q (q (q (w 0x5dc179858303ce 0x74c01e818300de 0xbc014810d079a 0x1464149403d844a) (w 0x278c2668945166e 0x1be01782250136 0x1c05a80b90035 0x1ba04bc02f044a)) (q (w 0x25c0bb81e71776 0x77a037c2250052 0x2ebc133833f0156 0xf4017822500de) (w 0x79c028829e807b 0xc442cf859712ba 0x4bc38080d5019a 0xb9464b8abf0242))) (q (q (w 0x89400380b50036 0xd2037c02f035a 0x79c00288ef07de 0x34c0d0868d16da) (w 0xbc037803d0066 0x2d400d82250052 0x14477401b800e 0x6e021801a8053)) (q (w 0x31f2017c0ad0149 0x15cc1134035800a 0x1be1ed81ea807b 0x11201cc49d0071) (w 0x2b400940458aae 0x25e1bc80b48027 0x2d204dc5cd0169 0x185c14440a58c3e)))) (q (q (q (w 0x2be0ad80328157 0xca05ac1490065 0x57c01940b982c2 0x30e26d8032817b) (w 0xca045c08b0065 0xe2401940df8732 0x3d626e803281e3 0xca07bc1c30065)) (q (w 0x71c019410b8382 0x3ae07580328227 0xca06ec0dd0065 0x21c01940898112) (w 0x4860db8032810f 0xca097c1b50065 0x5a401941478486 0x5260a782bc8067))) (q (q (w 0x4e20a7c0b50319 0xe0a030c06101ba 0xb9c33640dd8296 0x76419a405580aa) (w 0x3140a383588297 0xe6c19384b2828f 0x4ae09581ba82b7 0x53a0adc29b02b5)) (q (w 0x21c05041098212 0x77405a837e810f 0x53e04b80a4816b 0x18603085d9046d) (w 0x37209ac10b0269 0x1e7436682b1051e 0x30c045816481bb 0x57e0ea80a082bb))))) (q (q (q (q (w 0x4bc05081dd03a9 0xba41f4410b8216 0x4be3818797042a 0x2d40ea808702c9) (w 0xce0a68032810f 0x536169801b03d9 0x5da0a3c14705a5 0xe9c1ca400d801a)) (q (w 0x4e14d801282c3 0x2d60ee80b502bd 0x20220afcca30669 0x3920b1c0ad005e) (w 0x7641be41678436 0x5b6002889c82d3 0xc1c0b7c15d1845 0x5c607081dd0216))) (q (q (w 0x1b2c4a38799170d 0xe0c1478c850d92 0x155404b80a50312 0x6f40bb81910b36) (w 0x55c010807e8307 0xb8c1b181790f1a 0x196c38188a9042a 0x18343718947143a)) (q (w 0x69c2678b37086a 0x81406d85990b26 0x5e40c084c28043 0xb8c2f4808f0122) (w 0x22a410a89650a6e 0x1e443ce87090dca 0x36c2c985990042 0x1792010c4cf040a)))) (q (q (q (w 0xdc1c182bf002a 0x25c052818906fe 0x15440be855506be 0x140c181710042) (w 0x5dc02881e7037a 0x22a41d78290802b 0x131c38187970762 0x7140248947099a)) (q (w 0x79c0288015175e 0x6f40bb82d3040a 0x1ba00ac0e9029a 0xad412f8527003a) (w 0x118c38089c90ec2 0x182c5b48c350bce 0x166c10082e5173a 0xac414781688043))) (q (q (w 0x1f7c010879d0d9a 0x764286889d11ba 0xb942cd8c870402 0x2ebc00280308043) (w 0x6f40bb81630042 0x860f6801501d2 0x76426780dd1419 0x6fa018c59b05ca)) (q (w 0xde5da849d180a 0xdc03fc005122d 0x1862578060806f 0xcc01484c5006d) (w 0x5f409e8529003a 0x1d8c3ac8c1d00c2 0x4d403a823b0d9a 0x1e443ce87970f36))))))) (q (q (q (q (q (q (w 0x17f44a286791892 0x166c0188baf0292 0x6f40bb816305ca 0xd3c0748c9b00d2) (w 0x840738c9f03de 0x44411281ed002a 0x8605180b4802b 0x1924287809f040d)) (q (w 0x1afc3b18ae10a46 0x1e743cb83b1011e 0x1cdc4a282e305d6 0x6c0a340318bfa) (w 0x4b400e83e68067 0x1d8410b82b504be 0x79c38084cd1392 0x325c10685e7134e))) (q (q (w 0x38c17282010b36 0x6f40d681770066 0x18a019c01501d2 0x1152009c0ad0026) (w 0x79c0188a6b027e 0x1e442fe84cf00a2 0x1e7438483b115fa 0x19bc3cb876315c2)) (q (w 0x1d8c0f38ae116ee 0x2bf41d8808f0f2e 0x55438483af00a2 0x133c337879d0d4a) (w 0x2d0c3c64031835a 0x16641b1814102ae 0x1e7435284cf0b26 0xde04a86670cde)))) (q (q (q (w 0x18604b81f70149 0xebc01b80310aaa 0x1c243ac8afd0762 0x2ebc337879d0f36) (w 0x2b400983370722 0x5dc02881e7021a 0x6c0de82d3035a 0xb942cd8c868027)) (q (w 0x5dc07480330026 0x4441128015037a 0x5608580868027 0x55a009c1e90025) (w 0x38400a4031897e 0x176c02d403383ba 0xb2c143810b016a 0x7744e3808900be))) (q (q (w 0x8f41d68baf01da 0x7b4136867f039e 0x98411a805103ce 0x130423a4037800a) (w 0x1d2c24e827f02ae 0x4946028471014e 0x69c64380cf011a 0x1d641db894b006e)) (q (w 0x1e6c37386e50d4a 0x79c30887910f3a 0x14130823500a2 0xb4c0fd820f03de) (w 0x77400a405b82c6 0x3842628945175e 0xdc4a54015899e 0x1e443ce86e70dca))))) (q (q (q (q (w 0x8d40f684cf002a 0x83c0f7800504c2 0x560b182d303f6 0x1d0c13f848d0949) (w 0x49432880b3175a 0x321c0678a79011a 0xa1c01b823d034e 0x1ac2bf894b00bf)) (q (w 0xa437386e50eb2 0x16c3c8879d0f36 0x83c0fd80150c22 0x7b413680db03de) (w 0x98411a805103ce 0x18e0b182d3000a 0x1c04209802107d1 0x271a010cb370346))) (q (q (w 0x840f782cb0112 0x1440f380ed03ba 0x16642c98591046a 0x9fa010c9e3175e) (w 0x3014238849d08ea 0x1d4c1db841307d2 0x2cdc0bd874d0e02 0x68c0fd807280d3)) (q (w 0x2cdc010806918aa 0x164c11a805103ce 0x29c01840218b32 0x1cc04684710063) (w 0x7ec01b81a7042a 0x29944a581ef041e 0x1c2437286a50eb2 0x1e443ce879b0dce)))) (q (q (q (w 0x1440f3826d0042 0xb4c0028261046a 0x18c2cc859302c6 0x28c05a8bae8043) (w 0x1c0420983e9075a 0xc040d1406984c2 0x299203ac599061a 0x1e443ce86e50976)) (q (w 0x181c048807500d2 0x79c01084cf098e 0x14130823500a2 0x16642c9816305a6) (w 0x26c0e5402180c6 0x1d601980c31846 0x196c06b801d1395 0xc7450e86e300de))) (q (q (w 0x29e4080807e803b 0x1cc11e8c550dd2 0x7bc0fd82cd050e 0x2ebc03a81a7003a) (w 0x9b44f18b370c1a 0x8d4186805103ce 0x164c2c8800504c2 0xa42bf806b0b32)) (q (w 0x2340598030803b 0xdc0d3821500e6 0x252c0f7820f03f6 0x1b94352875914ca) (w 0x1e743cd86e70e12 0x79c0f6801d0f22 0x14130823500a2 0x16642c9816305a6)))))) (q (q (q (q (q (w 0x99200ec02100c6 0x7426284cf0066 0x14130823503da 0x184402d8b22803b) (w 0x141308235061a 0x1a2010c16305a6 0x251c4a187971772 0x133c2638015063a)) (q (w 0x1440f38021099a 0x141308235061a 0x17a010c16305a6 0x252c0f7820f03f6) (w 0x1b9c372875914ca 0x18443c8879d0f36 0x8d402881e704da 0x58c169800504c2))) (q (q (w 0xc60f6802900d6 0x5407c83e10995 0x8401484af0062 0x14130823503da) (w 0x562a8816305a6 0x1d42678c151395 0xeb41f48baf014e 0x43c209869d079e)) (q (w 0x1c0c3cb83b7166e 0xc7437189470cb6 0x16442c985990a3a 0xb4c186801d002a) (w 0x58c0f38051046a 0x56002826103da 0x5da00ec4cf0c21 0x3a400981bd002a)))) (q (q (q (w 0x56c5d74015844a 0x9841698235075a 0x5400980050036 0x118a00ac1e901d2) (w 0x1e5c26684c71772 0xc344a38b970e06 0x57a010c2d303ea 0x3141d68baf03b2)) (q (w 0x14449a82350042 0x5dc074800503ce 0x540098261037a 0x8411a403183d2) (w 0x140f38051126a 0x6f40bb81e904c2 0x4a010c0150026 0x149a019c021150e))) (q (q (w 0x1e403d82a907ce 0x7e41248670806f 0xe0c18a8649051e 0x56409d80d10196) (w 0x4b4287803702ae 0xedc047809500c2 0x2ebc3b186a50eb2 0x1e643cd82e105d2)) (q (w 0x321c1d6812f0f3a 0x24d42cd801d099e 0x79c02881ed046a 0x10140d38261000a) (w 0x5400981770066 0xce0f48031037a 0x7e42068083022d 0x154c15b8521004a))))) (q (q (q (q (w 0xed4270814f0a1e 0x9045f68b89180a 0x1d8c3ac8a8703da 0x1e743cb879b0cbe) (w 0x24d42cd801d099e 0x140f38029046a 0x7a401981a704c2 0x540de801302ee)) (q (w 0x5cc07480210062 0x5606f843a8027 0xb4a010cc1111dd 0xdbc42540258086) (w 0xb4095403186d6 0xee4257823f1762 0xdb4404402d80d6 0x271a018c0310fda))) (q (q (w 0x2bc1c0403381d6 0x10e07f8228806f 0x6e202dc123054d 0x5da02fc013000e) (w 0x1411a830d1526 0xb4c02f82250026 0x3a431a822480c3 0x129a031c013000e)) (q (w 0x38407b8355095e 0x126c605891680d3 0x2fcc33f80c1010a 0x2e8c57085eb07ca) (w 0x1a4014817d04be 0x3a4086835501ee 0x166c02881e7000e 0x1d8c62987910476)))) (q (q (q (w 0x1b94181816d0f2e 0x5dc00989e50f3a 0xacc16f829880d3 0x1c342168447056a) (w 0x1b0c18880230ab2 0x2a4c0238191050a 0x1a40f683210022 0x27943ce86e50d9a)) (q (w 0x82c02881e70026 0x3a413c81770b36 0x18c0308013000e 0xd5c4ee401185a6) (w 0x4600280108047 0x1dec32481050399 0x5dc288851307be 0x8d2023c9910026))) (q (q (w 0x18c0bb82d303c6 0x133c13c40618026 0x5dc00380e902a6 0x142a034c0130bee) (w 0x1ae00981770392 0x19c23e83e10a3d 0x1024293855102fa 0x5b403585eb14d6)) (q (w 0x1d8c0c383031012 0x133c3ce87970dca 0x4c00380e90a16 0x1a40bb859b0416) (w 0x44031806104f2 0x4c00380e905a6 0x540744011800a 0x560088013000e)))))))) (q (q (q (q (q (q (q (w 0x39c02e83bf0025 0x1c074801106c2 0x13a4203405d8026 0x264030c029122e) (w 0x80400681530a52 0x1d6402e823502da 0x1e5c3cd823b0ec6 0x17dc267860d0f22)) (q (w 0x5402f82250b36 0x3a40088177000a 0x392006c013000e 0x1c07480df000a) (w 0x10a00ac0110026 0x2448b849f09d2 0x87448b40098026 0x1e4411d81d10087))) (q (q (w 0x12c08a405d8026 0x1c44288852707ce 0xf1c62180fb06c6 0x245c24f80ff078a) (w 0x1564004868b0ebe 0x260bb82010026 0x8ec0e880430025 0x50c1ee4043800a)) (q (w 0x1ad43af82130266 0x2da426680090086 0x2b740b6805d0c12 0x37c00a8201018a) (w 0x79c00380e90022 0x1400681ed00a2 0x18c2fb81770b36 0x67400940078026)))) (q (q (q (w 0x340f68063000e 0x46c0094007800a 0x1c004c279000a 0xf8c657860e800f) (w 0xc9c4e3400d89a2 0x362cc800c8023 0x5612d83f102c1 0x460b280890021)) (q (w 0x3d400380ef1215 0xd5414683d88087 0x1c025c0ef01ee 0xcec044823880bb) (w 0xd41508327058a 0xefc1468baf1846 0x3840ae800504c2 0x4c00380f701de))) (q (q (w 0x18c185884a80c7 0x1c077816302da 0x1740f6800501ee 0xdc163405d83da) (w 0x44c18480a10232 0xe0201bc0ef0242 0xabc15082c70172 0xa34077801102de)) (q (w 0x4401a80368023 0x462ff80ed0066 0x11ec0098007000a 0x140134063879a) (w 0x1fa034c06300cf 0x1ae004801309d2 0x1be10282b912c9 0x308c0d7808b0f41))))) (q (q (q (q (w 0x1ce0be8007006a 0x244094879f00dd 0x4c2fb81770b26 0x1d600484cd098e) (w 0x4a45d78c8d0f51 0x8c039858306be 0x16c169820500d6 0x1c0bb855102fa)) (q (w 0x18c03480130bee 0x2426684c7098a 0x14403580748047 0x81402e802301b6) (w 0x1c031805b05a6 0xb1a011c17700d2 0xcc14e8381017a 0xdc077816f051a))) (q (q (w 0xde18380050067 0x1c01a800701de 0xb4c1028049175e 0x18c003805b00d7) (w 0x8e011806902ee 0xce07783070065 0x1bc36d86fb0025 0x2eba037c1770122)) (q (w 0x16442c9806f006e 0x8c287805d01de 0x1334263817700d2 0x18c02d82d30012) (w 0x155406d8051000e 0x16c16982050046 0x5dc034800700c6 0x5dc034805b00d6)))) (q (q (q (w 0x10c1128063000e 0x30422d402383ce 0x4c0118102806f 0x1f7c02789168047) (w 0x40c0b380090046 0x4c0038163015a 0x7841508c228087 0x24d41df8baf06fa)) (q (w 0x4c081821b0086 0x10e00380ad113a 0x23bc48b849d08cd 0xa0c1c381e5005a) (w 0x40c00382d10012 0x202442585ff0026 0x2d840408031000a 0x1e743cd86e50eb2))) (q (q (w 0x8c00484cf0a16 0xb60bb80130206 0xb4c01684450205 0x5b400280130086) (w 0x17dc2678782805b 0x4c0118009126a 0xc340bb802d0a1e 0x40c31a804305a6)) (q (w 0xb60b680050026 0x8c00482d90889 0x16c1698067040a 0x5dc00380130206) (w 0x540dd4031805a 0xd5425784970272 0x1e7437283230192 0x2ebc18780090a16)))))) (q (q (q (q (q (w 0x19c10280230126 0x4c081805b05a6 0x1bea00ac177000e 0x23bc0be800d008e) (w 0x1e4430187df002a 0x1b9419180cf01ae 0xc3c004850b0f3a 0xc44048093175e)) (q (w 0x8c0bb8067040a 0x40c016805b05a6 0x40c22280070026 0x4a006c0050026) (w 0x814011800905b2 0x47c1a1401582ee 0x63c282846d083e 0x4c08183550012))) (q (q (w 0x1bec5d74031895e 0x2624274803105ee 0xf843c8850f122e 0x81426785f70eca) (w 0x142c3cd875902ee 0x5440480090046 0x40c02d82d300ce 0xb400680070026)) (q (w 0x1e6c11d875900c2 0x133c28587650f22 0x81401180090bee 0xb402d82d300ce) (w 0x5dc00380130206 0x17c49a4007801a 0x1e0f38005000e 0x330400340098a32)))) (q (q (q (w 0x4e05d8006801b 0x1a00ac06d000d 0x15e400340238aea 0xc61f78006805b) (w 0x1a021c573000d 0x14c400340478a66 0x1462968006809f 0x1a02dc3f9000d)) (q (w 0x168c003405d8ae2 0x186004829280bf 0x1a031c31f000d 0xbcc00340678672) (w 0x1ae500800680d3 0x1a036ccb1000d 0x2414a402b8056 0x5e00b80068013))) (q (q (w 0x1a02cc059000d 0xbc4003406f8e46 0x1d627e800680e7 0x1a03cc9bd000d) (w 0x5ac003403d807a 0x206098800680f7 0x1a041cc0f000d 0x65c003407d80fa)) (q (w 0x21e1c98006810b 0x1a044c297000d 0x41c003408b8446 0x23e0938006811b) (w 0x1a048cb51000d 0x614003400b8016 0x10f4155804e800f 0x6c465404f80d2))))) (q (q (q (q (w 0x3ac110401b9012 0x864043405b80b6 0x1b41a54007800e 0x20c03c408781be) (w 0x1e003800e80f3 0x1f200bc031002e 0x12bc070806b00de 0xb0a037c05d0062)) (q (w 0x3dc05583d90212 0x4da049c35502e6 0x256285879d0dca 0x14204bc9770151) (w 0x34c04a408b8116 0x10c041807a812b 0x15c595801080f7 0xb4c477889d1096))) (q (q (w 0x26600a800d1012 0x24d4404809505a5 0x245a04ac07b0132 0x23743ef81fd0082) (w 0x22744258011002a 0x1ec00682d311de 0x2c411d871e8023 0x212c28582470f22)) (q (w 0x24d416988ef113a 0x43400887df11ba 0x54006807b012a 0x98401340118c6a) (w 0x19c61140278022 0x16c007404180c6 0x6643728428801f 0x1e7400f81f308e2)))) (q (q (q (w 0x54402488a5133e 0x10400784c513c6 0x245c1fe84e90782 0xa3401980ef175e) (w 0x17dc46e87df006a 0x3447784a3126a 0x5419b82351012 0x6843468b6c803f)) (q (w 0x20244778235003e 0xb4c19b800d126a 0x91407d401f8022 0x19643cb8277017e) (w 0x1b844a381ab0332 0x540fe83250f86 0x1c423784788067 0x88400783e103b6))) (q (q (w 0x272007c01507fa 0x22944cf846f08e2 0x17142e1800f098a 0xff42748b5d114e) (w 0x32406680d5122e 0x128c02b8c830066 0x202447782350bee 0x343ef88dd126a)) (q (w 0x540138011066e 0x23bc01f8234801f 0xb4c00f800f1012 0x3e0088337001a) (w 0x229c0d2819501f9 0x12c267811d114a 0x13a45ae85c50b86 0x245c6418c1107fa))))))) (q (q (q (q (q (q (w 0x1f7c46e893511de 0x24a00fc015001a 0x14c00a403381e2 0x315c1e18362807f) (w 0x17141fe803f0e2e 0xfe00a8b5d0b86 0x167c266846f1665 0xff4453803e8083)) (q (w 0x542fb84e90082 0x4740ca83c8807f 0x1bd401f8baf0066 0x17142e180410286) (w 0xff42748b5d114e 0x245c2fb8c831822 0x237449a88ef046a 0xf34007801f0fbe))) (q (q (w 0x9c0088337001a 0x22a007c025002a 0x1a402340118086 0x96047801f8112) (w 0x3c0b9402783de 0x1fa007c00504f2 0x123c01240339362 0xcc0888043001e)) (q (w 0x540f6800d0052 0x1b4199400d82da 0x34007836101ce 0x674404400d800a) (w 0x1114007800d010e 0x360078013000a 0x5ca007c06d193d 0x40c006c279001a)))) (q (q (q (w 0x96062814a8027 0xb4a014c00d01d1 0x6e00680050036 0xb6018802d008d) (w 0x512015c0750055 0xd4003804f0136 0x1e009801b0246 0x1744c480790055)) (q (w 0x7a019c0150036 0x6c247803d0086 0x7fc01b8bcc803f 0x293c509868f03e2) (w 0xb9464b80570e06 0x23bc00f81111906 0x6b4003831b0066 0xa400d88dd0fbe))) (q (q (w 0x197c04b4033802a 0x745f6879d08da 0x8d42c8893501fe 0x984247802d03d2) (w 0xc401981ad0026 0xa400d805d122e 0x1744c4802b002a 0xea015c0150036)) (q (w 0x1140ba80b70182 0x29343ac8055148e 0x1c1c0f881ff0d1e 0x325c5098a4f0e06) (w 0x1c17281ad099e 0x1e00a80570052 0x1c49a801303d1 0x23bc00f81111906))))) (q (q (q (q (w 0x5446e80330056 0x2442594007800a 0x6e00d80810046 0x239a00fc1d1000d) (w 0x128c24f801f0036 0x4c0de81ed000e 0x232a009c10d000f 0x44088401b801a)) (q (w 0x92c06c4011806a 0x250c532894b0412 0x1a0437f87010476 0x2e74453801908c6) (w 0x252a00cc04d0026 0x8ec3728a6500ca 0xff400c87910f3a 0x237411a88ef122e))) (q (q (w 0x4403782d30fbe 0x1c00a80130036 0x251c013831c8033 0x8d4021830d025e) (w 0xb4c3ef88dd0222 0x4600d80110032 0x4408880730041 0x2eba008c015000e)) (q (w 0x242fe801982e2 0x54003800b11ba 0x1bcc03b80188013 0x1f7c00487730dca) (w 0x842004c00711ba 0x9ec4b0820303e6 0x8ec3728171175e 0x229c00487910f3a)))) (q (q (q (w 0x23743ef891707fa 0x4c00b88ef1196 0x260068007002a 0x1842088b470365) (w 0x69c00e860d0bf2 0xb8c10a4013899e 0x4c3ce870908be 0xe41fe84e309d6)) (q (w 0x23bc00481a7122e 0x2c46e87df002e 0x2600680151196 0xd2400180f30335) (w 0xff425b823d048a 0xc3444e88ef122e 0x40c465800b0002 0x1f2000c00d002a))) (q (q (w 0x1ac257800380be 0x4416980090002 0xc0354001800e 0x6000849b0042) (w 0x1444a3812f0069 0x8d402180831296 0x23743ef82d30222 0x162001c00d1196)) (q (w 0x79400180c7010a 0x32407082d31196 0x600680070002 0x39c42583650119) (w 0x1b40124003800e 0x3446583ad175e 0x3e00780068013 0x245c0bf849d1275)))))) (q (q (w 0x1ac0ac88ef039e 0x16442cb859f055a 0x29343ac801d04ea 0x1c1c373869f12ba) (w 0x69c37f87010e06 0x91c0048215099e 0x2c172800f113a 0xbc3ef88dd0006)) (q (w 0x5400080e71196 0x7a2000c00d000e 0x1400089350206 0x40c0de4001801a) (w 0xd0002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h56 h58 h59 h60 h64 h73 h105 h107 h109 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2472020 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3952 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,Z877,(R (R Z1813 u97 97) u107 107),(R u57 Z3117 57)⟩,⟨⟨(R Z272 u5 5),Z4029,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1004,(R u106 (R u105 Z2144 105) 106),Z3415⟩,⟨⟨Z509,Z4122,Z509,Z509⟩,(R u120 Z1224 120),(R Z2456 u64 64),Z3615⟩,⟨(R u31 (R u7 Z725 7) 31),(R (R Z1497 u95 95) u125 125),Z2693,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3970,(R u1 Z44 1),(R u1 Z44 1)⟩,Z902,Z1867,(R u128 Z3291 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4049,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1058,Z2232,Z3454⟩,⟨⟨Z579,(R Z4150 u60 60),Z579,Z579⟩,(R (R Z1312 u28 28) u58 58),(R Z2562 u58 58),Z3660⟩,⟨Z771,Z1544,(R Z2776 u56 56),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3989,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z921,(R u37 Z1907 37),Z3317⟩,⟨⟨(R u1 Z389 1),Z4069,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1112,(R u37 Z2291 37),Z3519⟩,⟨Z609,(R (R (R Z1389 u89 89) u95 95) u123 123),(R Z2618 u59 59),Z3724⟩,⟨Z795,(R u31 Z1568 31),Z2806,Z3907⟩⟩,⟨⟨⟨Z182,Z4010,Z182,Z182⟩,Z970,(R u37 (R u7 Z1973 7) 37),Z3341⟩,⟨⟨(R u106 Z479 106),Z4101,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1184,Z2382,Z3568⟩,⟨Z687,Z1432,Z2677,Z3776⟩,⟨(R u1 Z823 1),Z1712,(R u128 (R u120 Z2902 120) 128),(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3957 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z881,Z1821,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z290,Z4034,Z290,Z290⟩,Z1020,(R u106 Z2158 106),Z3427⟩,⟨⟨Z525,Z4128,Z525,Z525⟩,(R u120 Z1228 120),(R Z2461 u64 64),Z3619⟩,⟨(R u71 Z746 71),Z1529,(R u37 Z2710 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3975,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,(R u37 Z1873 37),(R u128 Z3297 128)⟩,⟨⟨(R u7 Z339 7),Z4054,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1088,(R u106 Z2261 106),Z3481⟩,⟨⟨Z588,(R Z4155 u60 60),Z588,Z588⟩,Z1328,(R Z2567 u58 58),Z3666⟩,⟨Z775,Z1550,Z2784,Z3886⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,Z932,(R u37 Z1913 37),Z3322⟩,⟨⟨Z440,Z4074,Z440,Z440⟩,Z1127,Z2333,Z3530⟩,⟨Z628,(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R Z2642 u113 113) u123 123),Z3749⟩,⟨Z799,(R u31 Z1574 31),(R Z2830 u56 56),Z3913⟩⟩,⟨⟨⟨Z186,Z4015,Z186,Z186⟩,Z976,(R u101 (R u71 Z1999 71) 101),Z3375⟩,⟨⟨Z483,Z4107,Z483,Z483⟩,Z1196,Z2388,Z3574⟩,⟨Z700,Z1436,Z2681,Z3784⟩,⟨(R u65 Z843 65),(R Z1737 u42 42),(R u57 Z2925 57),Z3938⟩⟩⟩,⟨⟨⟨⟨Z35,Z3961,Z35,Z35⟩,Z887,Z1839,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4039,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1025,(R (R Z2191 u41 41) u59 59),Z3436⟩,⟨⟨(R Z567 u28 28),(R Z4140 u107 107),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1244 57),(R u57 Z2493 57),Z3641⟩,⟨Z759,Z1534,Z2753,Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3980,(R u65 Z67 65),(R u65 Z67 65)⟩,Z910,(R u37 Z1880 37),(R u128 Z3303 128)⟩,⟨⟨(R u7 Z343 7),Z4059,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1098 u30 30),(R u106 Z2265 106),Z3501⟩,⟨⟨Z593,Z4160,Z593,Z593⟩,(R (R Z1337 u89 89) u122 122),(R (R Z2592 u113 113) u122 122),Z3690⟩,⟨Z779,(R u31 Z1556 31),(R u120 Z2792 120),Z3898⟩⟩,⟨⟨⟨Z158,Z3999,Z158,Z158⟩,Z947,(R u101 Z1937 101),Z3327⟩,⟨⟨Z451,Z4079,Z451,Z451⟩,(R u31 (R u7 Z1143 7) 31),Z2349,Z3546⟩,⟨Z670,Z1424,Z2647,Z3758⟩,⟨Z805,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u120 Z2837 120),(R Z3923 u107 107)⟩⟩,⟨⟨⟨Z190,Z4019,Z190,Z190⟩,Z989,Z2029,Z3385⟩,⟨⟨(R Z487 u73 73),Z4112,(R Z487 u73 73),(R Z487 u73 73)⟩,(R u120 Z1212 120),Z2401,Z3593⟩,⟨Z704,Z1440,(R u120 Z2685 120),Z3791⟩,⟨Z865,(R u106 Z1753 106),(R u128 Z3096 128),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3965,(R u1 Z40 1),(R u1 Z40 1)⟩,Z895,Z1845,(R u31 Z3226 31)⟩,⟨⟨(R u71 Z321 71),Z4044,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1049 u5 5),(R (R Z2196 u41 41) u59 59),Z3445⟩,⟨⟨(R Z572 u28 28),(R Z4145 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1256,Z2541,Z3653⟩,⟨Z765,Z1538,Z2770,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3984,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z914,(R u101 Z1889 101),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨(R u71 Z365 71),Z4064,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1104,Z2269,Z3510⟩,⟨⟨Z598,Z4167,Z598,Z598⟩,(R u31 Z1353 31),Z2601,Z3718⟩,⟨Z788,(R u31 Z1560 31),Z2796,Z3903⟩⟩,⟨⟨⟨Z164,Z4003,Z164,Z164⟩,Z958,Z1957,Z3335⟩,⟨⟨(R Z462 u42 42),Z4091,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u71 Z1174 71),(R u106 Z2372 106),Z3557⟩,⟨(R Z678 u30 30),Z1428,Z2663,Z3762⟩,⟨Z810,(R Z1653 u95 95),(R u128 (R u120 Z2896 120) 128),Z3927⟩⟩,⟨⟨⟨Z264,Z4024,Z264,Z264⟩,(R Z995 u28 28),(R u120 Z2053 120),Z3395⟩,⟨⟨Z497,Z4118,Z497,Z497⟩,Z1219,(R (R Z2434 u107 107) u109 109),Z3610⟩,⟨(R u31 (R u7 Z719 7) 31),Z1447,Z2689,Z3821⟩,⟨Z871,(R u106 Z1758 106),(R u57 Z3110 57),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3953,(R u1 Z7 1),(R u1 Z7 1)⟩,Z878,(R (R Z1817 u97 97) u107 107),(R u57 Z3118 57)⟩,⟨⟨Z284,(R Z4031 u60 60),Z284,Z284⟩,Z1017,(R u106 (R u105 Z2145 105) 106),Z3417⟩,⟨⟨Z514,Z4123,Z514,Z514⟩,Z1225,(R Z2458 u64 64),Z3616⟩,⟨(R u71 Z733 71),(R (R (R Z1499 u89 89) u95 95) u125 125),Z2700,Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3972 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,Z903,Z1868,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z334,Z4050,Z334,Z334⟩,Z1067,Z2241,Z3456⟩,⟨⟨Z581,Z4151,Z581,Z581⟩,(R (R Z1313 u30 30) u58 58),(R Z2563 u58 58),Z3661⟩,⟨Z772,Z1545,(R u120 Z2780 120),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3991 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z922,(R u37 Z1908 37),Z3318⟩,⟨⟨(R u1 Z392 1),(R Z4071 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1123,(R Z2299 u41 41),Z3521⟩,⟨Z612,(R (R (R Z1390 u89 89) u95 95) u123 123),(R Z2619 u59 59),Z3732⟩,⟨Z796,(R u31 Z1569 31),Z2817,Z3908⟩⟩,⟨⟨⟨Z183,Z4011,Z183,Z183⟩,Z971,(R u37 (R u7 Z1974 7) 37),Z3351⟩,⟨⟨Z480,Z4103,Z480,Z480⟩,Z1187,Z2383,Z3569⟩,⟨Z688,Z1433,(R u120 Z2678 120),Z3778⟩,⟨(R u1 Z825 1),Z1724,(R u128 (R u120 Z2903 120) 128),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3958,(R u65 Z22 65),(R u65 Z22 65)⟩,Z882,Z1825,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z293,Z4035,Z293,Z293⟩,Z1021,(R (R u106 Z2169 106) u122 122),Z3432⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4129,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1229,(R u128 Z2477 128),Z3620⟩,⟨(R u71 Z749 71),Z1531,(R u37 Z2712 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3977 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,Z907,(R u37 Z1874 37),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R u7 Z340 7),Z4055,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1089,(R u106 Z2262 106),Z3483⟩,⟨⟨Z589,Z4156,Z589,Z589⟩,Z1331,(R (R Z2588 u113 113) u122 122),Z3668⟩,⟨Z776,Z1552,Z2786,Z3895⟩⟩,⟨⟨⟨Z155,(R Z3996 u60 60),Z155,Z155⟩,Z938,(R u37 Z1915 37),Z3323⟩,⟨⟨Z441,(R Z4076 u60 60),Z441,Z441⟩,Z1128,Z2339,Z3531⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1421,(R Z2643 u113 113),Z3753⟩,⟨Z801,(R u31 Z1579 31),(R u120 Z2833 120),Z3915⟩⟩,⟨⟨⟨Z187,Z4016,Z187,Z187⟩,Z977,(R u101 (R u71 Z2000 71) 101),Z3380⟩,⟨⟨(R u106 Z484 106),Z4108,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1199,Z2389,Z3575⟩,⟨Z701,Z1437,Z2682,Z3786⟩,⟨(R u65 Z849 65),(R u106 Z1749 106),(R u57 Z2927 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3962,(R u1 Z36 1),(R u1 Z36 1)⟩,Z891,Z1840,(R u128 Z3200 128)⟩,⟨⟨(R u7 Z316 7),Z4040,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1032,(R (R Z2193 u41 41) u59 59),Z3437⟩,⟨⟨(R Z569 u28 28),(R Z4141 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 Z1245 57),(R u57 Z2497 57),Z3645⟩,⟨Z761,Z1535,Z2758,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3981,(R u65 Z69 65),(R u65 Z69 65)⟩,Z911,(R u37 Z1883 37),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u7 Z344 7),Z4060,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1101 u30 30),Z2266,Z3505⟩,⟨⟨Z595,Z4161,Z595,Z595⟩,(R (R Z1338 u89 89) u122 122),(R Z2593 u122 122),Z3691⟩,⟨Z780,(R u31 Z1557 31),(R u120 Z2793 120),Z3899⟩⟩,⟨⟨⟨Z159,Z4000,Z159,Z159⟩,Z948,(R u101 Z1939 101),Z3328⟩,⟨⟨Z452,Z4082,Z452,Z452⟩,(R u7 Z1148 7),(R Z2351 u42 42),Z3547⟩,⟨(R Z673 u30 30),Z1425,Z2650,Z3759⟩,⟨Z807,(R u128 Z1645 128),(R u120 Z2839 120),(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z192,Z4020,Z192,Z192⟩,(R Z991 u28 28),(R Z2034 u56 56),Z3386⟩,⟨⟨Z493,Z4113,Z493,Z493⟩,Z1213,Z2408,Z3596⟩,⟨Z705,Z1441,(R u120 Z2686 120),Z3792⟩,⟨Z866,Z1754,(R u128 Z3097 128),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3966,(R u1 Z41 1),(R u1 Z41 1)⟩,Z897,Z1849,(R u31 Z3231 31)⟩,⟨⟨(R u71 Z322 71),Z4045,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1051,Z2223,Z3446⟩,⟨⟨Z574,(R Z4146 u107 107),Z574,Z574⟩,Z1288,Z2548,Z3654⟩,⟨Z768,Z1539,Z2771,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3985,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z916,(R u101 Z1896 101),(R u128 Z3309 128)⟩,⟨⟨(R u71 Z367 71),Z4065,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1107,(R Z2274 u107 107),Z3512⟩,⟨Z599,(R u31 Z1358 31),Z2606,Z3719⟩,⟨Z790,(R u31 Z1562 31),Z2798,Z3904⟩⟩,⟨⟨⟨Z178,Z4005,Z178,Z178⟩,Z961,Z1958,Z3337⟩,⟨⟨(R Z465 u42 42),Z4093,(R Z465 u42 42),(R Z465 u42 42)⟩,(R Z1177 u95 95),(R u106 Z2373 106),Z3563⟩,⟨Z680,Z1429,(R u120 Z2674 120),Z3763⟩,⟨Z811,(R u37 (R u1 Z1666 1) 37),(R u120 Z2897 120),Z3928⟩⟩,⟨⟨⟨Z267,(R Z4026 u107 107),Z267,Z267⟩,(R Z996 u28 28),(R u120 Z2054 120),Z3397⟩,⟨⟨Z499,Z4119,Z499,Z499⟩,(R u120 Z1221 120),Z2435,Z3612⟩,⟨(R u7 Z720 7),(R Z1472 u30 30),(R u120 Z2690 120),Z3823⟩,⟨Z873,Z1765,(R u57 Z3111 57),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3954,(R u1 Z17 1),(R u1 Z17 1)⟩,Z879,Z1818,Z3158⟩,⟨⟨Z285,Z4032,Z285,Z285⟩,Z1018,(R u106 (R u105 Z2150 105) 106),Z3424⟩,⟨⟨Z515,(R Z4126 u60 60),Z515,Z515⟩,(R u120 Z1226 120),(R Z2459 u64 64),Z3617⟩,⟨(R u71 Z736 71),Z1527,(R u37 Z2703 37),Z3835⟩⟩,⟨⟨⟨Z61,Z3973,Z61,Z61⟩,Z904,Z1869,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R u7 Z336 7),Z4051,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1072 u69 69),(R (R Z2247 u42 42) u60 60),Z3458⟩,⟨⟨Z582,Z4152,Z582,Z582⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2565 u58 58),Z3663⟩,⟨Z773,Z1546,(R u120 Z2781 120),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3992,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z924,(R u37 Z1911 37),Z3319⟩,⟨⟨(R u1 Z398 1),Z4072,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1124,Z2329,Z3524⟩,⟨(R Z621 u5 5),(R (R Z1391 u89 89) u123 123),(R Z2620 u59 59),Z3733⟩,⟨Z797,(R u31 Z1571 31),Z2824,Z3909⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,Z973,(R u101 (R u71 Z1988 71) 101),Z3372⟩,⟨⟨(R u106 Z481 106),Z4104,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1193,Z2385,Z3570⟩,⟨Z694,Z1434,(R u120 Z2679 120),Z3780⟩,⟨Z833,Z1728,(R u120 Z2908 120),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,Z883,Z1831,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z304 7),Z4036,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1022,Z2177,Z3433⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,(R u57 Z1239 57),Z2483,Z3632⟩,⟨(R Z754 u95 95),Z1532,(R u101 Z2736 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,Z908,(R u37 Z1876 37),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R u7 Z341 7),(R Z4057 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1095,(R u106 Z2263 106),Z3488⟩,⟨⟨Z590,Z4157,Z590,Z590⟩,(R Z1335 u89 89),(R (R Z2589 u113 113) u122 122),Z3670⟩,⟨Z777,(R u31 Z1554 31),(R u120 Z2790 120),Z3896⟩⟩,⟨⟨⟨Z156,Z3997,Z156,Z156⟩,Z943,(R u101 Z1933 101),Z3324⟩,⟨⟨Z443,Z4077,Z443,Z443⟩,Z1129,Z2343,Z3534⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1422,(R (R Z2644 u113 113) u123 123),Z3754⟩,⟨Z802,Z1606,(R u120 Z2834 120),Z3918⟩⟩,⟨⟨⟨Z188,Z4017,Z188,Z188⟩,Z980,Z2011,Z3382⟩,⟨⟨(R u106 Z485 106),Z4109,(R u106 Z485 106),(R u106 Z485 106)⟩,(R Z1205 u56 56),Z2392,Z3579⟩,⟨Z702,Z1438,Z2683,Z3787⟩,⟨(R (R Z859 u89 89) u113 113),Z1750,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3963,(R u1 Z37 1),(R u1 Z37 1)⟩,Z892,Z1842,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4042 u107 107),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1041,(R (R Z2194 u41 41) u59 59),Z3439⟩,⟨⟨(R Z570 u28 28),(R Z4142 u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 Z1250 57),(R u57 Z2499 57),Z3651⟩,⟨Z762,Z1536,Z2760,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3982,(R u65 Z71 65),(R u65 Z71 65)⟩,Z912,(R u37 Z1885 37),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z360,(R Z4062 u60 60),Z360,Z360⟩,(R Z1102 u30 30),Z2267,Z3508⟩,⟨⟨Z596,(R Z4165 u60 60),Z596,Z596⟩,(R (R Z1339 u89 89) u122 122),Z2594,Z3696⟩,⟨Z785,(R u31 Z1558 31),(R u120 Z2794 120),Z3900⟩⟩,⟨⟨⟨Z160,Z4001,Z160,Z160⟩,Z950,(R u101 Z1940 101),Z3331⟩,⟨⟨Z454,(R Z4087 u107 107),Z454,Z454⟩,(R u31 (R u7 Z1149 7) 31),(R u106 Z2368 106),Z3551⟩,⟨(R Z675 u30 30),Z1426,Z2651,Z3760⟩,⟨Z808,(R u128 Z1648 128),Z2858,Z3925⟩⟩,⟨⟨⟨Z247,Z4022,Z247,Z247⟩,(R Z992 u28 28),(R Z2035 u56 56),Z3388⟩,⟨⟨Z494,(R Z4116 u107 107),Z494,Z494⟩,(R u120 Z1215 120),(R (R Z2429 u107 107) u109 109),Z3608⟩,⟨(R u7 Z710 7),Z1445,Z2687,Z3816⟩,⟨Z868,(R u106 Z1755 106),(R (R Z3102 u122 122) u123 123),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3968,(R u1 Z42 1),(R u1 Z42 1)⟩,Z899,Z1865,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z4047 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1054,Z2228,Z3449⟩,⟨⟨Z576,Z4147,Z576,Z576⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2554,Z3656⟩,⟨Z769,Z1540,Z2772,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z917,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R u71 Z369 71),Z4067,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1109,(R u37 Z2278 37),Z3514⟩,⟨Z602,(R (R Z1365 u28 28) u59 59),(R Z2615 u59 59),Z3721⟩,⟨Z791,(R u31 Z1563 31),Z2799,Z3905⟩⟩,⟨⟨⟨Z180,Z4007,Z180,Z180⟩,Z964,(R u37 (R u7 Z1962 7) 37),Z3338⟩,⟨⟨Z477,(R Z4097 u60 60),Z477,Z477⟩,Z1182,(R u106 Z2374 106),Z3564⟩,⟨Z682,Z1430,Z2675,Z3764⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1672 1) 37),(R u128 (R u120 Z2899 120) 128),Z3929⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4027,(R Z269 u5 5),(R Z269 u5 5)⟩,Z998,(R u120 Z2056 120),Z3408⟩,⟨⟨Z500,Z4120,Z500,Z500⟩,Z1222,Z2437,Z3613⟩,⟨(R u31 (R u7 Z722 7) 31),(R (R (R Z1495 u89 89) u95 95) u125 125),(R u120 Z2691 120),Z3824⟩,⟨Z875,Z1773,(R u57 Z3112 57),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3955,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z880,Z1819,Z3166⟩,⟨⟨Z287,Z4033,Z287,Z287⟩,Z1019,(R u106 (R u105 Z2152 105) 106),Z3425⟩,⟨⟨Z519,(R Z4127 u60 60),Z519,Z519⟩,(R u120 Z1227 120),(R Z2460 u64 64),Z3618⟩,⟨(R u71 Z742 71),Z1528,(R u37 Z2706 37),Z3837⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3974,(R u65 Z62 65),(R u65 Z62 65)⟩,Z905,Z1870,(R u128 Z3296 128)⟩,⟨⟨(R u7 Z337 7),Z4053,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1076,(R u106 Z2260 106),Z3469⟩,⟨⟨Z583,Z4153,Z583,Z583⟩,Z1325,(R Z2566 u58 58),Z3665⟩,⟨Z774,Z1548,(R u120 Z2783 120),Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3993,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z926,(R u37 Z1912 37),Z3321⟩,⟨⟨(R Z410 u41 41),Z4073,(R Z410 u41 41),(R Z410 u41 41)⟩,Z1126,Z2332,Z3528⟩,⟨(R Z625 u5 5),(R (R Z1392 u95 95) u123 123),(R (R Z2641 u113 113) u123 123),Z3746⟩,⟨Z798,(R u31 Z1572 31),(R Z2829 u56 56),Z3910⟩⟩,⟨⟨⟨Z185,(R Z4014 u60 60),Z185,Z185⟩,Z974,(R u101 (R u71 Z1997 71) 101),Z3373⟩,⟨⟨(R u106 Z482 106),(R Z4106 u107 107),(R u106 Z482 106),(R u106 Z482 106)⟩,Z1194,Z2386,Z3572⟩,⟨Z699,Z1435,(R u120 Z2680 120),Z3783⟩,⟨(R u65 Z840 65),(R Z1734 u42 42),(R u57 Z2923 57),Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3960,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z884,Z1837,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z306 7),Z4038,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1023,Z2188,Z3434⟩,⟨⟨Z551,Z4131,Z551,Z551⟩,(R u57 Z1242 57),(R u57 Z2490 57),Z3635⟩,⟨Z758,Z1533,(R (R Z2748 u113 113) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3979,(R u65 Z66 65),(R u65 Z66 65)⟩,Z909,(R u37 Z1879 37),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R u7 Z342 7),Z4058,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1097 u30 30),(R u106 Z2264 106),Z3500⟩,⟨⟨Z591,(R Z4159 u60 60),Z591,Z591⟩,(R (R Z1336 u89 89) u122 122),(R (R Z2591 u113 113) u122 122),Z3689⟩,⟨Z778,(R u31 Z1555 31),(R u120 Z2791 120),Z3897⟩⟩,⟨⟨⟨Z157,Z3998,Z157,Z157⟩,Z945,(R u101 Z1936 101),Z3325⟩,⟨⟨Z446,Z4078,Z446,Z446⟩,(R u31 (R u7 Z1137 7) 31),Z2345,Z3545⟩,⟨Z652,Z1423,(R Z2645 u123 123),Z3756⟩,⟨Z804,(R u31 Z1614 31),(R u120 Z2836 120),Z3920⟩⟩,⟨⟨⟨Z189,Z4018,Z189,Z189⟩,Z982,Z2022,Z3384⟩,⟨⟨(R u106 Z486 106),(R Z4111 u60 60),(R u106 Z486 106),(R u106 Z486 106)⟩,Z1210,Z2394,Z3589⟩,⟨Z703,Z1439,(R u120 Z2684 120),Z3789⟩,⟨Z864,(R u106 Z1752 106),(R u128 Z3095 128),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3964,(R u1 Z38 1),(R u1 Z38 1)⟩,Z894,Z1843,Z3211⟩,⟨⟨(R u71 Z320 71),Z4043,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1046 u5 5),(R Z2195 u59 59),Z3443⟩,⟨⟨(R Z571 u28 28),(R (R Z4144 u60 60) u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 Z1251 57),(R u57 Z2503 57),Z3652⟩,⟨Z764,Z1537,Z2762,Z3876⟩⟩,⟨⟨⟨Z87,Z3983,Z87,Z87⟩,Z913,(R u37 (R Z1888 u5 5) 37),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨(R u71 Z362 71),Z4063,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1103,Z2268,Z3509⟩,⟨⟨Z597,(R Z4166 u60 60),Z597,Z597⟩,Z1341,Z2600,Z3716⟩,⟨Z787,(R u31 Z1559 31),(R u120 Z2795 120),Z3902⟩⟩,⟨⟨⟨Z161,Z4002,Z161,Z161⟩,Z952,(R u101 Z1941 101),Z3333⟩,⟨⟨Z457,Z4089,Z457,Z457⟩,(R u71 Z1167 71),Z2370,Z3555⟩,⟨(R Z676 u30 30),Z1427,Z2657,Z3761⟩,⟨Z809,(R u128 Z1651 128),(R u128 (R u120 Z2887 120) 128),Z3926⟩⟩,⟨⟨⟨Z261,Z4023,Z261,Z261⟩,(R Z994 u28 28),(R u120 Z2049 120),Z3390⟩,⟨⟨Z496,(R Z4117 u107 107),Z496,Z496⟩,(R u120 Z1217 120),(R (R Z2430 u107 107) u109 109),Z3609⟩,⟨(R u31 (R u7 Z713 7) 31),Z1446,Z2688,Z3820⟩,⟨Z869,(R u106 Z1756 106),(R u57 Z3106 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3969,(R u1 Z43 1),(R u1 Z43 1)⟩,Z901,Z1866,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨(R u71 Z332 71),Z4048,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1056,Z2230,Z3452⟩,⟨⟨Z577,Z4148,Z577,Z577⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2560,Z3658⟩,⟨Z770,Z1543,Z2773,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z919,Z1905,(R u128 Z3313 128)⟩,⟨⟨Z386,Z4068,Z386,Z386⟩,Z1111,(R u37 Z2285 37),Z3515⟩,⟨Z605,(R (R Z1388 u89 89) u95 95),(R Z2616 u59 59),Z3722⟩,⟨Z794,(R u31 Z1566 31),Z2804,Z3906⟩⟩,⟨⟨⟨Z181,(R Z4009 u107 107),Z181,Z181⟩,Z966,(R u37 (R u7 Z1971 7) 37),Z3339⟩,⟨⟨Z478,Z4099,Z478,Z478⟩,Z1183,(R Z2379 u109 109),Z3566⟩,⟨Z683,Z1431,Z2676,Z3775⟩,⟨(R u1 Z819 1),(R u37 (R u1 Z1678 1) 37),(R u128 (R u120 Z2900 120) 128),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4028,(R Z270 u5 5),(R Z270 u5 5)⟩,Z999,(R u120 Z2057 120),Z3412⟩,⟨⟨Z503,Z4121,Z503,Z503⟩,(R u120 Z1223 120),Z2439,Z3614⟩,⟨(R u7 Z723 7),(R (R (R Z1496 u89 89) u95 95) u125 125),(R u120 Z2692 120),Z3825⟩,⟨Z876,Z1788,(R u57 Z3116 57),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
