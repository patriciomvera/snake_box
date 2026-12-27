import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2292763 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12080242740) (lf 286739) (lf 286739)) (lf 11476983971) (lf 8486430125394151096454) (lf 1974385)) (node (node (lf 112710479093893) (lf 14362001487) (lf 112710479093893) (lf 112710479093893)) (lf 8560118009301034107016) (lf 123709085524113) (lf 141304359002305)) (node (lf 99516339658901) (lf 132504104607913) (lf 9298154428528259072156) (lf 3244363)) (node (lf 121506572230805) (lf 69823216672815) (lf 7047274569) (lf 13087473688))) (node (node (node (lf 4630683653) (lf 117659958689846) (lf 4630683653) (lf 4630683653)) (lf 99517145063557) (lf 876623) (lf 9445818464106941382832)) (node (node (lf 1302663) (lf 139652204838996) (lf 1302663) (lf 1302663)) (lf 130304007577741) (lf 52232641372183) (lf 3260675)) (node (lf 47832447049751) (lf 32988905898004) (lf 8265145767599913156766) (lf 3244399)) (node (lf 6375596055) (lf 17114325167) (lf 128108541313192) (lf 10469531676))) (node (node (node (lf 581639) (lf 16913006656) (lf 581639) (lf 581639)) (lf 96218610196643) (lf 7315529805) (lf 974951)) (node (lf 11879456905) (lf 12819243183) (lf 696393) (lf 3211543)) (node (lf 18143619768341) (lf 101167352037526) (lf 843875) (lf 12080701492)) (node (lf 53330676293663) (lf 1153027620231119024) (lf 132507057873069) (lf 11274838056))) (node (node (node (lf 110510650499205) (lf 16107724912) (lf 110510650499205) (lf 110510650499205)) (lf 468396903785332744) (lf 909391) (lf 572024230805094494)) (node (lf 46732801122323) (lf 62126769446929) (lf 123709890977949) (lf 3178813)) (node (lf 120407194837147) (lf 12752076954) (lf 128108608413863) (lf 15033491552)) (node (lf 106113677893785) (lf 5704818693) (lf 110620845065368920025317422) (lf 1597612)))) (node (node (node (node (lf 1335429) (lf 123157382692916) (lf 1335429) (lf 1335429)) (lf 2751766563) (lf 44535120437257) (lf 508967238012370992)) (node (node (lf 918828891648401540) (lf 15436734566) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745468587) (lf 8855446076609906966672) (lf 141304224686305)) (node (lf 117110136316053) (lf 3691421747) (lf 69825498701855) (lf 3211601)) (node (lf 720662262378037388) (lf 12953575607) (lf 7584161833) (lf 116558433779736))) (node (node (node (lf 13221568645) (lf 16912924726) (lf 13221568645) (lf 13221568645)) (lf 810742502000967812) (lf 12175328519692063703106) (lf 974899)) (node (node (lf 1695919) (lf 16913186902) (lf 1695919) (lf 1695919)) (lf 8707655931444491223180) (lf 14430027926) (lf 3350935)) (node (lf 100615582834835) (lf 30239992635415) (lf 436900847076114464) (lf 3252619)) (node (lf 10805829783) (lf 9371810785588483047582) (lf 7449960547) (lf 13892812828))) (node (node (node (lf 1630343) (lf 1695811) (lf 1630343) (lf 1630343)) (lf 127005338443943) (lf 15906513101) (lf 8523800663)) (node (lf 14027202705) (lf 16040452267) (lf 598041) (lf 3244321)) (node (lf 101715094462613) (lf 101717107974297) (lf 6644342821) (lf 12886007872)) (node (lf 53330676293661) (lf 1153027619828400288) (lf 132507057627309) (lf 13892911144))) (node (node (node (lf 92919001391241) (lf 17047249022) (lf 92919001391241) (lf 92919001391241)) (lf 92919941079177) (lf 1958095) (lf 572022031244836926)) (node (lf 46732801155093) (lf 106114751783085) (lf 123709890928845) (lf 3309885)) (node (lf 14698143899) (lf 1392794) (lf 1071984270166769830) (lf 16107233392)) (node (lf 123708011454621) (lf 117111478853765) (lf 140203907735787) (lf 14228488276)))) (node (node (node (node (lf 1335443) (lf 139650057355316) (lf 1335443) (lf 1335443)) (lf 2751766533) (lf 936859236700815496) (lf 132507192107185)) (node (node (lf 253959) (lf 2064591) (lf 253959) (lf 253959)) (lf 15772016811) (lf 46734814781461) (lf 1157564759124345056)) (node (lf 7822230218758660702340) (lf 3691405331) (lf 105784551419033653416149022) (lf 3162463)) (node (lf 990879889489035404) (lf 106115691372719) (lf 7584161833) (lf 131951596797976))) (node (node (node (lf 11074183301) (lf 109964048269376) (lf 11074183301) (lf 11074183301)) (lf 30239321546787) (lf 1925325) (lf 811091)) (node (node (lf 3288473609) (lf 16913268832) (lf 3288473609) (lf 3288473609)) (lf 3288719403) (lf 712789) (lf 3326217)) (node (lf 118209782161559) (lf 531458844581576726) (lf 141302345474257) (lf 10201653272)) (node (lf 12819095707) (lf 35738289143856) (lf 15906726059) (lf 126454307012636))) (node (node (node (lf 40134925950981) (lf 14228676692) (lf 40134925950981) (lf 40134925950981)) (lf 127005875364007) (lf 15906611405) (lf 7986667575)) (node (lf 3025491222364862709779) (lf 8781505959783715651750) (lf 14832853147) (lf 3211559)) (node (lf 6789122479188201341064) (lf 106115288703145) (lf 57181181870116) (lf 1695751)) (node (lf 87046200935750735069642768) (lf 811075) (lf 1957999) (lf 126455112319016))) (node (node (node (lf 6198790635083801870468) (lf 117661166649416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128104984289445) (lf 62127843385361) (lf 140203773386943)) (node (lf 46732801122309) (lf 132504104607919) (lf 123709890863261) (lf 3178821)) (node (lf 33537051025429) (lf 173727132655644) (lf 1908841) (lf 17046757502)) (node (lf 123708011454609) (lf 954873085387358340) (lf 140203907735727) (lf 16107536496)))) (node (node (node (node (lf 1089541) (lf 109963377180726) (lf 1089541) (lf 1089541)) (lf 99517145063587) (lf 1044949476249731208) (lf 9445818464107210014928)) (node (node (lf 1187975) (lf 123159530176596) (lf 1187975) (lf 1187975)) (lf 95119232770189) (lf 120960574849172) (lf 3187075)) (node (lf 30238650343447) (lf 33538661720085) (lf 123710025162911) (lf 3342687)) (node (lf 6375612447) (lf 140200686117023) (lf 128108608430249) (lf 11544002588))) (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 1925315) (lf 2072789)) (node (node (lf 5436219409) (lf 139653412798566) (lf 5436219409) (lf 5436219409)) (lf 4228243495) (lf 712729) (lf 3260687)) (node (lf 6715326495144419672198) (lf 105015642742935) (lf 1153045214564941984) (lf 11275395112)) (node (lf 14966841503) (lf 106115691389105) (lf 7584194667) (lf 11544100904))) (node (node (node (lf 79790579942186610048679940) (lf 15033983072) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486322024707295297670) (lf 1695823) (lf 16980484317)) (node (lf 1220629) (lf 62126769446959) (lf 51133398294557) (lf 3244331)) (node (lf 828750302635278472) (lf 864792845495992488) (lf 4353927054535982596134) (lf 14228185172)) (node (lf 106113677910169) (lf 5167980613) (lf 62129856897071) (lf 12081004596))) (node (node (node (lf 95118293082253) (lf 16913072200) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123428) (lf 132506252353741) (lf 1153061708313116862)) (node (lf 117108257235091) (lf 106114751766673) (lf 139103053717661) (lf 3293511)) (node (lf 51131384569877) (lf 35738356211743) (lf 7047274537) (lf 98966247473176)) (node (lf 3422855203) (lf 98530627489893313900199942) (lf 8855513644349823500462) (lf 105565196386356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13893009460) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 93469629776035) (lf 8486466157489704943750) (lf 62129856946225)) (node (node (lf 112711552835717) (lf 14362992726) (lf 112711552835717) (lf 112711552835717)) (lf 163830319898658) (lf 132505178546321) (lf 141304358904033)) (node (lf 117108525703317) (lf 132503030800529) (lf 1826911) (lf 3260747)) (node (lf 121506572230797) (lf 69823216672799) (lf 7047274537) (lf 109961363914776))) (node (node (node (lf 4630814725) (lf 123157516910646) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 745539) (lf 9445818463007429755056)) (node (node (lf 1433735) (lf 123159664394326) (lf 1433735) (lf 1433735)) (lf 130303739076749) (lf 14899929286) (lf 3285391)) (node (lf 84023517438318590189256710) (lf 12148056213) (lf 9371954918371161129118) (lf 3285391)) (node (lf 6375858207) (lf 17114325151) (lf 131957033337000) (lf 13087506460))) (node (node (node (lf 1122439) (lf 139650862661696) (lf 1122439) (lf 1122439)) (lf 100616656707747) (lf 7315497029) (lf 974935)) (node (lf 14026940553) (lf 16040468655) (lf 696345) (lf 3277079)) (node (lf 2214797335) (lf 104465886920854) (lf 876643) (lf 12214255623)) (node (lf 18143888220177) (lf 1153027620231119008) (lf 139104127639725) (lf 13087604776))) (node (node (node (lf 92919001325701) (lf 2064451) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277372936) (lf 1712335) (lf 572024230805094462)) (node (lf 29139004497941) (lf 11215908654132681310224) (lf 139103053766869) (lf 3195197)) (node (lf 10537361555) (lf 1556650) (lf 131407143297191) (lf 15435874311)) (node (lf 123705863938201) (lf 97926090784102505085681668) (lf 110621361578709332567638062) (lf 13423181896)))) (node (node (node (node (lf 1597573) (lf 126455917625396) (lf 1597573) (lf 1597573)) (lf 3557072931) (lf 3837283095438648967176) (lf 508966138500743216)) (node (node (lf 918828892453707908) (lf 16107044943) (lf 918828892453707908) (lf 918828892453707908)) (lf 11611234467) (lf 6107603027) (lf 141304224686273)) (node (lf 99516339626117) (lf 3557187619) (lf 69825364451415) (lf 3244369)) (node (lf 990879889489084564) (lf 12953575599) (lf 860233) (lf 117657945423896))) (node (node (node (lf 10000375941) (lf 139650191573046) (lf 10000375941) (lf 10000375941)) (lf 810742502202318980) (lf 1695949) (lf 1007715)) (node (node (lf 927837191354318982) (lf 139652339056726) (lf 927837191354318982) (lf 927837191354318982)) (lf 1062946280693907596) (lf 122060220711062) (lf 3178761)) (node (lf 118207768879251) (lf 34638307581975) (lf 123710025212113) (lf 3187075)) (node (lf 12819112095) (lf 1581121) (lf 8255299691) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 1597519) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 14832738501) (lf 8523800631)) (node (lf 7674638256168252833928) (lf 12819226791) (lf 1794139) (lf 3277089)) (node (lf 88520954929289) (lf 106115288719529) (lf 7315431461) (lf 1105987)) (node (lf 35736342700049) (lf 565315) (lf 139104127393965) (lf 116559507521576))) (node (node (node (lf 110511187435657) (lf 13422420040) (lf 110511187435657) (lf 110511187435657)) (lf 128104447402149) (lf 1712209) (lf 141304358887647)) (node (lf 29139004465157) (lf 132503030849709) (lf 139103322218709) (lf 3326269)) (node (lf 14698111123) (lf 12752076954) (lf 127558852591782) (lf 2064391)) (node (lf 106113677861009) (lf 117111747289221) (lf 132507192090799) (lf 14362706006)))) (node (node (node (node (lf 1597587) (lf 105565330604086) (lf 1597587) (lf 1597587)) (lf 3557072901) (lf 8560226109437932765320) (lf 141303419363561)) (node (node (lf 647199) (lf 17046683727) (lf 647199) (lf 647199)) (lf 1053937981860438178) (lf 5704818709) (lf 1157564759124345024)) (node (lf 7822230220957683957892) (lf 1482805) (lf 123710025195735) (lf 3211615)) (node (lf 1302559) (lf 106115691372703) (lf 62129453998121) (lf 16912678936))) (node (node (node (lf 13221666949) (lf 12885549120) (lf 13221666949) (lf 13221666949)) (lf 30239724216359) (lf 1794255) (lf 811059)) (node (node (lf 5435957257) (lf 139653010145376) (lf 5435957257) (lf 5435957257)) (lf 3288719399) (lf 794711) (lf 3162383)) (node (lf 100615985488019) (lf 531454995955236886) (lf 123709890896033) (lf 10469212167)) (node (lf 14966579355) (lf 35738289143840) (lf 16040943787) (lf 131951865233436))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 6715398561535624495238) (lf 14832738445) (lf 8523833451)) (node (lf 10403094675) (lf 1450033) (lf 14967070875) (lf 3227943)) (node (lf 720660063086346376) (lf 106115288703129) (lf 59380607778852) (lf 1105999)) (node (lf 88521357631641) (lf 1614019) (lf 62129856929895) (lf 131952670539816))) (node (node (node (lf 7379454313395251101828) (lf 123158724870216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101716168319113) (lf 62128917192721) (lf 140754603065566)) (node (lf 83418980732527781374738436) (lf 106114751766697) (lf 139103322218653) (lf 3227973)) (node (lf 51131384569883) (lf 173726931255324) (lf 7584161895) (lf 85772107743256)) (node (lf 8265006124671624773776) (lf 954875284410613892) (lf 140203773485287) (lf 2064556)))) (node (node (node (node (lf 1409359877) (lf 12214460470) (lf 1409359877) (lf 1409359877)) (lf 99517413499043) (lf 647245) (lf 9445818464107210014896)) (node (node (lf 1302673) (lf 126458065109076) (lf 1302673) (lf 1302673)) (lf 130303739125925) (lf 1761367) (lf 3195139)) (node (lf 47832447000599) (lf 32988906012708) (lf 140202833862815) (lf 3178861)) (node (lf 2080595991) (lf 12819292335) (lf 132506789159081) (lf 98966515908636))) (node (node (node (lf 73735) (lf 123158187999296) (lf 73735) (lf 73735)) (lf 88858040197222780681601030) (lf 1925339) (lf 2072757)) (node (node (lf 9731940489) (lf 16913399920) (lf 9731940489) (lf 9731940489)) (lf 7449468967) (lf 6510256201) (lf 3293455)) (node (lf 7895918115861830975622) (lf 855785096552431766) (lf 9445746397716005126304) (lf 1409031)) (node (lf 1318945) (lf 141300197744817) (lf 7584194637) (lf 98967321215016))) (node (node (node (lf 79791760533807327459983364) (lf 15435874371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1384489) (lf 663631) (lf 140754468831452)) (node (lf 29138736029715) (lf 35737416572945) (lf 51132995575837) (lf 3260715)) (node (lf 828750302635262088) (lf 833265998702641304) (lf 4353900032388126785574) (lf 14362001415)) (node (lf 123705863954585) (lf 5704851525) (lf 69826572574767) (lf 12215222326))) (node (node (node (lf 112710479126669) (lf 139651399532616) (lf 112710479126669) (lf 112710479126669)) (lf 8560081976655523119240) (lf 123709085556881) (lf 140203706269886)) (node (lf 99516339626131) (lf 132504104607917) (lf 139103053652125) (lf 3342663)) (node (lf 88521223397525) (lf 69823350956087) (lf 7584161895) (lf 100065759117336)) (node (lf 3615787041520735256611) (lf 98531217821735768159698950) (lf 9372026984762365821102) (lf 12080144436))))) (node (node (node (node (node (lf 1106053) (lf 116560312827956) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 1646665) (lf 508967238281003088)) (node (node (lf 112711552966797) (lf 15033172047) (lf 112711552966797) (lf 112711552966797)) (lf 163834346455083) (lf 132506252353681) (lf 141304358904001)) (node (lf 99516071190661) (lf 132504104607889) (lf 69825498701915) (lf 3342667)) (node (lf 121506840682645) (lf 11732417495893667069982) (lf 57731273269289) (lf 10201194520))) (node (node (node (lf 10000343173) (lf 126456051843126) (lf 10000343173) (lf 10000343173)) (lf 810742502202319010) (lf 876611) (lf 1007735)) (node (node (lf 1433759) (lf 126458199326806) (lf 1433759) (lf 1433759)) (lf 792728653582860428) (lf 122060220711062) (lf 3293443)) (node (lf 84023517546408279781031942) (lf 101167217803412) (lf 1843297) (lf 3309935)) (node (lf 3468267126628559306774) (lf 140200551833775) (lf 1925227) (lf 109961632350236))) (node (node (node (lf 1237127) (lf 13422362691) (lf 1237127) (lf 1237127)) (lf 127004935774371) (lf 14027432133) (lf 974903)) (node (lf 11879587985) (lf 11745452199) (lf 794697) (lf 3178785)) (node (lf 18143619751945) (lf 106115288719541) (lf 811043) (lf 12214919222)) (node (lf 35736342732825) (lf 1153027620231053472) (lf 139104396091597) (lf 109962437656616))) (node (node (node (lf 110511187370117) (lf 2064579) (lf 110511187370117) (lf 110511187370117)) (lf 468400752277356552) (lf 1695943) (lf 572024230804963390)) (node (lf 46731190542357) (lf 11216124826914795094032) (lf 121510733455517) (lf 3244349)) (node (lf 14698127515) (lf 1556634) (lf 130857454854342) (lf 15436144742)) (node (lf 106113677893777) (lf 117111747322053) (lf 110621361574202983892762670) (lf 1409103)))) (node (node (node (node (lf 1204359) (lf 131953475846196) (lf 1204359) (lf 1204359)) (lf 29139809902597) (lf 128107132035269) (lf 132507192107241)) (node (node (lf 385041) (lf 16107823216) (lf 385041) (lf 385041)) (lf 15772000427) (lf 5704933395) (lf 141304224555201)) (node (lf 117108525670533) (lf 3557187603) (lf 69825364451359) (lf 3260753)) (node (lf 990879889489084556) (lf 12953575583) (lf 860201) (lf 123155503644696))) (node (node (node (lf 11074117765) (lf 12885450816) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 1679555) (lf 1007699)) (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 1062944631225090188) (lf 6510272597) (lf 3211529)) (node (lf 100615985504407) (lf 279253416822489110) (lf 123710025212065) (lf 3219847)) (node (lf 14966595743) (lf 35738356260913) (lf 4501501009324950700074) (lf 117658213859356))) (node (node (node (lf 22541129293829) (lf 1695939) (lf 22541129293829) (lf 22541129293829)) (lf 100617059360931) (lf 15906480325) (lf 7986798679)) (node (lf 1204243) (lf 16040452263) (lf 4501428942933745877018) (lf 3326241)) (node (lf 101715631349911) (lf 106115288719513) (lf 59380608024644) (lf 13422362631)) (node (lf 53330676293657) (lf 581699) (lf 1135039063399416012) (lf 117659019165736))) (node (node (node (lf 110512261177481) (lf 13893173320) (lf 110512261177481) (lf 110512261177481)) (lf 97318121824393) (lf 62128917192781) (lf 141304358887615)) (node (lf 46731190509573) (lf 106114751783081) (lf 123709890928797) (lf 3277119)) (node (lf 981871590655615122) (lf 35738221977629) (lf 1071984270166769830) (lf 2064519)) (node (lf 123705863905425) (lf 954875284611965122) (lf 140203907735783) (lf 15033794656)))) (node (node (node (node (lf 1597603) (lf 12214362166) (lf 1597603) (lf 1597603)) (lf 10773132748219717271556) (lf 1044945627757707400) (lf 132507192074417)) (node (node (lf 647215) (lf 17047347326) (lf 647215) (lf 647215)) (lf 97318390292645) (lf 414377900465750036) (lf 1157564758318907584)) (node (lf 1237015) (lf 33538661834789) (lf 140202833862875) (lf 3277151)) (node (lf 2214846487) (lf 140200686117047) (lf 132506789404873) (lf 139648178307096))) (node (node (node (lf 13221798021) (lf 13893107776) (lf 13221798021) (lf 13221798021)) (lf 56628540153895) (lf 1925327) (lf 679987)) (node (node (lf 3288604689) (lf 131956831289446) (lf 3288604689) (lf 3288604689)) (lf 4228259887) (lf 6510272537) (lf 3211535)) (node (lf 118209782145171) (lf 531458844581478422) (lf 1153045214564942032) (lf 10470088732)) (node (lf 12819095703) (lf 35738289045536) (lf 130857723322538) (lf 16912711708))) (node (node (node (lf 40134926016521) (lf 14362894422) (lf 40134926016521) (lf 40134926016521)) (lf 8486285992611741450374) (lf 15906480269) (lf 8523833435)) (node (lf 10403111059) (lf 35737416622121) (lf 122060556427418) (lf 3309863)) (node (lf 828750302635278484) (lf 101716973658265) (lf 1892455) (lf 1695879)) (node (lf 106113677910173) (lf 1630403) (lf 69826572574827) (lf 16912810024))) (node (node (node (lf 86321394720901) (lf 126457259802696) (lf 86321394720901) (lf 86321394720901)) (lf 128105521160357) (lf 101553310987325458780586000) (lf 140754603065534)) (node (lf 86321931657363) (lf 97318390276241) (lf 139103053717709) (lf 3342661)) (node (lf 33537319477269) (lf 1564735) (lf 860263) (lf 92369177608216)) (node (lf 1335331) (lf 1630279) (lf 140203773485231) (lf 17047060606)))) (node (node (node (node (lf 2483101701) (lf 13893025846) (lf 2483101701) (lf 2483101701)) (lf 99517413531813) (lf 630851) (lf 8892402629997261095088)) (node (node (lf 1433745) (lf 131955623329876) (lf 1433745) (lf 1433745)) (lf 130303739125901) (lf 6376054855) (lf 3227907)) (node (lf 30238650327059) (lf 32988906012692) (lf 140202699612375) (lf 3309933)) (node (lf 6375596059) (lf 12819292319) (lf 131957033582792) (lf 100066027552796))) (node (node (node (lf 188423) (lf 126456722931776) (lf 188423) (lf 188423)) (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 1745077)) (node (node (lf 10805715085) (lf 139654083887216) (lf 10805715085) (lf 10805715085)) (lf 7449600047) (lf 794709) (lf 3326223)) (node (lf 7896026205551422750854) (lf 104465954168998) (lf 1153045214564843680) (lf 1409159)) (node (lf 35736342749213) (lf 141300197744801) (lf 1639371844329750604) (lf 100066832859176))) (node (node (node (lf 84122371432581) (lf 15436636262) (lf 84122371432581) (lf 84122371432581)) (lf 26940786663461) (lf 647239) (lf 2089087)) (node (lf 29139004465171) (lf 62126769446953) (lf 123709890978005) (lf 3178801)) (node (lf 87421711769747) (lf 864792845361676440) (lf 4353927054535982366758) (lf 14362402902)) (node (lf 123708011454623) (lf 4899512325) (lf 69826438324327) (lf 12886310976))) (node (node (node (lf 112711552868493) (lf 14227767375) (lf 112711552868493) (lf 112711552868493)) (lf 8560118005452542083208) (lf 132505178579089) (lf 141304359002353)) (node (lf 117108525670547) (lf 132503030833297) (lf 9298167940976811344076) (lf 3162443)) (node (lf 88521223397517) (lf 69823350956079) (lf 62129454243913) (lf 105563317338136)) (node (lf 11208532131) (lf 127008023060679) (lf 9372026984762097385646) (lf 13087703092))))) (node (node (node (node (node (lf 1204357) (lf 117659824472116) (lf 1204357) (lf 1204357)) (lf 29139809902627) (lf 40136939708425) (lf 508967238281003056)) (node (node (lf 918820095555379332) (lf 15034081376) (lf 918820095555379332) (lf 918820095555379332)) (lf 96218878664867) (lf 8855378520966094717072) (lf 141304358772929)) (node (lf 117108257235077) (lf 8855301943827497287824) (lf 69825498701911) (lf 3178833)) (node (lf 121506572181645) (lf 11732696719070564040734) (lf 925801) (lf 13892780056))) (node (node (node (lf 11074084997) (lf 131953610063926) (lf 11074084997) (lf 11074084997)) (lf 810740302977712260) (lf 876635) (lf 974947)) (node (node (lf 1695903) (lf 131955757547606) (lf 1695903) (lf 1695903)) (lf 1062946280693907620) (lf 14899929238) (lf 3326211)) (node (lf 87421443301523) (lf 1499191) (lf 53332689952801) (lf 3342703)) (node (lf 10805829787) (lf 140200551833759) (lf 7449976939) (lf 10469629980))) (node (node (node (lf 1368199) (lf 13423370312) (lf 1368199) (lf 1368199)) (lf 100617059377319) (lf 14832771277) (lf 8523800679)) (node (lf 14027071633) (lf 12819226795) (lf 794649) (lf 3211553)) (node (lf 144128933447761928) (lf 101717107974313) (lf 7315677253) (lf 12885426183)) (node (lf 35736342732817) (lf 9445602264933327044768) (lf 139104396091565) (lf 11274936360))) (node (node (node (lf 110512261111941) (lf 17046683715) (lf 110512261111941) (lf 110512261111941)) (lf 97318121824421) (lf 1827023) (lf 572024230268092478)) (node (lf 29138736029701) (lf 97318524526761) (lf 139103053766813) (lf 3277117)) (node (lf 10671579283) (lf 12752076954) (lf 130857454854310) (lf 16107044871)) (node (lf 123705863938193) (lf 112713432342661) (lf 132507192090855) (lf 1695916)))) (node (node (node (node (lf 1335431) (lf 16912908340) (lf 1335431) (lf 1335431)) (lf 3557105701) (lf 1044949476249747652) (lf 132507192107217)) (node (node (lf 647185) (lf 2064463) (lf 647185) (lf 647185)) (lf 11745452195) (lf 1744981) (lf 141303419248833)) (node (lf 117110136348821) (lf 3691405347) (lf 69825364418591) (lf 3342673)) (node (lf 990878240020267148) (lf 17114341567) (lf 7047028777) (lf 126454038577176))) (node (node (node (lf 13221601413) (lf 13087801408) (lf 13221601413) (lf 13221601413)) (lf 25841275035683) (lf 1794253) (lf 1007667)) (node (node (lf 2214731785) (lf 131956428636256) (lf 2214731785) (lf 2214731785)) (lf 1062946280693858444) (lf 5839167561) (lf 3227913)) (node (lf 118208171548823) (lf 531458844581576742) (lf 141302345490641) (lf 10200743943)) (node (lf 10671579287) (lf 35738221944865) (lf 16040960235) (lf 123155772080156))) (node (node (node (lf 22541666164741) (lf 14227767363) (lf 22541666164741) (lf 22541666164741)) (lf 127005875298467) (lf 13758931085) (lf 7986798647)) (node (lf 1543675923) (lf 16040583343) (lf 14967087323) (lf 3309861)) (node (lf 101715631349909) (lf 101717107875993) (lf 59380608024612) (lf 13422878792)) (node (lf 53330676293649) (lf 680003) (lf 1080994218401956012) (lf 123156577386536))) (node (node (node (lf 110512261243017) (lf 116561655005256) (lf 110512261243017) (lf 110512261243017)) (lf 97318121808009) (lf 62128917192777) (lf 141304358756543)) (node (lf 46732801187861) (lf 132503030849705) (lf 139103322218701) (lf 3350935)) (node (lf 1286173) (lf 173727132655668) (lf 130857387475110) (lf 17046683655)) (node (lf 123708011454617) (lf 918844288368394372) (lf 132507192058031) (lf 15436447846)))) (node (node (node (node (lf 873787397950718084) (lf 13087719478) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 1044949476249747592) (lf 132507191877809)) (node (node (lf 9961593105864873607174) (lf 117661971955796) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390292621) (lf 121510330671253) (lf 3162371)) (node (lf 30238247673875) (lf 33538661834773) (lf 140202833862871) (lf 3318163)) (node (lf 4228128799) (lf 140200686117039) (lf 132506789404841) (lf 92369446043676))) (node (node (node (lf 7231862348606289805445) (lf 116561118134336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540137507) (lf 1794243) (lf 549504032302579762)) (node (node (lf 5436088337) (lf 16913317990) (lf 5436088337) (lf 5436088337)) (lf 7449485359) (lf 712777) (lf 3244303)) (node (lf 118209782210711) (lf 105015777091735) (lf 1013431976714698912) (lf 11274616839)) (node (lf 14966579351) (lf 35738154827808) (lf 1941613) (lf 139648446742556))) (node (node (node (lf 40134926082057) (lf 15033172035) (lf 40134926082057) (lf 40134926082057)) (lf 8486322024707362447494) (lf 8707854109071898083468) (lf 17249050845)) (node (lf 84672462880915) (lf 62125695688745) (lf 1810525) (lf 3195179)) (node (lf 828746454143238280) (lf 106115288604825) (lf 4353927054535982596166) (lf 14227767303)) (node (lf 123705863954589) (lf 1613893) (lf 69826572574823) (lf 139649252048936))) (node (node (node (lf 95117487743109) (lf 131954818023496) (lf 95117487743109) (lf 95117487743109)) (lf 6789194545579406164104) (lf 132505178579145) (lf 140754602934462)) (node (lf 99516071190675) (lf 132503030833321) (lf 121510330736797) (lf 3227975)) (node (lf 51131384602653) (lf 35738356211759) (lf 7047274569) (lf 11543969816)) (node (lf 2617548835) (lf 56630687899719) (lf 140203773452463) (lf 100067638165556)))) (node (node (node (node (lf 2483200005) (lf 116560447045686) (lf 2483200005) (lf 2483200005)) (lf 95119098552453) (lf 745551) (lf 9445818464107209818288)) (node (node (lf 1695889) (lf 16913170516) (lf 1695889) (lf 1695889)) (lf 130304007577765) (lf 47834326425623) (lf 3252619)) (node (lf 47832446984211) (lf 29140413874196) (lf 140202699579551) (lf 3211631)) (node (lf 4228112407) (lf 17114325175) (lf 131957033582760) (lf 105563585773596))) (node (node (node (lf 319495) (lf 131954281152576) (lf 319495) (lf 319495)) (lf 88859811120685952352403462) (lf 5436448837) (lf 1040503)) (node (node (lf 10805715081) (lf 17047715966) (lf 10805715081) (lf 10805715081)) (lf 11879702695) (lf 6510256153) (lf 3178773)) (node (lf 1253401) (lf 104465954168982) (lf 1153045214430625952) (lf 12080021511)) (node (lf 35736342749209) (lf 869299194036617376) (lf 139104396091627) (lf 105564391079976))) (node (node (node (lf 92918464454789) (lf 16107044931) (lf 92918464454789) (lf 92918464454789)) (lf 468400752277372964) (lf 778319) (lf 69827243663455)) (node (lf 46731190509587) (lf 62125695639569) (lf 139103322218715) (lf 3326257)) (node (lf 10671595675) (lf 12819194011) (lf 131407277777095) (lf 15033171975)) (node (lf 88521223381137) (lf 5704884293) (lf 69826438291503) (lf 1409091))) (node (node (node (lf 95118293049477) (lf 14228774996) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034123400) (lf 132506252353737) (lf 141304359002337)) (node (lf 86321931657349) (lf 106114751733905) (lf 8265136760400524181660) (lf 3195211)) (node (lf 121506840682651) (lf 69823350956063) (lf 62129454243881) (lf 10201096216)) (node (lf 11476967587) (lf 7896134315035445444742) (lf 9372022478413690945710) (lf 109963242962996))))))
set_option maxRecDepth 524288 in
private def p2292763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0a546c00d008a0014021811302a12a2e2f8861e951304c42524a8781562a16022804706752a0e037815a950317a433a4a7f841e1dd253ec0e9063929ee0b6836494d329a41984a79871e0d8a53bc56f11111b361fa84a88d5310a435486cc8d671acc04b4a75898212f44394a73846207ea362c6630ba215ba359c6b30e561b12538c5f30ce929be23384630a7929b611a85d70ab929ae15785b1054929a608a815494cf045402581528ddb1bb404b46b98e461ae2532c4a10ab5298e2db82ae8e3718fc38d4a61897a130c3c64a5f82a6297606c89fa94b70c244774a59897a12c44514a5789a20d9252ac6430c8a208247bc48311ed294e184832e94a301e40c44a3d8b92187a517ca2f14790fce1e983f2949f0e3c1e24a4d808a010c39a89790e61292e2ca85ed0c41292607788de948f0c244744a45851a0d8a521c20f063d29061ba83628a8f151c31b44918c6212442a84a3f8256129a4aec33f067a04b44ae4a3d8c42188c22885af087928ee0188112947306d40554a37899e128a4ebc63f13ad28d61c98391015528ce02380490ad928c63228824945f0f4c1ea840e924f0bfc4934a2d874a0e9c0554a2b890214f2514c13102b1289e03480ca944b11a423186209447045428184a6944316cc1494a1f842e0a2c1524a1d8516080a50dc1630315286612485ef0acd285e19c827e942b01e450a4993931e264c50ac1df03211a5e395869700051bce39486f294270dd41974a118496283e037827e8d5f1ca43574a0d8bda159249ac34b1269282e17983c086a30d4419247058e0a10a2504c20f0b120992503c3090665281631c88a09407069c0d58364925f0d0419f82cb125d280631c88be93ff01bc20a49f7809627da4fec3fd0ac9046608c811711c127ee10788da93f30f6c4ef49f7845a098a4fac11b0ca20cc21b0c15f06c127ce1fb855a93e30be417480aa8dbb0b8c36e80968d6b1ad404b49ef87ee27b62a0855693d7036418e49e9812e1c1c39586b293cf172c4e149e584960cf24f1c1c9076d278609a83408e37191441547018e0210a237ec4290e361bf24efc5410a99277609884a893b704c419f49d986ea0cf24ebc64111712756098834f067d274e06c819093a302140c849cf81d20c7a4e6c2d3077d11560f0865b08aa06424e5c3010c4527260a58276938f190432288b9134620aa381c24306791a8e21486a30e052716116855a9387021415749c1851a0ab247ec1db11f926fe098834091df193c47749bd807a00fc1994585846a1614130422b87120d92112c225001208aa4ddc0d3137313440b643c783d60bfc1ab83c6870f025c1c386ed8d721c8c37649b7835a1afe06280aa81e7000c07986970e561afa4dac12f094d26ce2f489b18b7e18624d7c5e70ac926b628984a2935704b405549a986f60ec2177c2ef0155269e03283e90829269618282f101550b0e06282c301551a6634c86fd0851268e09889489343175c2838666933f15042a7499d8e5a1a6a4cdc4030b320ffa4ccc5af0bf60b3c16483629193192c1bd85d70afe23224cbc0b1015e0ed22d3c5a70b521532334c1b309a6148a333c6690c4a199a4cac6290c5e19924c9c079131d26460f081e3107525160f78944931f260c055898d82be0e741b249838512260a4c5c5d70c0926261fe84aa930f058c06b49858dfe10a24c1c39b06c5234e1d088d2930319fc4bfc5170ced25f610b827692f70a2c1b4497983c6054a4bbc39d067d1aa63548704926f0e2c49b49758a0e19924abc36506d206ac4ab497385ce02aa4b8c28f06c525be1cf833e92db0e841b1496b848e0e6c19d49698206054a4b3c4f303c624624b2c6390f69258e1cb83990155258613f81fd0501257e1c4833e92bb091c055495b85160a9a4acc37506c9255e16380aa92ab236c3de495386da0c824a8c2f70b8e188a4a7c21d05ee0a024a6c24b04f9252e2f6867492930ff425449478ac619ea4a2c68d0791250e12183409283090c13b493f872a19d249ec5410aea154249dc01712730f4c1ea8414926f0e340554935848e24b2499c243067524c6160892f835602aa496c391067524ae176824704fd24a62318465082d249e17680aa924b105c20a844507e5248e1fe856a924303e40ab46d78e5a1b5a48fc35506ae1fe2428c851002d247623f841692371d6443f80aa923311fc29f49178cfe20ea36dc7230db524560f7815892270c0430d49118c7618f444f490f86021882486c1b302d9242e04b84290d6a242639686fe920f08d42c1825e920b06bc06a8138920707141db4901849615aa47fc4b910e123f60f680aa91f7057c1b248f98c9e156431983328d7b025c35486bc91ef01e406548f584020962479c2fb078923c60ee81f1015523be11a832e91db193c46448eb873e19da474c20f0635239e02580ca91cb01e4157471b8d321c6c2de48e383920eca470c003012e1a6c39686b48d3f0e7c40c469d80061a7c34e48df86120c7246ec4ab022a0cc246dc309063d23661ef88d7800610a434e87290e0123561ab83c891a70e8c05548d181de0c72172c09705ca1b76359872b0db9233e1af82aa919b079c0eb80aa9197165c125827e887310e400b48c9846a1564319832e918f08e42ec8558918b231425984c510e1231645184b710e5230e44b84b3113123062c385751169) (q (ReplayFast.packedGroup 6 0x2d5e264886e96ab17543314b53937a1d0a383c70708e92cce2a28b3296a30e544bf4b4f86ea0eca2e9c5d30aad072e0e586a4809f013c1088264969b06fc1d94b4b84ca07dc1314b49847e098a591cb1716462d1e2dd86e28bcb1c7c2f249e98c0e182c15d89e908e92d162e885b49687224400a800b00261ff25a0c50308d614da423c87f108d2bce5798b3f8b8e172c44680150016004c00b4b3d8cb6171c3ec4b3b85a60f1259cc7d90b96170c5784b3785ba1f7259ac38307021ad2599c2090a9d2cc635d8372965f08b4102825e9603182c58084730d69007612f801d04c52cb6340868d1165245e48b884296572cac45e868911652cae33f867d115d2ca622d84610c111ba600186e8964f224c3408832933b1a3434588ae8e271c4c2884125933a0492592c19703321992556c46108be19821e7c3cf15592c06305860708da2c02591cb170aa60f7c3714b1d8f922c72590c22306492c7e2dd8700963b002c00a80130e512c6e369823e9633175c3238660962f16e42a1854e962b18242938666962717542dc8606908f002c4234b1187920f0c1c989f095df20d45774ae580162b9202bc05714112c3e1be837f0d492c362a085790a9d2bc64018af0961716bc2fc4b09903a005400580130fc12c1e1658254960b038407888d696070f6c2a84b018baa1b8a4bac64912e92abe3238aae95ff193c11a8afd8af215042ad4afb88d6182a57cc5c70cb52bde2db865a95eb015c2c9826495e71f9c3f885c515d3002c5744af1802a004c00587a295df0054009800b0f852bb62818aeb87ea1292574c013002a1c8a573c2dd07692b9600a80130e59211e00a884695c717cc2b24ae18b1a1f3a56fc07905492b762f985b48cdf14fc3378536950f0bd41738a8695b70a2c10b82430405049e07c8129024e05444b5806901552b661c4834d077e27c4096833e95af0bcc1ab83be956f00d455b4ad5948a004a569c887098e1e1a564cac9110d2b4643684c5110d2b3e0698364959b131c4594acb916612cc4554ac98966220a563c795099221ea47fcac711fe1e0a563c4b709921e2a562c39f06d528be03584830195289614e829b006d266e185830d0d39261631f89d7049e1caa47ac85106c921a60af839d06cd21961cf836290c3017c065436185d20be41b04127824e059c06b4361926e0d84055485d89a20da242cc20f0f2d2156184833090a305ac21b484d90fe0a2c146800b108f004c3ac482f85120a2c21e80aa8ed30aac15285c1002a002c11340178ed2005a40bc761108d1ff63b6882e8f031cc43c047e18e8a205a3e1c7490ff91e8e3a087e08eb31d64428473d8eba1f0a39ac7650f451cb639a872c8e571dc439547298e721ca2391c73d0e451c5e3a78716909711944cd46ef8ea61bba1eac04907a91c4602388f48807119420143ff88ca0ffa200c465080110f63aa871087f711741fd43f988ba0fe21fdc3cd07f50fe61e683f8802b005421e400b801610f2009c0130879005e4308016908f216400b482f90ca005a3c0c781002d205e40b80168ffb20bc00b47e18ffa005a3e1c855002d1e8e42e80168e5b1e8c00b472b90d2005a394c7c3002d1c8e3f080168e2f211c00b4711909a005a377c84b002d10de21b801687ab0f5400b442d885a005a1e9c3d3002d1a9e37786a68dd71bbc37546df8dde1b7a358c6ef0d61025e38b809680071c5c00146f98e2e1be2350c7230d411c36391870c8da71ca436946f78e521bda371c72d13091a6e396869a8d771cb437146b78e561c4204bc6bb012d1a9635b809680071a9400146a18d42000a353c6a7000525761a7895c938f28945174119807a046237fc4610dfd26662348998927318fc4e349259272249222ac4fb08a9231e32788c6957707bc55d49c18b8627024d9c67d1365267e2ba899e93370f544cd492b869624aa11fc03f047d08ee01f823a847b00fc11e45e388c2178a2f0c4610bc1179623085e48a23117c28843e387960f8a02dc03b00b5016601d805887f701041fd43f980820fe223ac45b08e9049601e8124824700f40914a198b2e286252cc39f0cf50b0e23482c2936f119c4db4073808601ca038c04300e1121e23184868913118c244413b808a04ea09ec045027904e6022813891eb0b1447a4257808e095a12ac04704a917e623485f884a7011c1294259808e0962461ca591185148e233852287db0f4c1f643ef87a60fba1f8c3d307e117ee23485fa8bfb11a42fe452188ce1482201c3d508050ffe1ea83fe8bff11a42ff440187aa1002510c2c9144126ee0c089ba8cd3119c3344905808a2412558c46708c62ac2561c5d7158315042ac4abf8d0e2af628b853893ff0ff44ff46b98d72025a4cec003133a1b0255dc68f12311bb62468636870b1bb41c24ab982360cca55bc5cd055d2426209886c885310a448487128d371a6c0014ab581721b72559c05f04ed2ac629b8886955f175c3314aad87a218da539c28514e52aae08a84a895530f6c2a949318b22153a062c0c512612a9e319854e928f251c1a14aa58c660c7a551c2f501552a860b1836485d70bf417580aa953f0a241b14a9d85160d8a47bc06b11ed2a6e24085368dff10a42f086ff0e5a1c7a54cc47f0a6d25de0968976952f12c4261878a952b0d3419f4a93899e19da548c45108a60aaa547c045008e) (ReplayFast.packedGroup 6 0x16dc15581b1058202ac064857306ea1f5440788b70a82296c2a8882907ae21942fe85b5002a13dc22b4c8b91b62092644c6391176301c45b4c8795ce22ea642c4ed0a6d320e40682dd0f752b7e145836306d206c4151800f18de0bac56f876899031f3c16e88ae98ff0ed40e6879285470a2c0078c6f010a01e400a893711a60da40d8898f07522fac16782a30b692b7e145800f042e2b7c1b48beb036202aa63ec5cb0b86005263dc2dd120d1da615585c90ed131e64068aaf101531d61608c748ae715cc63bc5790b1222d22b9c7d30ae61f4263ac361075131ce1b683b707660c8418d82db161e31c6075899a98df05944bd4c6d87160d9a630cc610fb630fc4144c6b82ca0632634c5bf0cb5319e03f82ae98cb12f440f4c6387160a441b14c61905213e440f84f3097a208a62fc4c30ef5317618083c898b71dec261881e98b30a241524c5782ca0d9262ac5b106c528e602183c907860b040608a38840f0834103869c8d671acc0e84c5389da19ba628c21b04461ff2627c99511dd313610b8a1c98970c243278235066530de1b481b9186d31262e485c11685311e0b2818e988b0a342e085e70b69310e0b284d49883161c3044c2986ae01a40a849e9807e27a2287c3cd0a1d2ade1f58ab6824f00340934bbb879a2eea47ac00d11e915a623284690ad127a659489e88a1f117c2874c1f8612273a5e9c59717a5302e1b689e2956f00bc55b4bff8796307a4c5c46113152eb601f8bac824f0d3c0934bbb88be30a2378c3cb0de12d7e3d38b5e925f305c49746498ae61922559c5c9177527e617a8ab28aef15dc4fc492997fe24a25dfc685181526164c2871a967f16545df40fb821e03ea596c5c3167d245e5968916987f1a2c57c4ae98fce2ba22b0c0470ac1212e024884a8807012420144018092100261ec191031601fc0b1872a985f22540058c2e8ba7122c24686a70ba530ee10082548ba71bec38283f90ba530e616e825e986f0b1c1d44c358a8215dc5814c33851a0da2618c01b01e52d6618e831b01d62d621eec3dd04261542617c895002a004c3954c0d8b86196a14dc077000e00d4013829505360d94065845702fe05b247ac16b0022001c21d88f5181a0da2616c38906792ace10f8ab2973316dc5cc4c2b8496248e2cc89229853141c282870087ff01241ff4c27848e0e6c19e4c2589f6196a611c2ff00be0a02610c163031d27ce2bb854113e5307e1ec83dd11ad30761a081b50679306e1cf8674983300a413b4c17808a011c1a04ac582762b1260ac2f500be304e10f82809823092c1a0413b81aa04ea607c64706fa177c3314c0d858e0a4a605c397181317c433a4c078a8215cc2a74c058c8e27ba601c46908ce19ca600c5410ae615625ffc42b08c611945fa840e97fb01bc140413b835e04ea5fdc5150ced2fe6127834080e701cc0ac4bf782aa00940ac45618ac210025fac02907e512b63e587cf095a1f325bcc58f16f1089e0038011044d2fce21d85b306d203540b64bf181de038c3c44aa385822a8a5f7c36d10812b963d48ae497db0b741d846bf834e1afa2b6c59907fa15b25f5c2c70596080a5f4c0d309a92f9e107830d01b60c7a5f2c6310a990ac62c38309148e236c1b880e101e21b94373869d0db62c5c118854503f6097c158828497c708b413b4b618a862d825f0c5d70ab12f7e0948920928b0d5c1798944954b0f5c06c8aa50aa11bc634b86f107c52f762fb83970ce925361a7894c96db0ff45b64bdb8b3608b413d4bd9869e04b40ac4bd7869e232a5eac15b0352055a5e9c34f049609fc0ad815703520bba5e8c6d30d492f3e4cd8bc8979b092c1a7833c87f7102c25b83fa929719f44a54bcb8c6623a2468c36d11a1254634489509783082c109899b17812f2606e831c978f0c6c5e2c6330aa12f0e105869c97830c7406e869a977307945dc4bbf8bce27f25dec5e70acd2eee17b89c2977307540554bb7831606242298088976b02c4059860a85870e541e183c117460b0a5d9c5170d0619ca5d8c30906352ebe18489f4975b08cc11888e0975706dc09c46cd8666156c08a86cc97530dec3258a52974f0b6c0e783b6974b2a9c18d4ba383520cfa5bcc3db16f12e860638410973f083c2a94b9d85ba2e6e2c4820f04bd262e2ed85d5121515f6237857d13152b0e2b986470bae27b24f7c5731585192632485d713dd2e661eb854c972f093c1a14b9588960fca5c9caaf0c56155a58fc5b9163d2e4659886b4971f04542524b8d8caa1982586c20f1619164e23785930c112e2e0e683b497130bfc1e44b7981d22de25c3c2dd15e92e160e083b2879f0f3c4de8333065e1a840cf86c302452e0e0ac815703be044a5bec2c516f92e06109831e96ff2a8454e87fc96f7192c5bd4b7d84020a4a177c30305dd2dee184837b06612de61078aa516f11c061fc86f70e012de6107855096ef16ec2dc88d696eb11fc20c4b738c5e198a4d5c34d146a0cf419f825113552dc61a4834096df0c3c188869a947b0bf423e8a3c96db145c2514a81873e2a025b5c2fb0791240e16e89028b5316a431b4b6985f223925b3c5eb0c3d03ee08580fb0eb10aee15d82b704bd2d962f4867296c7097c116833c96c31c042a2869c96bf1ccc3d0890a96bb0b541be83b08a1f1c0437b890b0a1e0fe25adc595049e159a5acc2070d35))) (q (ReplayFast.packedGroup 6 0x25ee232846712f527a630f89d385f61f9a4bdca89159125ce0f78a6e92ab083c130492994260d8a473c4a3110521a6067833290b70dd433d4709886610d457988908d47296440e46998622045c199466f90fe1304494886c8cdb13ec27380148bcb22242f287e68bfb0e3c34086788bcb15042bd8641106a1d4422c828b042e2a741798a7906ea0e241538895103a16dc2eb863b10060c2419888c70cce181c30281a11569169660e8c270155164e2c687d28ae706ec1da452782020c92204c20f10150cd622b88a0865b0cd4314832c855b181c34d8b1705761792151c24f172e052419e429f8b1a1f2a0fac6330c4e0cba088ca230cc9030658a83b4816731bc05980c118fa312445d40c18166003c14582a3055a0aac10d821701821f5445d82eb02be21a41b38c93018a03640c440c18516003c15182ab06c20ab410b821b040a050463781f506c62b7c1ba80c505821f4c445880d0ece217c44e83070b1a0304064811110ca22f431f8573002a16942da85d10cc618bc3158655063e153c2a880f101c2110c46b4111901a209c1ac864511b6036407484090f2102ce00780b305160d8c46980ad05460e8c4b9837506d2219453c814118de05bc0888c7d055a0aac102821b05a6031406080c906b20a7c3dd87cb0f7a255432280d901d21dd4204c151022a215214fc16f053e20dc3a3882d10260ac43fc429f8b0e0a7c3208645104a1fdc56e857300290a7e2c38b2904ca00ec12f837507620ed40b7829f06e61fdc37382330d72070440484f30cdd0a7e2c38b2906ea15cc00a8add0b6a19b432d8181053e207c0ad8c5e853f097c48388db10aa226c42d8b048223161c056828b113e223c43188410faa20a416e8645076a06ec1d88111053e0ab4102821b04be2d14407429f90c61dac14581f5053e1024107821106e61b9434e831107e20cba204c25f07e308b4101411185560a942db82050c16099423588e6816731bc14582a303ea1a8c0888a1f05560a942db8c7d040a086c3b5888f101e22fc3ea85870c7e0b74132825f1546301c5cf860b0c0e18ac20480b30bb60dec58d8b0e82231a8c4f485910282003c637828b05460b4c4bd821b053e085c10285270c0204444508805113e18fc1b18375018a0b041da8307019215cc00a85b50ba2198c58a862f11320c7c27989d2822327a40a0800f18de0a2c15182d312f6086c14f8217040a149c30081f50d3222fc408836306d2031416081b1060e31d405680c9022200542da85d107e217f222bc4bd11650fc63b788670b22180430386090b760fc427984c311661e542c9887b0962268c45543f1981a064434a80d90a4a0c7c319830d0aa20f841ed869b0e1211d2088c009002213ec0c8845702220f5c1f884b11156268c49e88b88d331a64383c37515391a664f4859105a625ec10286a30436099401d8b2904be18fc14f82170a4e18040fa83b50762265c0dd86990ba2176c2eb870710c6203c552823f168b236c42a8b0581e203840ca8bac954b1b4436a8b23012e1954592470785460a2c0078c6f03ea05bc1b18369058206c41838c7501920c9c2da823f002a1b442b98b308d332ca458b863f0c0e31043318b150b7618ac32a855107960f6c34c870693d305040078c6f05160a8c169897b04360a7c10b82050a4e18040fa87c70f821eec39b87d50f961f5c2c3863f06c60dd406282c1060e2c5c0648573002a16d42e886070cc616ec3178655160a0c7a4bdc6a318de0a2c15182ad0b6e31f445f897b0faa25cc0af836892f718fc2c38863111e1dac30586070bb6175c45b8203045a093c131801d105202cc1bd832f066a0ed45b781950d691a8e2938601001e31bc14582a31082210c1b1836906ea06c44b987bf18fa0aac16980c505820c1c06482ad0436161c31f882d106621040b787f9041e2c5c2b98015168a181c33185bb0c5e195418d86a30dce0dc22b9c4fb08ae2a940c845278282003c637828b054607d40b783ab06c2287c15582a5043631f41528205055616dc44f876b10c6203c3ea858d15462e7c3198bcb07c20c7c1b880e10dd105060078c6f05160a8c0fa816f091e18f431c85731922323c54e8375192a080c102897b05561da42db876b111e218c40788bb0b1a050445f863f15462e7c319862b17960c7c33180210bb610244208371071224dc37286e7105202b434e86b9023a2152204c66505ba0ed45cd82650c1602dc5928409087e149c4f441418b1a218c3b58a7910ca210441482dd0c8a236c1da885504ca033c0a08c3092f7003c54e82c1054603144bd81b101560324175828b0ae63254101829f06c20b4c1ba8c91191e18e463788411176163464b88650d2622fc1da8c990322040c63f853f1161326627684f7116200545a28b14992f18e4145800f153a0a8c062897b036215cc637863d101e3254101829f040a31d44148add11b6005406c84f70321325654e857319220a8c64786390c7a003c145822d03fa0a94169897b03620bac4078b9b1175324e40789fb10510a8e1518a9c992309146264c8f8c721f52646c375076115ce2b98a9c92e7003c50f82f512e52a8e15582a50b6e08142a7495592aa1eea2b9c2a3001e25ec0d885731546287a2b9c63d0c7215cc3ea820f101d32263e9820f101915ce31e863915be32240078c6f05160a8c31e897b15be) (q (ReplayFast.packedGroup 6 0x2572175c09f05d518d604f892e8c3b027c4c945fd813e26922f2c09f11f9174e04f88f08ad3027c4ab44f5813e263a271c09f126d02ae04f80aa88d3027c46644678cd2129a232c085054a2a44018819087d704341f5849888c72fbc3da4029843e09ec01480250931116606180c904fd10f63148a42886b083c31489ce886721c45bc889688570db448143cf8876138c14943178d2a196a18ac8b70fe6311445d4293913e1ed427b84e5168507e627c84e309ea2b9204fc43d013e2b4c401409f912218e404f88350f92223444181f906ea216c44a837b103a275451141f9911a220c43f8293062a20740fc80e9160907e630e858708d2119c18a881d14b2225404f883507620c740fc862f0c66198c301854c862b187404f883507620b641708bb11352237a149c09f106a0db43d4888d10fe1874424875108b2161c1498315062e18d4318848b091a0c7c5c0854d04162dda18bc495098612f426b8ab10f0e078c443431590fe2234149861d0b0e220c424845908ce11a41ed83df07c221b418b83150a92082c1e786370856222446e881d14b2225432986550e022b0a215c7c908d215b4116824b14a620721e7c86d11061f2430e88490ea2116423384690ba622242b68989045a092c08a832d10390c5e43f83db10da18743e4846708d2236c18f881d0c5e296444a8aaf1112166433742938f92119423180e901e2038418c83170f0e0a4c1eb83db10da01bc20842938c3a161c3e4846508d224f42a888890c5615142b7822d04960f3c40e41f9813e20d430e88490ea21164233846911be0c7419083b10766207431781f9061a008c17082d914b21a743528b25112902a60e780a785c20eda04fc89108ce11a404f85fd1129027e04f80a711062b4c40183750712207453c8854814f027c05383891039029e448809f014e0dd405487870236215458a40a991221a344b940a78c3a027c1ba846508d2221c4d088890712207456988030d46294a04fca770856029c1b187c9154a220c04f85690b3212dc436409f91220eac3e4809f0c3a02a421a84330bca0a4a219c8910f92251455140a78f9222441d5809f0c3a10cc05480a7086a0d9406a816d03c22b5c1b182930eaa1792215c6cf085624141b2442b88561e1a53bc6cf14ee0d8c40e8ad310060c24116846508ce0ccc08a84a511221f2421a8b7d128a2b2253bc22d103a22443c38a771106046c1998309162929de1b2846508ce241425546cf8c3a216c44a87c906961b3c44485d714ee08b46004a778f9227361a58c2c8d9f27943e4421580061b3c10a47c9813e1f224d4c01f10921d4422c83b310aa294c067819512f707dc470410b8216239e03f818e905f0f7c2a646a3845a15ba21ec46708d218fc32286a3112910ae55284b91105027e448809f16290ac611a89ee813f2244215863910fe05bc21e881d0c3a027c4248751041e0ac2215c435086610ac572843d103a224431c887f01de27ea3f3c34d03c20efa21ec09f106a224431d880307120d941078a230c3a164421980a7069a2a5419e8129045a05b412f81e11399027e448843d103a26a4473809e8eab119423482010add027e1ba897b0f0e29dc1b183650866029c21a842b0fce027c572816d06da03544018349067d027e3aa80a7013e13cc0f18aa114de20ba53bc37510b622541b2897b0a4a187416e859108ca11a41db8b59015e02dc1318609045a175c53b4b598f0e10cc1bf837d06ea21243a88459014e2c3c35c86b50d9607440b7816d019a035419f83491006081c5ac8b4598e20c824d4c891087a20744bd861d086610d42318467085626a43c38ae70376071457284f30a6d08fe5e8823e935325ec30e8ae70376118c23389a90a6e220c275888c935311942338a889213038418e485b88ce11a433d443d91222c54448885b110e10f444a867f180510f630e864506120c9c16e83ab086602a40538435085619741bd89a9075224241da836d0f0e06ec3f38ae5153a2a84279843d14df01fc07f819090b7187432282dd109211644fd8b9b1412006c5a2889510b62b9c5378854968b18744fd82dd1412006c5cd884908b20dec5bd83b514df265c06781c1175907ee2a281fa93a70804129490991ba27d4441461d8c3a2242446c4b110fd216e233846910b51c2609483408c3b274c384888d08c611a430e82d308ca1f9c17b87c90c76200c31c856510fe22242c6820f127a09941eb83db009624224e9c9d311222a8c231870908d22234344861f05a610cc21a842b16362b9431d880306da0edc0dd8a6e963713cc32d4b158c76200a551c8910c722a8a471c36d11c52a8e5518886960b2a94098878695a718ec4484ad180b61abc352497b92f62b4a55ac2d319192a8e25e887e94f708d41964a79822a2a924e9c709111a118c234883513a61f242cd83010c3e1a3c5684a13843e319a4f4c21f00560aba1a8c21d06a1274e41a8709111a118c23489d313d2221a4e9c52514f22b4c44688351426207421989d3014e12cc4418aa310060d4c552811502560cb41ba83bf03c229ea552c46508ce12aa551c64508ca119c1848b8f066529e6509881d045a08d4444846508d215ba46ec46508ce2372509c8351426288e4738786943f0acc13048e788ca119c25c88e694271c24446846308d225ec4f4c68f13d1257e1a6813112bd) (ReplayFast.packedGroup 6 0x18fc02b87950c8622ac4af871a960b18fc58288bd162b18fc02b87950c8622ac38d8131124618fc45f863f041e1dc402b87950e3618e4450843d01de1edc2c7887b0fea23dc27a4b058c7e210c02b87950c8622ac38d813112460b74582492392461f5a588c34f04960cea582c63f00ae1e5432188ab0e3604c421e80d902a6012c5044af58a3e19da576c3050c452b9e28e867a95bf07ac0ec80aa95b3004c3c04ad582aa056c097806901552b4e3a6884510d62f0c3524acd86ee0b641d84ac783be02aa558c28d15b92a9652b8c4294fb0bbc4654a31869e28c251cc1310a2e129a47bc2fd03be23da064c6190192186a354c6a903a128c660b87010cdd27363138550932701740ad497f80d625724bec06b015525760ef815a92470d3c608488380c62fdc0ab80c5006209da2c7c6270b1d174e313889f10f2083c2c7c3db0b1e154221ac7f503be13d209bc5cb09f60c5a061c51d0ced015e21a80c30c82191409b868700ae29dc5a8882480af015c0618137086a174c51c8a54826f030c02b871b139a275a061c629026e030c3208883018619044c9488394fa226a061c1370c52030c441864514fa207a466c67f0ce5220e061842b8c8a2832061c1370856030c441447b89862d5a061c137085611ec44a8057086a18a418e80e30f6a030c3f948958c8622a22afc56f1096159a23dc63f0c8622ac02b824b027e248c563442b88560e7c32184350cfe04dc314897f0c7229f444b442b8c7e04dc314863914fa228209bc13708561904518442b826e275c53b84350c82268445b4137826e10ac3228828885704dc38d843500ae04fc33f8645119a204c28b836d0ce61e743ed85f309e62c6c2e58c43161104de21a80570c7e04fc21588bf119a0e7c54784630a2e19ec2f985f708d21fcc2318b7f09ea0d9403f805f05ea0594065847b1685030e44a85170946092c2538135026e157c33d83a50e020cdc23482f513f232141ea80c312f9157e27685f70abe02ac23482f5190a00a406183d5042e09ea215c43500ae18fc09f895d0cfe10ac466495d8a4a1dc4421836d0f6e22343fa8c9109ea079c17a8079031a05940b1872b043e21844e0847b185d10d602b84350c821914552895d104a0e541a58703156222dc564c68105852ac600680050e6925765528645086a015c4ae8a39104525764ae864500ae2a944e684bf103d2a96322864112ba10d402b8629098e22b444c80e9063a208c41d836d0f5e22c43f6839f154232441b28a45151e205c551c4f502ca087c17a89e700152a1e27384fb161129e608a8aec94ef190432188a49473092c1ca834b0679273612589cc946b18e442048cd8c8619044664a338b0e162c43b4a2d8c7222c2511c6391175283631c8828934b0e7c1a141f9891e07e414949938c7222da466ca55114a092c1cf88cd06c9237612380aa919b04ec1a144358c7e237426188a080af18fc02b84350fae190c32287cd0f7a0e544c9868712fd174e3438a0c80f701ec0c84435886a015c46686870c8619144d286450d0e288c28b863912fe0e541cc8397103e1d145bc85d3015628ac40c4a238c8618a41078639139e225a506c38f12fd26964148b51115124fe0058013002a1cf2469c0130016005440b4435886a234c4ae893f0f56038c21e493f80ae190444d8645103e269444e85910c4e083c2a7889f0b6e1a0432d8c25127e139c2f9884693e3318441349ab8be615ba4d4c013002a0f4a4d2c6850bda24fa478c5f3127d0fae27b83ea80af015c4c988f10c861f3432287bd0faa268633f842a80af190c320899311e2132402b883d10722db4418498f8c7221e2219c639113510ae1cf897e80af10d402b86430c82264c478842b131e10cc45b88a9117624be2f68bb28867190449786430c7210ca4c7c42b0c8619044c788b716da22a24c7c641131e24be28b86730c7224ba4c7c6430c82225c52a88a5114e13ac2ca894b08fe17b448c83a5149614d451989b6925f226c2f6889c885719fc34188ba847f098c01f82b9047d015e16e86450c8619044c988f1027e0c4c1ae842b00ae19fc4d0897f0d3e2bd42048639131d015e02b88788857164421582dd0c8619044c988f1125e19fc4d0851712fe19cc1ba85d115ce2db430481bb11361ec42358c52934318e444b492f8c52227c49788e893272574263889901d210f43e7498f903e0e7c4a5833d113a25ce1168b9c92c7207c3d587e909f6139c426886492bb18e426388b092af18a447449378b2a2832497c645091e2fbc23187f3105210f40a0839f1542291406c87fd0526249e1f48498920b005438b4903873e252a47ec5c508ee1862478c63f0fae233631f88cd11bb18fc50048d38c7e2b32466c4351141225602280490951220e314888285870b0c49f4891913213cc3d5488d916613cc3db4889841e1ee2443cbab0945220e53e889e8cdb0b741db409f813e19b22d2c09f0b4921fe04f8a3890db027c4934769813e1da242dc09f15bd02ce04f80b28283027c0a046bf813e1afa424c09f17a520d604f8bb8903b027c4d542ef813e0bba401c09f1621002e04f800a8027027c00947c9813e2b52093c09f024d1ea604f89f08f0f027c5434361813e0d8200ac09f00291d5604f8ad88ea3027c51a40c5813e0312380c09f14591b3e04f88d28d47027c4b1466f813e)))) (q (q (ReplayFast.packedGroup 6 0xb6c3594a9583a606224b9c4e712e523c61b6885b112a2d7447840af815e1aca505c4fb185d273650589cc951f1ec41fb87a48d2f1d6c44088530d2e1eb253bc4bd112d295600680050e5129461cd833b058a0d8a4bec04312f928e6006816314a202aa505c34304020d8a4ecc7d906da1e624ebc4e7031527361a18363058a09524d5c0f7020a1f0a4d0c63b117d26161a7824b0fb231341a08c1712c7169409489f90f45252e0e4893993b20eca49bc34f04960db43cc8341189a305c2d2812913f21cb2497c0ff0f4524b61a7824b00de166413f82d313b20ec247bc639106d23c646683b707660b6c58748cd837a071c3524895840e1aaa42dc30d17911be637c86d4904b0dfc5c2413786ca05945228825127e180409b48258166229c47b84f5001a001439e46298392218c3b5888f0c511aae5a2831a8d3f18e44024697839218a61078c728c4f0db42e9c6390f55163e03f87588a5b040c0a7446f965e0d0a21ec4fb010302040c8442b982e13d2128c0f501fe1ff211fc0f501fe1cf20a7c0f501fe1d6209ac129130d01d60ef8074815301ec4c680aa80eb017403a8191006e13ec1f6407b84a20e6c1a14059826a119c06b405780b2190403d88ad13ae015c3c78a770c8a28e4412407b80b229dc3208645104a015c3c7895f00b229dc3208645104a015c3c7813113ae01ec1a7896e80f7190402c883d14ee191441280570f1e04c44eb83130fa201ec45a80a9113610f407787b110ca1fbc42d89a505120952054c0590c821f4418984090c8a015c3c789d714ee18a431c85d3063501ee02c86410fa20b7453b8645104a015c3c7813113ae302c3d8839f134a2a3c3f780b309ea027412a40598c8a015c0a7807b00b202a452a877b0f7a145c2c7892f047e0d5c34381ef157e14f42238b89090d08fe32280a91026053c52a80570ef6016428b87450c5208fc40f88290cfe2334296831d0bee03bc2f2879d09e62af211fc42b015308fc12580a908de04c41a7834088df015c3c98059015226840a7423f80b201ec0a7864300ae1dd451c87cc80b31914313846f01520164098823f1621016602c80570f2511be054807b0f9e01ec02b846f0ee902a60a7839f00ae190c054878a80b301643228627829e295403d87bd00ae1dec2c78819098a208a2c7c3fd00de16644ff8ae3082e1114584851d094508fe1cf814e80b3053c1cf8059047e04c403d8b110f9e11be4d184c50f890b0e31c87ca847f01640a7839f0153190c03d87cd04960d3c0a78b110e0604a439e8a3113f21faa02cc14f00f6015c3ba80590efa1a041ca834b14161dda02cc14f073e015c03d87750f1a190c3c5872f0efe053c320862912961e4411f86390f12161c18e80f101c202a418d820b0d4e1a5c37d86ab00b230ac3c183db08de0fea11fc36d0ee61ddc6488a4515422a3c1b28aa30f0101ee03d864510520b0c11f814f072a163c0988a948b1f190c03d88a88587015c3c9807b8586053c11f868117ba096c322862700f6030c2c6820f0c72207c21e80ef0f3a163c2a788190b6e0ff432d8a8715ba274c4d540c3872a0d345428ac880f70b0c0a7823f0d022f7432280570ef60e5447886770186147c3368639151e02ac21e80d917e21dcc41a84fb00f519b6005801515b10b0e0a7823f0d02190c02b8a550f160e541a68a85058510d627d8a14847f053c3228643086a08fc33688391472204a336c435029e1914314869f112a23a42e9c829026224e2296c14f0cfe19141b6852d0a2e19cc2f985f713421d143ce8a870bca14e2296c67f0c8629543d687eb09e630341cf8b1b17f6172c49f423f886a053c32286430c5208fc41c88130262083c296831b1026118c3f9839f01662a3c550892d0f8514b611f8639106e08fc25e883a847f191434f88290d3e14b43368435029e04c449c88b10262123c32286410c5208fc49b85d28d3f14b4336843504b6053c32283130d3e1d141ac820f087a0364077879d0b1e20643ed897f0d9e0d8c1b2828902be02aa49bc25b029e0c4c31483fd063624dc644469f8262053c32289a30b1a083c2c7869f134a252c1168c3910ed255e07f871a8a5b10d40a786450c5214b4474836d113e20a423187f30eda040c1cf8a4505261872296c9570cda19142968903941a207a296c43506da053c296896312061eca4b1c13112c6011c4d2452d829e10d409882dd0a5a2e6a4b1c6450c72258c3f4843d01b21872336c435029e190c52a866d112e10f406c80ef0f5a22a43f5839f01662914547836515421cf430e816512e713ec005466d8c8622a41078a55029e190c314831b06da1eb43f5810309f20e7c547861c847f0b742c8866d063a06ec0e081cf01b2054c0258bed16522d2c11f493988c61fcc3b6839f16fe24b627a892381fe017438dc1df02a514b611689a4886b015c322877b04b60c4c1ae877d029e1e4c1cf894b067a25cc3c8414f8c8618fc02b871b0f2a22ac09889230c7e1c6c02b87950ee2190c4558131160a053c1a68adf04a224b20a7cb050c7e015c3ca8643115610d42c6820f139a0f5c0a788a107b624e443d414f8c7e190c455871b0262129c296814f093110d631f8843160a1dc402b87950e3622cc58a88bd05ba302c21a87b6829f053c0838984960b2d4458249858c7e190c455871b026203e44c2834096a3) (q (ReplayFast.packedGroup 6 0xd3c313806f0886100c1db82d308ce036407c810706421cac102894088cf01bc1a7877102ae056c5ea812903e6031c20883e90fea119c395444380de0d3c09889dd0ba6250c2214627917218f4408836d03920d3c43d840113ba22ac1d9837516ee0cf219bc02d044a0cdc56544ad803e07dc0794225826e18f40168811005a08944598acb1346131443d445797960c6c19083dd06d70c2c18680f2844b00b44218137159622cc3fa8131094e19a411287b703920db41d9837506d60d0c1448c3a844b04c40818224826f00b409b88a0840f1ab402d413788ae00b609b802d069e081c02180690c7a12b412585a4895b00b4103806f0c4d081e09b863d005a0d3c09b84ad040e230a314c5590c562c62103c34f0262174c4ee8943040d189e20089dd118512b607b812902ad119e1218bb8826f04dc4588137101220ec01684670f5e18e41b6834f1132230c53a813100de05640dd8b50826f04dc420802d069e18a460b84ad0c4e230c1a781030d2e04b4462897f162918a609b862917b91a5e081834f02aa2d1431a4629805a0d3c09885d313ba250c200806f0302110e490810707a9060625e889e826f110c0c08137005a0d3c60b84ad0c4f12cc125834f1756252c3d64181805a04dc1a78c17095a092c2af8c1d067a0b3c055806903be29f40ad89990bf60c5c2d9818106d112b6125834f026227744f08b111286220c1ea41378c7200b41a788c3026e15d42a0813113ba0d041fa89c488cf18e401688c3066f0d3c2e980f5066d0b0e2cd82c2866f0d3c09885d313ba250c07f83d48587120c20b402d805a294401688b1005a202441d87cf0ec21d7c42b888511e21ebc4c687ed130602cc27a8b8510b62252151c0f7040f04141ea402d805a081c41e869f1346131441840a9897a20da016c207005a02a43e882a3069203dc0828109058612b2151c0a90f76081c3e8802d097a1f2c081810701f21e5c39481c906da2d3c15140a9805a081c054834901ee0414084863b116e230c161c13109522fe41ea40a9805a02a410687b504a202cc3f94137897a226a054c639005a12f440280a90d2e1eaa016c02d0faa12f4161402d805a0d242e9863d118500b60168137041b18a44074137841a02a625e863900f721f43ab884f11e100b62598207005a1ec43d6813109520ff426287a480b312f43d5402d840e0164016898d0ba6305c38d81290fd6174c27a870712b90166454813100b2189c03d87f301661db43fe807f124602ac03ac15f152900b623388a50c721fac05980a9008a04a40a6833709ea1cf409b802d00e902a64c180b3131a23dc39e800d1472077c05448f7800e0014054870712ad119e4c68131044a12a403d80490156077c0a980bb08ce0622103c207107625d43e78ac910120d2408488990962155445188f711612b263af8857110a23c43d78b8501661fb24bac7cf12ea2024528c63b116125d63b0875f10ae221447887af0fda02cc458885b09ea260c4c6889583be28e40ad805d102d216e3b084f5130626340ef8a151472139c27d881711a601744ab83371489093642d8894840f081c2aa897517ba04c41a08ac9094e093461d8ae292eb18e44ba8207118604c4254834107ea08b457e87d493c718ec40249758aaa081c46188f7826212a460b8ac906820cfc2008011001209341ce80ab12fa18ec5c1471b82ae055452880bf01551c1e27a80b300ba1cf22e9c13102ae055405f8634840f081c2e988408d3f12cc41c4627826208922e9c207088712f447b443588861bc2103c349040e203c1a48207041b12f434f4207897a081c64787ca840f12f421a80d902921c6c103846316ba20945e7831d06421e8439987a706160c34106869b174e1ad2103c5550e3603642e98627063a18bc5f782070f561eb408380f912ea1c1c39646278e36189a2e9cbfb0ba607245e883b2840f07241d983210b060c743178633061a2ab44f182db04ba156c02083cd040e2c3a5fdc36d0f321eac08380f90e5a129c1458ae28e37040c34bc14f01661fa221ac4bd0d2e01140988337086a1c6c2318bcf17f510d621a8bdd896622a221ac36506c6059421a471b8c72230a2d8c5b1127d10d631c87e9109a10d427a46978e361a5c2318bdc97f712cc3d64bdd8f6a2f3e0e483b3076e0b6c44788630ed631cc587820d179e225234bc71b097a2f74259869697df12cc3f54bdd8aaa2f244c189cd06ea0e74254840112fa054c0dd862707652f2631c87e88e3712f438d84b311521554112cbc90952273402482248e37263431c87e90166260c48d81df02a628e402e8758844b0e741cd80ab12fa1c6a016c36502ca0d8c0ff873d005a064427d800b148a08925e9c5410aea156a5e8c37513992f2620089dc9773085c13b82e705ea02aa5d9c0ff01ea1cd25d5c80706da1eb25cec24704ed2e1607f8b84972f0e744994b898d361b4411d4b8581ea205a5bbc22d13e52db631d889e96b318ec45b4b5780c603fc5a2815103a602aa337c0ad0cdd2d461d9837513a92d1603481df02a12b1e0e98ac6965f0d941b18165051e0a4449f843d0e792c5661380aa960f2b6c3f548dd950a237419d465f8c56197c2ac4b038a822c0a582c63d0f952b8e334836895bb13ec4694ad989ce234a564c341160e0cfa55fc363067a0b1461d4abd942a02aa551c3b10766) (ReplayFast.packedGroup 6 0x223c4bd85250cc6199459285db0a0614043da80af020209941028325069220a461d8c4d898221e261dc6c517f1140628181bb111e1dac292848f02de231425886bd0e32144429c853d0996111c2804c3986ea0dec4148349067e04c45fcc4b1115127be0598bf8815f00ec05748c9898627bc3ea88c9117527be45d8793101e0d244f7822d096226fc4544c318962229a054c05901520cc2368c6e30da208f2615c0b304a2078c0ad806318432f443fe431787620ecc17082d9062d3046369823a9817137c58e46b180b61ac423a49058026002c4824c0789de172c32d4c038b962c22600c4df15c92fee26f8af09697308404289868397066435941bf837e072a5a4cb4b169115262a4849497f3062c0c8816300fe005a5f7c3cb07a215325f6c0b30322062c03f81630f452f460b18bd103152fae62b8b4297cb01e42b44bd189c213c44c348c9919220a25e7c195019d057616e8b5d17da0edc1bf86b2826704cc0ae80d69783078c080815a974f2f9424a4b938806247215fc59b00de09f414082bf05de17940978158971f01a40ad4b838bca0562215ca15085524be07a892e96ef17940aa815b025a25f2151c1310ba627744a182a296e7100c453891d8b3624725b1c401151221c25a9c3cd07a2155a5a8c06f0b362dd2110cb51043a0864110872296a31ee4111821b0e512c8658a8a85064a0404082833f067a0d941b1812d040210dc0b64b1582520cfa4bdc65d075625ea382cc2b0f051bae329865506e61bac3824b118b8a196a57ec63b0ef12b8e2e58aee8d631ac43874acb81661d8446989871592087c21c4ac981661d844698987138201fc21c4ab38b860a341534a6189ce31aa4bdc02d14c12426186890891c300b4470893994c22262470c02d079d234651c819100fe1e02360c6550a0a19921e7c4c714c21e2219ac375075a2d8a016c02d066a22fa067c01f10aa033c1e746698c76204202ac055175912b603783e7006d0f3e1d883b314a602d4159897a866b18e40168334829f12f4450402d829e00b44584317837a1aaa02cc5d7172500b631c814f03ea053c18b802d10460c2444c883b00b223443d74059829e00b402c87ed00de268c0598b85102e087c03f89c1006e0f9c469816509ce063a18bc02d029e208c184889910760dec3af888500b204fc42a8ba9079e0db43d787ed134602cc5c2881700c6087c03f803707da113427d8ab3062d0f3e1d883b3063a0acc05a8195039f03bc359414f829e24e4420414f829e18f449c8bdd1272203c0a7802d1272016441483cf095a05bc0e744ad891e04fc184831d10c61dac5d484ad16f50f3e247836d08c61fcc08180b30d821ff4031807f16f604540a984a70cd223841e7818e91c306b429148258c761e6a0e7c30906f60c745d48b7b16a6117c41288e307660ec45d880cf0f42073c15981f7003e2382256cbb1019e12b249cc639029d248e14682aa8d571ad43528bc10d550ea61458a9d06d22fac0d883a891cf0874192452786aa087429345dd80c6055a0e9c16509ce239a0a7c059127212f441b84b31222225c1bd880516f6238c08a87ab12421fa40598759029e0014031821f00fe248c0a981bb03a60ed405582d318b116b62ee85ac93db15d44f64ac1907a25244184abd81e22e0254ac63b100d2a1e05989a30f4529f631d87d888bf118422f86669013018c10f827a8b070f2c1e8855085b718ec3fb414185ce316202cc059116218e402c88b100b205040fac63b1011050602c813f110a215c3af802d10461f3c41d8899026e22b41898359041e236c06c80f116f60b6c08a88a3129229d209bc37b0b0607d409b41118222215202cc141146a0162528c36314a20da20a0ca7d00b20504106c63d101d05060a08a7d17b90506016805914fa1f541898829041a1ed4247813f10c61dac3f9820f11b624840a08b7b17521ff40678231003203ca53ec63900b118a62eb862894cb199c3328655131529460d8816c93af041459049c5825e12924d1c0f502c62a841b4828d05121a7c0c4818b010a139c00949998b7e2bca4c3c1631866004a4bfc74506c60d94146828902be2a1c55e455d846a160c2ae88f901530fd45c7405980b202a24bac2351581016602c895692bb0acc15b895b96e60cba4a0c21b12b501660c0863b00b212f403d880480b3250402c492587ea156a233c925006a1052108c21108cd25064a084bd16d91b161fe8989022a1b1216dc30906f62dec08a812102aa189c0dd82db07692506461894112af12f43e54941927212f44a0494b87fa1b1408a89488d8b0cb4198822d0c5e1b12473c0ff11cd25061bd8895027e213c4028b7b14a624844fd82310fd2033c07980b300321d6249cc02d18c91bf64cf893d07be1bf2490c0f50d8123de102890691db08d44f948c585b6071c1da4895807a00fc196485b82be062a1f7c02f07dd1c6e11187588e0f03fc07a87288d8304ac4c3469f83560ea234bc16513ad177e05b86b283eb08d42c18c4f14f607d4532413786f608d44778c4f14f623b418783110342177c09186c10d8604dc34d4627865e0cc408f8bac88cf0f842a8433787b61f8a112c63b108104de35c82db003900b60168137044a18f4408834f108622cc19b87b703920db4233824b1271119e0168843026e089431e8811066e1edc1b688b30392))) (q (q (ReplayFast.packedGroup 6 0x3f409a42c380da0b0a326c64d13e51cde0f58c288e0f015c42a470580ae294a359c101125d0f3e29283ce889f171c62443ef889e0fba162c2c513a51abe3b9897b09e60ed40dd86af0f1e13043828a968d5f175c3048b410ccd160e3bb87730f0a1cbc1d883b305c20b640dd86b310b62c9406c862f063908be0418463010225ec1d6803b0d5e08bc103879709e602cc52a84f50e0e2852103c20f0b06081a117c97b08c6020404183ad00761abc3dc87df040f0b741da845f12f614941078b9b1412265c39b831f157a03841178b250c5619542a88b2307b6081a39bc62f0c660c345928211045d1abe53e863b0f3613cc0f180b3125e2fb21d6c97b0a4a1cbc3c287730eea13cc16e83b503762bf43bb89830166216c53f80d914120c7c4cb862f0cc62c942ed86b2852318ec3dd40838b0e020a0a6c2d3069e15c44608a111465020e231808101060534148836d0c76261440585d700b2199c1fa8503151205a2148c4630102020c0a6834f02de25ec247845f07620ecc16982e105b206ec0de83ad062603bc5468321063a08143178aaf0cc6180c35789830e6e0a443b1839d049602ac39fc06904ed1cde5f783168d5f1cec3ef86aa875b18ec1d687d88c9313043ff43ad8a4a2b6c3a0834f075a092c4b18340875b117c39f86b90e2a202c63c85d715861954333849d0a2108863188494829b118c0a6836d007618ec64187bb076a23140de84b1100e04c411040bb81760aaa110c7fb094e140c3328a650c5616ec417414d88c6117c1d8803b05ba1f0431d83171905020e041836d15f9020e1d883b305c20b640de822115f90206231837506f6020c040814c84c729bc3f0414d8f3a2a843bd87db153a25fc07f87e081030204041846306ea25ec54d814d069e275454289e5066a2a844c683ad0f0e098a1d6c3750962234219ac34f13ca2a144ea87990f621eb456184a1151d0a4639789d50d5d098e0f18adb09ea01a450a8079019603fc11f84810e6a192438b415d89621eb20a6c7731542315c4c6877713062a7452287810cda001410f85cb01560bd44e1408181060dd4231897b02ba2a6c04087750e6e1e5a040c97b06ea161c01d8081075a0eac1318291015a0c4c1d68375041e2e6c116833506860114098812d025205340a484b101562cbc5d5429192f60dd454d83ad16520dfc1be82910d692a6e27984ef09be1e645228ae485230eb45948375041e2e6c116829115360cd41a180450292187254dc22d068626e6098846f89621faa148c3650f422c8c2658343025a04a40b6426386260d7419e822d173502061d68b2906ea0d8c57e863b0e821e6c27981e318ae2a844c68263015a02ac1478291125e1e8c040800a84c70dfc1be8b9082bb25ec23183750106161c01d837f06fa1494131815d0a4a11bc3cb84f30e6f0d940b187b9153a1ca400280ff0c3911be16e8b29076e02bc5044307861a0c720aec31307561e143b9877506ba0d94542833d02be0d8c16280ab015a0572131c08306fe0df4231897b0a4a18ec64183b710021e6c3a086b3015a13d43ec408386f6118c041863b0fee0db4280836d06f61d0c40a881b06fe0df4355408381060c1c1b6837504c62754357850108dd1abe258875a88df0dd4183834f13ca0db4077831d0c5e2ab4185825b06fa0dec58786d3047611bc2bd84b1114911be077831d0c6612c45f088a484c703bc1b6831d0c5e2ab401d850108dd00ee01d803f0e6e0b742c8826288df0db4077832106fe0df410787c10d550c1e1b6850106da0dfc1be82218e5e1e143bf86aa8107118c041837515fa275411081698962201a041c37508c60eac57e863b0f761d0464185910d5e02b43ec8a4513062a741b28307015604b40b381690f46002c2e5808308de0aba357c37515fa18ec400873f06fa0dec58786d30d5e18ec25887bb0b22201c09889cd068615541168b49003a130402d450185c2071c1db44a180de0d3c4c183650bca2ddc5ec80d302da02ac4dc84d31535118e26180a9917614044bd83ab0f2602a440784a10fe6118c0598bc110522fe412881e312421ff40318b7b022a054a5e0c34f185512865e0888f10c61dac2508829179f2dec1d988df179e2ec2250c76b111e2f040e788b70f2624b462641cf92f614942eb86630cce0ec41d9862f03320b8416c81cf063902a628088bb17821e4c62988291876175c2bd80590cc6199c31785030662128405488a898a714043c9835505462fe2627caaf0cce01643178655066212842884c3b916e1fcc10e835519220c9461cc10501ee1ff25e0c79306ea0dec41489d193aa2fe2110c34f04b60882468c77713aa1faa42dc85b11a11b260378bc084432c8458a82208a03140445d84c30ed6223c3ea886311e21ed44bd86930fe602cc16e83b503760c4c1d5879304a212c426088a910f224843fe806502b6054c0988358845f02bc0e8822f0d3a1b22349c76b111e218c47884c306ea1ed43c981e30fe602cc52282510d25232605989ef0dd703fc07a80168a03130c280469397d613c44e845018faa22ec40788c9116e19741d586930f2630e42c882dd0762203c44788630ed6140431686551876313c2dd86ea989f18ac305854d087e1baa61dc59105ba2c4c1da83b112f614940ba8177118a06f424a84b107be1b8c3898a648a03164416e83b50f26) (ReplayFast.packedGroup 6 0x6664b1885518a102461258342811b057c0c6408387960f442c385508003130c00040818c7e118a000c63f000101064be84108003161c3008463042a25ec279808303c6069432e8081008202440cd85250756225422f808d05c20b640cc87071752045411681cb03a2268c05982630002068409086650cce1cf431585d10bae180c2a6873507b615b438b41d1845a1c1c0e881a10242199433387eb0c5617442eb86030fde15b419b854c83a31c1c22f88950001072e3dc89a3016629bc394419983c618ec0e5408d8c0202044bd85250122069410a83b5033a066404685db03a2181c30486cb08821c34260847483331804040897b0a4a024432e84630082066c0cc81a5033a117c44a808303c60eac2ef80af0c12174431d81cb0e0e2ea408a822d045e08ec4d180b304c60f542b7873484c7018c07f897884771fbc2af856f0ada0fd43f18337081508be3dc8359134602cc5fb8728842b161c0d2897b0c02118c0408091033618ec3cd8ba90e0e149410a82e105b208b43cb87330f4e00040d081210cca199c3d6862b0ba2175c30187b10a9a15b41ed87a4842b06944bd860108c60204048819b0f2e18ec3cd8ba9045a1e843d38525076a067458982150a4a06643d8819d0e66177c30485d10ade157c1fe820789821e92041c19b0eea06944bd860108c6020429285870c761de43838ba9045a081c17082d90106068409086650cce1e2c31585d10bae180c3c7854d0ada0f6c3c140838b0e1e143978001812e1af435c86d50e321b0c041823d000212c40914207834a25ec3008463010202440cd87750c761de45d4822d0b0e1dfc3c28525076a2c4c0ce81990f1e081c10ac08d0bb6074433186070d8e19545a342078e5e177c11d860883ef13043c141a58cba25ec3008463008202441d5879d0ef6078c27987db134602cc131419b85ba096c048804112f61494300808108c619741d5819b0b22053444a845f076a06ec0ce80af04ca18ec0d2820703971e6c3ec84f3150e03fc5f641a594fe1de20cec195164a18bc198419b8c02118c048804101021d0c2c8863b040e1fda0bbc0ef06da237a0a6c5db0466256a06fc19d03362654198409181221804040845f06da03bc02086010102237c40a8743062d02460e580410c02020404883b5038e05da048c60108c60b6416e814d0b0e02440d280df01da18ec3fb87fb045e26543328667065e18ac301854f03ee0852117c1a1045e0cc42dd83df0c6615320d2c60108c60b740a683af05b205bc18c84db02e618ec3fb87bb0ff608bc4ca8667034a0cbc2e885d7024208b440584c1061e2eaa18cc60108c60b742c384b105b2073c31d87f70f761fec5d5822f132a199c19785d10bae08b4260880b061f15b43ff422f88be14340d08331065a18bc1878663155e17543684177839601044bd85250c02020423183b502ea05dc0de8587096208bc2ed8318845f12c422f81cf05b618ec44a87fb0d6a1af453287190e1e08ba18cc45f0cce198c30386090c5a194c32a8441092a14441e58428845f073c288842309161954260849508ea0f843058b6f0a8d073e1ef85bb174d072e020860101020ec41d981bd029b180423182d905c225ec16d863b0b0e1fec44a814d0cca199c532862b0c0620ba0a6c5030a4a117c44a86bd0e32020c405814d0a16201c2878648829b117c35e871909621442041c5d7189d01064bd860108c6020418c8083045e0d3c12d865d075a05342c381cf05c20b64020846915b6260c19a84f3131a072a19ac9370f6101061938040839f25ec30084630632020c1178081075a161c1da81bb06260d3c29286010cba123c0cc833509e6263423480b31306072e0e5824b0856305c1a085a513f203d409884390bf6157a0e5c76501562ecc50a419988be175c55786090c0e2d4c33386530caa110405b81990d5105363008463010602041d6831312f60c64117834f0a4a123c1d883b305b205340dd81cf066a13cc4c684690166260c0e5824b125a10ac60b83410b4a27e407a81310e2e10dc2168439093b12bc49f41cb88be1d8c3b281cb015626544f58a1488d30d3c3f7824b13720d0219ac34f0f320cd454687b11922260c1ce80ab049627e41a081290e59073e300808108be175c55781cf0cce00fc31243ad92f618042318319010618ec3ec879b0e8202cc27a84f30d662852117c6010b0e08ba041c6010105072e1d983b1016a072a18cc5870c02118c041877312f613cc1938525010219741d6825b0c761abc3bc82d305c20b643bb89830166160c020878f049611a418c862f063e2a5c26082050f062acc2fd856c88d3198c11dc5d104750c6606c885b149a11a211dc4c10f0615b454b40418bae15045578059180a199c329865504760c642a78c350b76010211dc62f063e082c24e84c104761be41fc40cf8632033a18bc36d062d0a6e217829a8abb193c2ae485b8166216a4cbc58b155115e63278578930b16644ff46c5888e112432d411180ae0442313c6510c4d0a6e04d829a8a1f192c36240418082143a2efc45b0bbd0a8e1a482a28c53191c31440598c8e01624bfc3d116c1220e00288828b4b305c2d24975816630f24b1c3491641197e0028b568c4b189432f45798af225d2476c65111d924be0078bb88563191c15848d180ae281a460c1ed145521561a48b148f0f)) (q (ReplayFast.packedGroup 6 0xc241078ba913f62af415d823101c2124400186370e4a150c2f0401d8c7e199428185d108c6149404b822f0452000400e8319041318ec406401d8c7e16340ce801d08be225409b800107b6169c12e401d912a08cc16a82bb065e00741b9820906221ba212ec5e116621c7a114c001104e1e7434484f315f21f6a04bc463045e18fc2c6845f0002149446282bf112a04dc11486630cce18bc31586530caa0cc41978211034208cc35c80970e2a1c742888627083a16f45f742298c7e149412e866505b60db4114425d8c7e163444a88c508be0004317862b0ca60cc41978211046608c42f087270e4a1af40de811d076a000c12e83cb0aa10b6e2e8863f098200043328503063212c416d43198d120c6423f853d0a6a06ec26f83b505a60f4218cc63b0ffd0b6e45a840b0a1e229a114c58d112a231422f800116ba0ecc0de86b9012e1ad438a87250bc2109421385430a22084411442bf89420b6a151c315168504de31f8137079a2bfa0cec89508be18fc5ae83b3033a2a8a117c63f08be218c3b58829026e22dc26088790962252c454422996de189a10dc00108c61e4410d8792817708bc05d807b08c60a8c11482bf06321304177847f0bca1e5c19187988847301c559865b1636300218cc0010c7e03bc1b6823b063a0ec41d989090982084c31781c7037a108c33182b715a50afe344820f0476130417785e50f32260c2e38c070cb6137c54d8ae5073a0a344be8a5106d2003409489bb057d0bbe34487a500aa1f8a11dc0ef12a508a622b863b0f761d041a784c10ffe11fc2cd806f0476254418c8b7505de00d411444578d12115c31d879b09e62cf222bc25b0d1205bc31d87410fb2171c603865b0abe0e7426f82eb15e20a34559822714a1108e23f868907620ecc16981bb123214f426f85030cce17441e8c9990c3d0a8e03d8463000202ec117845f0c76203415187d307a21ecc0f184f30fe227bc56d86ea87a300043e9880d0ece117c077836d07620ecc2a3831d038e06f4496862f07a222d2151c76710be23c43d987f103c613cc464422f81760004231879104371a2431d8779043611a4231421b8ee601543bb40bb81761e4c31f80a908c61db43da87f303c602cc1288bd10ffa01fc0c4819102ca057c278844f05d6248c5a140bb8f26118c31f80a90176130443c876d111e218c3b588f10faa08bc2cd82a2817702ec407419b801a00143c0407b88c614941ba837b0336115c3c4881f00f622443d587e9131a260c54e891b0a5a285203dc45706ea066c1bd881f0f1218ec402884f0eae21f41be837f08c615b444e821b045e01ec3e5421b86da213c3ab887d0f12086c211886e8adb0db428086aa88af066c1bd837508c6000422b88270d1218ec3fb84a10f3a13cc58d8c690b8a315c58444a18002209c260881908fe20543a1881b11e21ef42cd89510fb5115e23183750336115c31d80010ada12842fd85828bcb1a244b3458380020dd43d984f30c91128600083750b0603bc1b684a1045e0c84344820f1112171c5228c071816196a250c16f10be1d9c44588f10fa60d3c3f88a850941160e1ba863b0002160a2afc6890abd15b6000837508c615b454d86490d121792324c7b30fe2078c5508a9d0c5b27bc07f80168bf71a2454d85e598d2196c2e38af318ae1e622b6c00106ea118c2b6836d0b070d8c40687d9051a1a246038bfb167915b61ba837d06fe118c2a3856d01de1304190886b108a1d343a7820f0d5619bc3e2456d8d120dd42afc7d9167a301c5228bfa8a8f130420544578002066c1ba84630f2218ec3bc84570ee611a6000879109821e0c23f87850efe1cbc47887750b3625443bb44578d122c6c62b85c50cda13cc634419b913e0dec414863f01521e4c2318375033608bc2348457101d11a605d879283371e4c23183750336203c34989d10fa9118e31f865d075600b44bd878888af1a4c3ea442b80de253a211c4230f962754214c4b7112d108e10788f108ad086e2ba858d0b1621d45e687c483370dd40cd87890fd221544b1821b0e35066e258842281770d240cd80ba88470dd40fb88a90692276a11cc32f066208e411b8118881721bc000887687a32abc60782e4875f015c47043ad821a064219bcc510fe50cd61f78498865b0b640df43238b362542177c59b05de258218cc1db17b10c3e0838926857f17940a942a3869e0e741cd82ef0bca02ac0348a1702b1098e01a83d2847701bc48e834f129a0afc201422f869e01bc4ea89e5172501562e38b1a80a3014402a4215820e264a0e8c31b07ae2f120e5c0fd021a1e020d2c4f709ca261a0ccc24b109201a42d240bb8f2618fc05488b70c7e25ec3b687f303320e741cd82eb0bca02ac0d282050646086c1118b770ffa21e409480d7132e05441af85b7017506963f9832501ee04143fe824f1439066e3c9819b0c7e00044bd8555096213040d281310546276c60b87c507360e744be8b82834b1f34438806f16e5066e31f80a90336096c2aa863f039625ea0cdc63f12f600040b788630eda223c3f98199073606942f286530caa1bf4102832501ee04140cd87fd05162944269836883971db43da8101064a2afc102839b186a2ddc43c41a58fe61db431f819906ea0e6c33285e50a06066c1928b77040a30d443c419b81ee04143fe828b14a221742608a9910f1) (ReplayFast.packedGroup 6 0xff420445cf8bde10222d0c5f70811167e2f984088b3b179c204424b849610222cbc597081116662cc84088b2b15542d0456f8b2a10222b5c5550e21095e2aa825684ab155412a45678aaa17e212cc55504b115962b784088807159c20444018ad610221a1c5650811066e2f68408832b155420140e78aaa17fa051c5550b3d02862aa859c81331554200404991961022023c375078101161e283c305e60d6a021c195076500e6261848f00a9003e12f80b104c100360738b80800b1db401c80490086003c0028045001a18e43ac84b1097a130c3ae87610e62129428b87710b9e1d2448a81ef06a60d5c0a9874114ba1ce201cc745001e028c05080990eda00e40cd84c30c72246a01cc045008e26943b8800f001a00141a183890f8618fc1a080430e961d4c01c802d16e20d3c2e787410e7223c439681e312d1173e0078005001a10ce0018758881322dc21988ad0bc21b4441e81ef16b2202c02b87650d1a173c3e884090a7e14e432d846b0a0618e42db86cb1136163437088751576120445a854f0c1618ac16983c506ea1a8c33288b8881310cc45686d1107a1a342e787d10bc22d64405876509d613cc44d87b1081203bc3f786bd19151b8645b865b0b6e1b2c4cb45cf8bc21b4441e8357086622b40f785cf07911b561ab855f07860bfc27140af815e0eda368c8b70c72226c2f0813f00aa22e421988ad0cfe17843b284c1096221d445289810a2e230436746cb96b21022364c06f026228a449a8ade8d8f0d341df82d30f5204b40a889f706751af63aa898315bd1ae61ae835b07120d8a35bc47305be182a357c06914611aa60f083571505144634085108d2701bc1ab82808cdf0dc41e886e48c930dd456b417b82f6124217cc3c907860be427145e5878617941e4462d87120d6a2f0c78f116e18e42f0462786ae157a312c3890fcd05f641a8491051205f41554433916e12f4219414d870205322fdc027019514461c785108bcb0e342fe45e18986226a2e7c2f30fdd16f61e483c3072621b22d3c63d00a9000e261800281ef03dc1924583869e090c39f8a30875b01fc1d6419789220632057c3b104be09940cb82b9015d0cb658783b3065a0ec22c0c5950bce186a183c0db060d10760b1841c8aef01bc2cc827c8adb015c25189ad0a3a00b2095c12b0951157e1e483c103d6138a039cbf700e5048e199832f033e048a2a3c3e907ca26a2293c5270fb9150e33a82c70b69149e2e18ae287531b3c1d4867703660d92290c6f30e1514461b182bb0ce9143e24186208397072c059877689e30e2c54f44a1851a0d841554491906a0a24636447d8c06241a234c42f0876173a22bc5d70afe08d447c442b848624ba0d0c1a10e0d109e0f68adf0059109632183f70b02156a211c3791699050e1d981430e0d10761e685688817139462343f380fe00dc5358ab687a3084c5e14347868e239a1e6c18f017a062a1e5cb2d15e616fc3f8405f80be087c01b43a981561b3c60443738b8e1fb2191c8df10450c66036841285df0e7c19e42db8cfa2be216ac6750cfe148212ec36502be0d8c14480ab18ae113c175847d04b90afe1ae833e857716cc16485f885671ed427888b085230cdc19242858366134c290425d85362392120cc57001508be440822e8467134c486422f90a61d6c48542298b662df20fdc28503f5086e3cd8bed0fb106661208202826f059405dc18f17ca062a054c37518ad01ee05987da80ab118c001878900aa1eac0f1807b09e61fa4059852d03222f442c7407b8006227a02ac0030f1201ec2318055113e02a41b689e28153227c3e5884f0eae21f431f87e90c76201418b889d017602a45e7881e817715c42c5895108fe21ba054c7cb069e21f43ab884f100a0c5c44e816f0c7e0ec41d981bb038e06f454682e505660adc33186670c5e189418e889b01b2066204bc3550b3610aa02ac003109e1d5c43e88f1003b2444402400381760004231865d0756086c054801d012e1a2400184f318d2196c5798165188630dc62b400388c602a400e865d000202ec03d821b0006025c02a86890f32171c17b8c070846130410f82ef07e62d4204bc3ab0f661fc40f184f3134602cc31640558fa61a243dc80550f2d0076054807b0176000c0008463003a0db410482910c761f6426087ff08fe0c8a00ec01d00f602ec0018001012d02a600e807b0176000c10d863f08c602a409b87d50f6a078c3f982f7045221e411788b70b2e149c4078ba9016608b41288bd110121ff2114c7f30f6a08a4037880f0e0e02cc08a825112f108be0f18577186a16dc10282af00fe02cc1288c20845301bc2cd83550d92253c3cc4137800219741d587d50fe6025c09b819d86da203a09bc355043a0c9408280f707521ff204bc45f112a18fc1d883b3038e06f44ae82e4803b02ec10d800108c6209c00e879d105217942608818803b0afc41440038c7e000423185250b1a117c1178097045222540ce801d0006198c333862f0c56194c32a8331065e0844118813706e6083c4fd855101c2236209bc1a10dca1b8434e86b7023e1442001c63f08c600042c6822f012e1494114801d08be225409b819d000618bc31586530caa0cbc11986ff0bc20f7c38f85510d76083c1b9401d90be1e843ef868900a9000e31f858d08be118c11780970452225409b8001003a))))) (q (q (q (ReplayFast.packedGroup 6 0x145c4c088c10d9d1d964a287e48dff18e443e4463898221f431c888e88bb150402b857508ba11842ab43af8b861bfa016c02d108218e41d7402d801e131c02b802d0f261e5431c84628ec7131c00745858d9e19ea203c93d0b0a101c57f47618ba215e23afc3ad09e21cfa1b0c35313ad0a5614a83608ea70bd417380aa8ea31d2412389c912690f361e6856903151cde1a7871a80870c2402b8bb1063a010c198471b825225ba290c59b17f911d621f83e30a4211d235dc1eb171d17de0f585f68d2f2efc055465986ae283a2bbc3610e660a5c0af819680e704b403940c3818607642fe444387fa04aa0fac19b0ce5003e458800f03e90dce2ce85b48647098c60c42ad80d20562142c74902b106a6221813781322772007ca2d00ae22c444c8285001e20ec261897b0f1a22cc0d487cf055a15dc09b837306460d3c1778c2718361c6c125413791620a1400781a90f9e0ab42bb88991076130c3c6836d0f5e1fb40598b85026d15de44c883b09861e3432d84b1114619641b687af0aee1fb232cc89900ae20ec4bd88b309861e3418e830910460e7c4ea45778166139c27d89210aee2b22156c1a90f9e2264458828501de1ebc15687ed0cb6139c27d8aca8aef087c40b40c98336165c06442ad913203bc3d780d90fda04de45885c30b96234c32c8136835322c4142800f113206a407880ef01c21ebc12d889900ae20ec4bd8ae1041e15dc2db837304b61d7c42b88af1902267c59982ac8aef083c12d8ae100ae20ec4bd88b309861d7c442865b09ce13ec46987ed0dfe291461a855f073e208a0dac56f033603220d4c20f1132015c007883b12f622cc261878d11620a1446d823b10461ebc1cf886518361fb462b85b315ba1d42064c67501921b3a09cc139036a06a41e2451189c60d92007c753050a1e3400787cf0ec6189a061c49307820e443a4400f850a22c400780c3115d124e1a683c307920c1439440c38f1a083c44c88c3092603bc06187ae8927236c4af88228187083c12d8ae114ea03642498455173e24f42db85ff15b2196a007c20f0c021e3414288991162003c06188b2865f0f1437c82d3120d030e1d5838f0186208c46d80d901de1ebc4c884550d2e234c28886f8801f1e341d5800f11310a164588285122e15dc41d899d11321d4c3c6820f001f1d843c680ef01c203c42c8883b00ae1d7c42b88850e6e208c1848bb106e21b9435d869d04620cbc0078b348ec3236c39b88228ea7130c44c45778f9e24e4142883b113215dc3a988230eca1d8c41d83570ec201a427183bf06c61d2414487ec8ecb015c4118309045a15ac494476385e61fb23b0c83b06ae09dc10288db01b203bc3d78991077e05443aec3750eab04543834753850a20ec39bc6bd0fd90eee1ab83bb0e82195e096833a8aef20ec2bb822d0496092441187490e0a0dd456b87ec8aef20ec1ab88990cae208c39b857714e91cde41d8357040a236c06c80ef0f5e26443a9811502a21cdc13784e3077d1d4e3838375077e0d940af87408caf0d5c616428591320a1432b4711869e1c4232bc8b100ae25ec45984c30f1a195c3a987af0ea21fb23a9c4c30f1a0db411d8a4909820814107882310e61f3c1a7824b0aed0a16458889900ae25ec459867d1656130c3c6875f10ae221432b87ed0ea21ebc1b6823b14920c5c107882306ea1f3c4c1834f148a0d944ed8567050a19ea3a8c0b3170a285405d86cf02be0d8c14480aa8e9f197c067c12d0155010e02180ce8dd30c4c6448c1f0626322446d87d30dd20c4c6448b0301e21f4c37483131912222c3b3855f846a0c2402b833314b6067c4838955056a02c456842f985f2157c0ec873283330a3c0cc474d85fe289a2dec011051602cc5284005800a16f236ac0050da91b2600286c88d8f001436346bd800a1af20bdc00502f50be600282f88bcb00142f24627800a189a0bec00502f9065e0028196884f001421344a1800a128220ec00508390ea600283a8826f001409b4491800a12422a3c0050a8d1d2e0028ac684c70014131455f800a157a12ec00504b902ee00280ba8c3b001430e4749800a2b7a3a2c00515a91d06002886c8d7f001435f473f800a20d22fbc0050bed1ce600288028e6b00144284733800a1ea21e9c00507a510de00284368e63001449d4439800a10e21b0c00506c110b6002842c8e5b00143aa4729800a1d42062c00501891c0600287008d9f001436746a3800a1a8a175c00505d517f600285fc8e4f00144db4569800a15a227ac00509e9138e00284e2815700140554725800a111c228807f02be05fc3d48465055e233c144829b015501ee03d879c824b00f4092471f902627c43ce44338c7210ca2c0c5810ff90c662cd84830631179e2cb85e68e3b221c25446798f02160626186390eb115562f883970cf114462aa85108577155415d44098b0210222bbc57708111c6e2aa8b0a8e332f5c2044715935e1022048c09108111c464f284088e1f15545b1470d8aaa2afa385c55513991bfe55884088dfb251c20446f994e21022379c98508111bae4c484088dd3155463b46e1988a1022368cc9108111b2e4fe84088bff2cfc20445f9977a10222fbc81d081117ce5ad84088bdf286420445ed949610222f3c901081117864a484088493092420445638ac61022122c2450811093e127840887fb) (q (ReplayFast.packedGroup 6 0x138c1e2402581660094218843b130e1cac03f84a10b8622fa012c17d0aee061c0bd8025185e05940cb80790a2100960598085031a058c0af872b0062119401282af0512112406580aa830f05f4059897503c212440f4879502c61cac3af84bf114105f614a849102fa114461784cf030e2a942308188830f0a5424883ab030e20ca0bec29509220eac0be8b6909c61d841b38297106505f61d5835f052a0d9c14c817c852b05943928c2e82fb0a540be882e8e4b02cc0b187250e551d8605982af00fe2a8439543338612255453383328cd31d8401686688ec31d8427cc4f9029e13ca41ac47f0e7f078c29f453d89ce282a1c5c02d0a790d7e059884309c601e41c5873f071a1ccc419835f02c605943958465185d20ce421882f832e20bc61784fb117d20be53088be90471a3c5b544198b3611fc20c413389822282011c12901ea2d1409980aa8043008c0108320903b25d43fa481b81fe03d4395476195f21fd2222c417088a10521d4c5b7113a244440288a1103e227c523881f0cb6244440283a9103620dc1c787610ce9206e1b687e90f560bf427d84e700f2213415544758aa611d430547a78b761e9a026c2df009a0992405c3d1037e029c352469f83ce02aa2e6c4e306c507d628a81f48ad3137c277884688bb077428c800e88b711fc28b845b0aaa11740074239815a08e2217c3c10786280c3a0439b8e5207c400242d9885e10ec2e6418585d6187a0a1c1dd03e202aa08cc37b0285042e0b280bb18ad03ee08587e881771fa405980fb1222201444f880b18660da405d828902320e6c03f818700f202143ac80ab109a06e45f4411981b2207c3c4836905120c241ba83ab109e06ec2b481850d3e02b416d8707113a0ed446d82d91702082c08c439b94c20e6c0c6480b816614b405dcc330176139c1cdc4fb108d03ee059839d073e0e6c61988a1015601e440d880501f601540c4813f1015206e03c88a10756227c02a881b108e172c27d865b031a00b429e81e6903704fc530880b879e079a2c7c5c90b82211a049c59b0125088e28b8676821702cc07d88030b1e2d2c3ac8223021601fc0af880b0d7e0abc152844d0512289440bc0bf01551afe0628a9f0d7d202e423884d148a0314152458f8166062c0c881630b1d202625c8896900705941e6480189be13bc2314073813601ca3fdc1ed0c691fbe098834d03de0564035872913b51fb626985228f1f1a3c0f881dd0f1d0c160f883050789023e2e18c028087023c021455f811e157a196c08f065902be04780ae8fcf023c58f47e5811e235a11cc08f04710c5e047831680a3023c02841bf811e06fa355c08f0d550b9604782e48fa3023c47847cf811e25fa1c2c08f07091f1e04788cc8dbb023c36e47b1811e2ffa3d7c08f17591e9e0478b008f0b023c58746ff811e2cd2371c08f0dc51ad604786b48d4b023c3524119811e04621c3c08f070d151e23c853e812b1a3404a44938d1a196a231caef0026005400584328187030c24943298c660ca42ad446180f2138a22fc4c30eed11760ee80aa88b712040f8800e8843145c251441f88f213a429a408f811e223a20dc3fd094508be29c80c70a6906d628b8b64812b13bc32d408f811e11743d3409388fe188a047c08f08c621aa047c54710661bfc24784c300aa151c419863b1002117c3e386ff09861e14210808f012a024c20d841f096208bc44983fd0ada118422d87e50c922cb4445802d03691ea620b8415088a002a2a3c5470f4f18ec40045478dfe151c3b1c4bd0d19151e3b1888b0a8e30fc3f247a18a6a14fc0d681f10f1f02ac2fe85cf0c411d960f7853e8a8f15bc37f84bd09de11fc26f86590a8d1d8e22f87c70dfe108420f841b012a024c047846108b6164430286090b6e0b4c32d820f097a130c279878516be07bc07783c911b60d3440d42398c9e08e20a6c64b02991d4601f8b8881bf192c06f474d86ae1d42061c34d01851bbe0d58ba28d770d5c35d46c983d61d3234ac34d0d9100161a580048aab1a142aa4427813a109a348c4eb112100b6345802c8a4b149434841f38a4a07ca27fc52509fd13f629284fc8a7b149434a44898a4a1222291c5250a45003e29e800e8a6f14dc007453b8a76003a29cc539001d14d629a800e8a7f14fc00741ed83da003a0f8c1f1001d075e0eb800e83b7076c00741dd83ba003a289c513001d1386270800e89bf137c00744dd89ba003a0f7c1ef001d14c6298800e8a6714cc0074485890a003a240c481001d11fe23f800e8a5714ac00745198a32003a297c52f001d146e28d800e8a2b145400745178a2e003a23cc479001d13a6274800e89df13bc00746838d06003a276c4ed001d078e0f1800e83cf079c00744f389e6003a347c68f001d13ae275800e8d131a24007467f8cfe003a343c687001d07a60f4800e8d1b1a3400746598b3a26c2016c67d0d1200b2324c2dd1881151e00a801300161bba22fc46310d61d94007845f098e1e1422e802d0fca0ebc25984bd110221f41fe86f30ada151a22fc46310d6117422f87850eca1d8a22fc3ab0b321db4445858716520b4c31386590fca2c9c124845f0e9219223b6c68b0602189a3b2c78f0eca1db23c7c78509861bfa3b6c8330eda04fc3c6c63900a91dc61fe84008edb18e443e84b11102118c435863910fa130c3c288930cfe) (ReplayFast.packedGroup 6 0x28c404d806901ae1fac2158c1502661cf206bc0bf146201a41a780d684d302fc518806f069e09a406bc24b01ae09fa134c06f032a10520e4c34f0e9d035e17a87ea817f02fc3d68005107222ac09f80550fd6040c06b8787016604b439e875300fe0fac10f8a13054a102c2d840bf800a20e4455813f017e169c40340bf800a02fc41c40d7869e25bc4b588ab0c7e035c3a68933030f0e740558069084e056206bc34f12d6035c0ab815500d21ba206bc0051072061c3d680d70c7a201a0c3c34f12d61e1c0818b450cbe02ac5cb873c81af0d3c4b788ab11c622a41ba89330e9a035c093815100c610ca06bc34f12de22ac31f84270dde237205fc8ab030e0d3c0e4812901f2049c0ab80bf01ad0726455805706da061c1a781c9025a2c1c39e874d00c6056c2138c27015507261a781c912660dd41d981bb02b201a413441c98e7a1d342ee41878006225a045c34f030e1974099808b0aea0a1413781c8850b0db4045831d01b20c6c10284c50d5e0d3c5ea828483931abc429875b0c820d3c319899b14620e7c1778703045a1cf42ac839f0eb60d3c2e8867b18360c0c0e487c70d06176400b430386da0edc16984c503da14bc0ad802b10c10a16357834f02b607b405582190fd509be25b826f069e006439e824305dd09be13784b7115509be1a781a9026222844a184bd0e561fec5fb426992d60e74055413381160d3c0948269146204cc06b4023869e26fc123802281af09bc06b4269811619040348129069e1cdc2138151026703e4099408b8c82022c1a78269050a1c6c43d428581f204a406b834f0cba049c213826f82ce25ac0554269800a20c409f873700aa21ea10cc2e71739052e15d8a588117052c43d808b069e086412187171462028460a87e28433052c43d834f05dd052e0028831011621dc2ba8641069e1974000886f035221c40a5871700c6041c0ad84270b4a08b412385070dd1022e045814b0e2d07fe2c183031461052e56d87e28117022c0028831027e052c43d878d10f1052e1a780630fc60bdc13b82470295061e098896e8297018c1a7814b10e21c3c0d48517097a21ba0a5c4b1096621bc0838bd50ebe056a045c851108a1c5a01ac06318250016002803504de0d3c134814b077500d61a7808b137e00d425e8187006a022c1a7830f0e8200140f7815b03fe04a424782190c4a28ea0c3c005069e07bc0ad803103fe04a40c3819501160c3c3a08035040a098c61a87170822120441e4267890a02820fec21f0fb1022e1c48005048e1d241334035869e00d4495874903fa022c142875902520e2419d800504cf099c2504285806a24ac00280310ecd022e00281870352022c142821f0fd612dc3f141fd800a0d3c0fe89610e820c3e1c98656850b022c42a8187035224ac3a4834f17b21d044b0871704e312dc39e408b830e06a40ca885512561d241a789a717b21cc43a08960806b061c002834f04e209ac21486950b36065401a830f17be022c208828507ca0e240f584a087cb1ca4244870308590a160c38695032a10441a784810e520cf20ffc34f0509022e1a78bdf000a09c4131840d07ca07fc10b808b03d61ca41b1408b869e2a0c081808b0d9220f2187c6bd0fd100d60ca80350062087c3f4830f10ae1aec2088447091110a6002826b1092216c42f886b006220ec098842890d700143ac82170fd1217e1a7812907120cea42dc85b10aa061c04c89dd1092001425b873d042e1faa42dc849030e001410f809913ba12dc3f5485783de056a42ac12901f220ea424c00504d60d3c38488490e2e214610b87e290930014422c21f0fc50a1649a828490770d3c49a874902a109a6002834f04d201a4394833a8e9b03e4083873c84db01bc0ac400584da1d3400245078a0e18a23a6c2ed0e990eee034883c84db0eec1238749069e20ec0ac806904da20f639483be90770eec1238749069e04b419c8741077d1d9e3a4834f0d76033c0aa43bb869e0eec13b80690e521d9a419c06917c520be44f81070ff91d9e3a683be89430d3c1df4017802e128237ec1ed0dd3076c0554017802e1ba404088bd096212f428b88a6802f1bf400b882709861e440988c308dfb005c41386e9010222f42618791186225bc1a7839f15121c2c37e46e98dd200e425e8b2a8dd300e425e86e88ec30e7c62b46e9917a130c3c8885f0ece1d8427987b306da12c426088a710ee088c37483750086209a3b0c8bd0cb6005c1e588270a2a23aa3afc1ed01551cd624080aa8e4b1b3c33b46e98a2e0cfc3808222867f07b4240800e83a7120429f401791761fc419f87b3016618e444e84c30f22015445e8577002e03fc0e9807f0dd2002c21e81df0e961b3c54f433f82ee0cfa374c3af1382087c374457781ea2a8436783a10746077c51c44bf89861286511889c892309143b84465822a2342230c48509c5112623f853e873707bc1ab8c5c86bf07bc1a2c68d0da9072e0e5877285db0bb43a4433f8c72227214ac37b008508ae1a5868d000a0e6c0ee8741078108861a5830104421a3c1e042218d1e0e6a0cbc68f1225061e1a5824b185900963fa80250f6d03b607683e1044208420bec3df0fc900461c4801110220d140be833e80230e245228011000e0c4c45f822b13061cd40b380d5015630bc399833f00fa172c1a58227055d05f606a836482f7))) (q (q (ReplayFast.packedGroup 6 0x29f45558706826f296c1b786e50dee0fe409b41b38f72197416880390fb60dd416a836503660c0c25283f5026d0c0e01c87db022a115a16ac2d107fa0d940d984a285a300043ee868d0fe5099e11a8266826f191409b42bd80721f6c15e87d9061205643f484c10fc6237c18d8889057a1f640ac87e900021f7406c80ef01d21e643548776857b18ec3f942b7828614e429f851b0e690a1604c84a28503145c140400180021fca0dac68303690a06111833f0d9d09f628a8c4284d716ac2d44001979212f45e4827d04d600043fa86010cfe11a41408ae90b5e19cc28b846e850300e43ed8bc904d600043fa867f08be13bc362863b0fb205dc39f879884fb2f2413580010fea09f433f8a7d00721f6c0bb865b09e61e620fdc3790661067e18488d10e0a067c35a86a50dae1a6c1e881fa84d729f418987f11792123c26180550fea19f422f80390fb609f4135879913b2292213ec4bd179109be1b683170a022b341bc86aa821304241aa8a8284db23bc3dc426b89e6078c32d83cb0a2a02fc307867284d3148c25141518eaa05420c3c1870fc507fe08081ff0fb1098631d87d903c200e43ed826114bd099e31485030ab909863f1806500d6078412d8261176e07fe06c81fe84c300e43ed84b30fd619741308a5b0dd606ce0d987ec84c301941ba892102be1c8c4b8897c847f0784114c35704d9061e2608186803f173c168401b8036007c1304215862221a205bc607016e18120ffc0390fb627ec3dc41fd88fe003a0f6c3110dd9077634781ef0791052e34783c303ba0f0201cc1870072130c25e814a83bb07742fe41db8d1e024a05bc0b90db9027e3428555028614ea01cc0b700721f7404f8b37173608b43f981db0eee18e43f480550fea26e44d2409f830e076c01c80b70fba083c247823b00aa1e643fa87f100721fcc4328761005a0f2c60d865b0bd2027c51041db8986061a0e8c6830bd906ae15e82b7076102de05b81a988be061e3f481598c721fca05bc7b9069e1f740ac87e300de061c05b824b0b321c4455a827e816f061c3dc81590fc601bc011849b069e04fc3ee8039064e1cec2ba819503521fd402a848f035607442cd87f1180a175c0108205041609dc16983b70762310405b837d18221e12010c31b178e2e94185830d004210d20e8c27d082a08140e841ab80de0d3c5ef8023093606541168243180a1c8c3f8859b134d06a63dc8023093606540ac87e300de0d3c38d839f14621c0c391810709621fa20c3c7b90046126c1a7803906261f743f989d9131a061c432839f05de1d8411482d514b1061e3ee87f3027e1e343fa41598f7212dc01140398fb200e431e87e882af166424840398fb212f422f8349096213043f587e30063276c4df80310071052e25884c10eee1fac3f787e28267178409984a2826f15fc5364133836e148a095cac512dd041e1f48ba10429041617b8520817f145426f853a80bf0ffc2b2403986720b2c055897d00bd00c61a48976805f0d3c06b802f0fb2022c034834f013610ac3a981ed025200e43d1824b182a01dc09980ca805f04fc0178055020900be1a7802f020e03e43d180bf025604b401841338902099a095c0bf005e041c07c87a301ae0d3c0ac81db006102fe011806f096e1ffa017c0d7069e02fc034802f015604b40ed8154805f02fc031834f048e1f640178247042e0a1c10140bf869e055c5ea8129017e07f41a780d717aa056c0f680ab04321f62082ca311021035e2598022817f00c43d14039825a04a41a7806913f210ac3d1403188561f62017c7090f45008e01c80bf005e06ec0188023169d02fe01c802f02620d3c0ac806f00d226fc123824b017e02aa063c039005e04c41a789bf048e092c0458635015609b405fc1b901322a22045c06900bf07b40ac403993aa00ba018c005005e0d3c0988943017e1f0c01889d50116220a018c34f00c628a402f80330de6001401c87f90062015c098854113b6018c1a78883018a06ac1168247050202ac2b880c7124a104205fc02f000a00e43fc8057069e2784116824b02560fd45e9408b826e092a02fc34f0ba500e61a78131128600144d585d280470d3c0988943000a008c01c89ab068e1f7201cc023026200141a787f900ae27544b78c27030d008e098834f027e008c31e805512de2682011c34f026204fc4b78341049606a4011836d00aa2042011c34f02620d0412581a913aa0e7461380ab00d225bc4a1805f00ae109c0a880230f5600e43db4023869e04c44a1802301fe0944219881a80bf1e6c3598b44805f2c1c05f834f0e361fac02f80bf069e1abc13183d3005e09dc4fc87530e02195a017c7eb017e1abc02f8033069e086401787ad0e96056a017c7eb017e1abc017824b02de01261cf836306ca08cc0a5402f80be00bc1eb834f05ee01242ba854114c6153202fc0bf069e035c13488a70b2e166c3f581ff00be09ac10f87090e79017e05f81ff069e017c4038a3101161c6c39e408b820a0a1202fc0bf0cba001441c834f0266022c357873d0f5a086411f807f00be07220ffc21703fd09a63f58269049602fc1a787090d5e28c460e89f908561cf2134c60101ae028403780bf069e09a4518809b085609bc39b873d050b01dc02f426f8e9a29da134c60101ae0284037884b017e10442408a3081af02fc32e834f04d2) (ReplayFast.packedGroup 6 0x163e2c780008aef15dc0004011802200021d7c3af00010be617c80008c13275c000436186c200022dec5bd0001181e3a980008be71b4400045ed8d7a00022f5c6e1000101160228000875b0eb400045dd8d8e00022ecc9e7000113c62788000885710ac000425d84ba00021f9c3f3000105060a08000834b069400045d3986600022e5ca130001025e04b80008b932acc00045c7930e00022e1c61d000102ce05980008b8327a4000402980520002227c44f000116c660680008b5f2a74000429b853600022d5c9f9000116a660a80008b4f2dfc00045a5909a00022c9c7c9000115fe56b80008af71ccc000457195b600022afca910001157650a80008aab2704000454d9306000227ac4f5000114be4a7800080ef01dc000429d853a000214cc29900010a1e143800085430a840004297852e000217ec2fd00010ba6174800085cf0b9c000407f80fe0002145c28b00010aa6154800085570aac0004085810a000203ec07d00010a9e1538000855f0abc0004521919e0002283c5c10001085e10b800085eb0bd400042f785ee0002280c63b11750ca64778a7b022a2bac1944031869200c2270c1ef097f1cb400044a188de164a248c4e7100512261c4870c88df22ec10488bb0c72227400b88bb097e1e4441f84698ec6022222fc941000108e61ba823909c5087610e800080f301e4000441d883a286a22ec80d002e20fa0ecc357014a07643a242898512000222bc27704f201bc05041a18346068200dc30900ae26f411a801b13f5115625e8902854b0a94000443788860ff4037859902ae269c3984435925e000210fc21f000110a640980230f7d0fae2398609016a14a21c9c65316a9093e127877886a323cc00042eb85d60002177c1ef06a6208c000401b841e006c2af42e389d22d0a146c28d000109562a085d70c962b0c463811707f21bec37b86df0fce1814303847305c504ae1778c1b02560b34100825480b71ab402d86b5143e28221a3c729078107de1a3863b03ed0d1e33f868d0f2a0bce1a3877c83ef1de431c878906a21dec0fb877d05e60fac54b42f3861213cc1c9877317e20c7c000820514fe0bcc55943eb83ee1df4000865b0b96170c278866d028609f6289853883ef07dc3c8872f0efe0d1c3ca826f0ee600042798c0d0cb6172c13e866c86a31de431c878908521df41a3879507d60d1c1a843eb84460faa214c1f70f22161c31c822b14fe10a43b98bf1063e00043198389148a153c1c98af6885307a4279865b07122cec2db860b08d614fa213c5c3000107de19c8795068e1df40fb83ba87ef11fc2b7878e83ef2bf4275878903ee12c43c5831307ee0e4c2df83390f2a0d1c3be868908ba17f430f85b30bd6050c35c83c883ef13ac1c985bf0f120ce43ca83470efa1a24180809303ed0fde23f878309d613043c443398d120fdc19c8393136614ac5b244158d12196a1fbc68907ee31a434483f7082a19cc306865a882b1a241fb8515162219b21fbc4eb0f120e4c0da83eb89621e2a1c9c4df07250f961fb832e877730fc000439d8b9200021c9c4ef0cd90df651e800086df15bc3654351873e1e521a3c78d0f250d062e5800086731a2419142db85b60002197c64113d9098623f826086472be400043118b8e00020c2c185000100be01787f6861f16cc1b143038366188a17dc4e104d90bb623f876485ab0054005801307a90b4632786cc857b10b421b84fc84db09b4159c4ef056509b65a184f315c909a628d800e84cf11fc341853484c31bf4007424f8986201411fc639101d08a6522800083ff1ce400041b385f600020d4c2eb0ed1061e160867482b30d4400041498d1a04de1e4813385e6000208bc505171902a60eb869e80bf093c2f9805e80cb0024191403988e2182a000c1870fe618e43f4846f0fe606a4032879902b21fa409980010fba00e43ed863b0fb203bc46d88890113189c17686d480cb0194054863b0fb2022408a81b2811300043ee81590c761f64044877700721f6c184823f04da1782044c16f0fd20af4000803901121f6a032c065035102263ef873b01d20c243228331063e045c3374065826618ec3ec80010fba078409b822900021f740f080390fb610143dc888903fe11540a98ae900d60194044819109e609843fa86a3065d04de00087dd00721f6c099863b0fb20454097813706ae05243dc845515d206cc1ba82670cb613cc62583fd0df209a2133c37518a906ce01c87070fb504de00087dd03c20f2443f874103fe056a099c0010fba04cc3fa86810fe504ce00087dd02661fc434587f28267197416886010a4a29f409987b90b2200e43ed81370366222458b80390fb627ec0a685910c8a1f7c39d8267045a1dc2133cb9b042a006c16f819e836716442eb8266826704dc32e82d10c0206cc16a83fd11ea04ca16ac2d105aa0ff401c871c85ab12441fe80010fba1bcc221806f06ae1c8c1318445082e308c24441b380721f6c0d980598af601620d9c2d104b6126c202800100721f6c3ef873b07060e042bd85d703662b0a09bc2d10936101400080390fb61f7c39d8571026e096c2cc85d70a82231c02c8ac3070606ce1fc80b70dee16e42dd87e71776195458c40598bae1914557862f00b20cc453c8666826f180424d8405057a000401c87db0f7206cc09b865d00721f6c1fe82d10a4a)) (q (ReplayFast.packedGroup 6 0x5762318801162102fe02080110c7202fc00184c1106102fe41b847b00a901ae05f815d0d1216fc31d865b045e06cc0c383c5079209a403581f684eb12c4410426d8a3226d2035c187078a138c1c684850c3e188c2ce85b317e616541b4806b1376054a134c13f0c5908be18086890b7e196c0c383c9078a118430f86230b6609d41634187828614cc5b3415d8d1213cc63440bf817e0eec277847c817f052c05f83bb09de09b409580ef098607dc1a689fb161104ae2758568817f02fc27783ba817f2c7434483010026002c00a8679013f07bc46a4041862208bc020815d03de18e42228689017e027c2778569002a002c00983d5084204aa04fc689008209a40ae809f05da146c2fe80ab0c3e188c0cd8671078e16520aec6890cb608bc344804104d2050c05f8187088a13bc58e830102b908be02084850d461a24117418780821a240c384850d4608be33b851b0d2d061e0c38339008218ec31c84450d1209a40a180bf0a7e13bc2b48af116f224120c3c0410c7211140c385690775061e344804108fe09a40c3822e84d30bc4545422f8156050c134418780821a2422d8445013a0adc095c4b10839010634483110c72010427784790a8e08bc1fb8187035a18ec28b819b0dfa02ac0ca833911fe0b0c1ae83db09861974300812b0c390f6e26187ca80830c44020841485830f6c5e34041888a12ec1608013002a002c1e983d5095e146c29586890622061c02089050c72211c28b849c830f17c40c3861e895f08bc3448445097618e4423800b002a004c1ea82c10ce6128c2f8841d04c212bc482422f8d1208ba25dc6890a2a137c117c22f0e4911f631d8af088d3137c2778aee888b1a242f486730b7e17a4344851b030a146c2df8689090a150c055441d89be13bc49f43f78d121714277861f0a8e061c393417f891e000c0088683176208ec074883502fe0bec540882887e7138c1a8439b87aa12c4210873c85f705bc17d43318c0e087c152430585120002156c21f0281043e08780e8834b069420e428189862c120fac96f0021074623f81d083c707d4008417f89e620d20bec06f0b3617fc1fe81570ada1ea2063c1e301d1022608180e8804b0db40744019821a0fca008c281018e22fc4d0881100320e2c50088a1002202243eb802513f500664d08811002202243eb80c71402228445f8309122e05dc074888d03c6006440e40c7818e02243eb89a11022083c50088a10022236c012c0ef0049031e45f80c7084e02243eb89a11022083c50088a100220c9c1ac88db01b203bc074865b051a13cc2da836306d212ec1ba81b1059e05fc43d897d02a1031e50088a11342204406380e901de02243eb89fb0021031e45f86690a7a22f432d85b7068230bc26580890fae2684408820f018e2804450801110ce1dbc46d80f101c22c5c599817d173d031e044858d0fad022645f80c704b6022424b8b2b055a0e6c42142ad8112096c24b866901d200444d0881102ee2812044c0c70022268440888670ede0224156826f01d222340f1881b103902260638843122e0222156c01113422044433876f04de0a1e05980e8829f01a40a840c79402053a008c0c700221f5c415828701ae1e52143c4c7018f179441580110fae130c3ca84b1018d055627680e8819f1bf40ad815500d2033a008c011050318943ca405b850e080a008c82b002203a445f80b309ea206c27c855c805b1a6c02d40199342204406c8a42802320ac4d08811117e004445e8625005a1e5410780c3108608ec5024011905622fc4d0881105020db442185ed071200443ca82290b5e1cac00c89a11022038c2c888670ede083c18f86331336153c2db87e7099630bc26380948503268440888bf041e0c840778a0484670a342da420787ee11220f4c1e901d303a44b287aa82d70dd427183bd0e0e04540b541fb8d1e050c1a8416b86ae0ab20aec687149d052e34781fb029501f61b18365051205ac0b380ab0b26181c03e82ae82af1664037815708861cc2074c7b501d21e74140879f0bda11f2074c15d0c761e6c22289fb01d21dcc1828207061219141fe84430bc2128c08a823312b20cc2222c46909861e5c3b9863b0f360eac182848f00061edc1d784b109821eb422287a4819300b418880c8888b166403783fd0ada111457244698f2e1e7c234847c860b1ed4182879f0503130c3c687b70ee612f425884c10cfe1eb414087a48caf0bdc04943918962008a187c68f05d90c163da83910f661a2c32b863b0f360e443d9868b091e1e5c42c8c350f4a267c2db865b0cde0c1425e84ee860b1a2c4cf85b70cb6295c1b2879709fe2b9423f8305061e318c30f80ab05a606bc483870b0f3919be1ba838914b61e721c8c76307221e5c32bc08908fb130c3b9439187221e741e0820f10490f062bc847d133d0e46261877305d30d340ff874907220ba41e0464b859e1bf231ac4f1028518a627880aa8bef17dc25f41978b3a065a155c07f055517be34784dd0a2614e40a184a3013217ba312c4c30bcb280445041fb89c607c42f24121824207ea30ec01d07522c3230ac7930986227a24bc46f0fa50b0600a82c08067125c0198b948583004c00582c0858f185430682a6858316043c041a9858e0b0415240018352000201ac0350001086610c8000820b0414000460f8d7e0002047c08f0001) (ReplayFast.packedGroup 6 0x2f6131849881770db407480b30c2a029c0d287fd00fe102c2478793062613b414981cd051a08a42e9837502be0cc40008c870fa9029e08680fd0ff9029612e8229048100fe07580dd0fc900f601e803f11a21d0a03ac0970aba01d204dc09b0c0e01dc10f82ae813b025c008407581561b3c47d4065897a0022015c3fd084100261d580bb001200ac15b806501d2227c3e582dd0f12014c008857701661d64296849100fe025c3a5843d00e9025e144896c80eb16944238865075e155447b881e80cb00243e583ab00560adc44f82dd00a6213c3ab863b100a083c1b68bb1076e071c0de8317070e0ae45cd402b80121f2c14f802b01d200743ab820f06da227c0108049898a0102015c0bb0f12014c008802b0bd615dc0598759113e25cc16d403586420dac18d402b80121f2c05d8789003a18040298011161a227c2bb80b30cfa0b6c3ac83a912e600961cf8228801302ec3c4805300220eac04b85750a82009402482b705ee019440f800906aa201401580b30eb214b4031821f00fe172c5cc80368057213c3ab8053002203a41b6889f00862ec4020867d06220dd4102865b055e2a4c22984fe80130eac15b857500a6004401280650a8219040158217020a21bc059828b006a225c0cc8008806b0fc4326400980a6004410b82f7001217442ac822d04ee09e4034861301561b3c57a40098516014c008800900d200d2004c217001201d4488811280eb014c00882f7006a01d4339867d113d01d60ad851d017a163c15440358156147c2c2402b856e0bdc3ac8063043e00d413b81050ac208b42b5825910de027405282cd0596193444b842115ce163c154807f005607cc0ad406585ee15041a78023014e1d64031821f04ee0414116842510dd012605d8789012e009402980110c02019440f80a700ea180402980490021029e1a782170486160c60e860680eb0d3c3ac852d00c6087c03f8219006e07243a582f50b52218420680a080cb00942a08575109e1d5c0328355100a09bc07480b30eb214b4031821f00fe01d401b8b9905b101961938025109e1d5c5b6880504de03a405987590a5a018c10f807f055a01d401b82590c0e0192012c3ab004a0adc0e880530e6e0042012c0530022009439b881e804b0094402835501ed00960298011014e08142bb80251761029e0298011109e1d5c2bb80e906da227c021831106ea01f204bc0bb0f12014c00883ab017e207c0538355100a025c08580c8812f02ec3c480a706aa20141d580970193032415b409781761e240538355100a014c00880bf103e025c427875704de17cc07487590a5a01fc031821f00ea00dc16c844d07d9029e053806302820eac11182b70192201407bc21d01ed032602980c90021029e02980110756029c12281670eb2088c15b85970a5e2014064c0c9113d088e0298011017e074640f810b0039059e0538249045a014c00880bf103e213c3ab83ab0c12201407d82b704de234407481150cbd03ee17b85970069029e05380fb028317cc3ac40fb80a6004405f881f109e1d5c1d5821f04ee0bdc30382b70c12201413780e9074623ea053c053002202fc40f80fb014e0b9c0b3410b80a60044427875704de0bc2053c0a704ed03ee04d82f50b5610d413b8759014f081410e880517620db405380e8817f0d3c1258a310e12026c03485ab08561d6204bc053002201bc2cc8097103e0d3c1258a3105ea09fa04bc01d0756025c15b80530022213c3ab826f01d217cc29685770eb201fc10f82ad00ea12b43a58331031205942d2409780a600441d582f7012e0744402817d0966225a05dc89f06ba227c0298011109e1d5c1d582b7098e19fc00e80bb06ea1b3c18b80e90d220da42d881e700f2298442340bb80a6004433f8223017d029e55081630175014e02980e9113e0eac1918041056e213c3ab863b0f1a20140e2809106da0236053832c80a7227c19180530f9613cc07d88050532042c04285d90282181c054808c8217227c19183ab00820adc27980fb100a042c05980530f96213c3ab85a508c6109c155436986823092196c32d060e0f44190429980aa081410b821f08660e2c074816306d20a2414c80a903190e2e189836d01220c821aec4c700810c8e263805485570d8c1b4837503620c5c30380e90b96058c21940539222014a0a2c43f0882154a029c65d00aa04fc12d889f109e1d5c1d5880506ba083c3e880e900a60e2c059814505a60b7415b83230622139c27d85c70b4a0aac3ac41458b1a097c5c5822d078d014e2c68be7041e1d5c020801705ba2e1c5048b9b009e014c11684750b760f1c1da8145063e18cc18586f10aa10f1e1ba837b067a207a1c6c68300210ce628b801085b3181c2e5425786021a3c04f41678d9e02ac0b383648407080c2de813305b2117a101c28b09e2095c10142f18aee03a2176c19101d10bae34581b306220b1c27880ab140605ea0c5c18b01d10b1e2418aec840f1a3c10342c5858a16d2161c4e701d10afe04280e8856f140422e426985f603a2127c04110f108be27280e8830f0594074415d931e11ea072c63d049d01161448143008902fe261880881230394071880480d7024415f40418d12010426f8322808318ec02085bf0d1202fc32d84f30cae0a342e98a5102ce089c17582a680830104008806b0d12057205fc06b017d)))) (q (q (ReplayFast.packedGroup 6 0x210200ac1410016137400184cf0082210400a81ef03f9005626e801482831374020889f0082130c3c9400b80820e340058141016606b426784dd04c218520d6c1410c221834005847f071a271a0a0c38d0282141c02084511685050626781408017002c00ac04110f2130444f401386720502005c4dd08a2141c16a800b002a004c48281d104e105be16a856482af130c17941398af202b207bc7d50af220a206fc0f701be02aa061c59b08fe1a3c487403380de2a0c019841880e31a3c0614049817a0492003c311009215bc003868b058e196c268851080ab103c5fa8416800f01242b7868b00aa04e400381570e2a004c23b85c511fa0b1c32d81df0b9e112c20980710186094c2004157809215bc34581570ac623f416a85bf036610220abc055027201242b7868b0bf2055c009405580921a2c2b781ad00aa17e40b740558ade08042b1805511fa00520d6c0490ade0d0c024856f0d1616740b7c157002904e6024868b0ade04e40d685f902dd06b62b7868b035a11dc005859d0b7e06cc30d41ad8ade1a2c32c800b0b8a0f9c30c8563081d05be005815788ee171418141398c720124345856f08720f541e9842d038a0dbc3b885cf02de094c18c830102ae02ac09c84ab037206b41e2416f8b9e15bc020868b0186179c18882c70cb61ca403880ab02de104c0cc86170789071602084b3127d05462f081510835012631c8049038907861ab818f0791077e2cb89ca838b071443741db8ade143a096c83f00822102062c24300de10d413b812d17b2031419d41d78672129a0eac0790319074619c84a2839b061c26a41c987de0bb20e3c63900a5071625e80408383029c11441b1851a10ec2e98363036205b20dfc0a7024906f60448155093106de2548151836e05420dac1630f85032e0b185d280db0694036848100f2032a0d5c0ff01ea1f0a0d4c507030906262e883e5015905be0b784fe810f05bc043416d82de05b2074c18901d106360c680e8834f075c07441a583ce03a20cdc4f301d106660ea80e880f301e4074407f80fe03a207fc0ff01d1043608680e883230794074418f83c203a207ac0f501d103f607e80e882030404074418389ee03a20b3c4fb01d105960c180e882c30584074415f82be03a20b1c16301d1057632e852482a3197429140e78cba039a008c67b002105063398010826b19dc00841258cea0042090c51b0021046634380108227167c008410b8bea0042083c3a10021040e1d1801081ef0e6400840df872e0042067c3a5002103261d380108183147400840bf8b42004205ec38f002102ee1ca8010816717c400840b18bd20042056c19b002102a63358010814f0e7c00840a58d0a004204bc681002102363278328810b0e044ae40818ca2048203ac34f019d0186030810680d30e0c06f405d8602076a02ac5bf06e50026264815c8007000c0044053801220da015c041041100960008bb0803314540084017802e03a42618009098e13b4000802b0166029c0d287fd00fe0eb4054854d055a20a452387d4802f071400083b70972131c0e280e3098600240008025002e01043b58863003200443e88119063a0ecc185830d056a0dfc17280b10642051c1098124804b131c0e280e3098600240158019004a0042015c4c30c720022012c00110c61dac0464019899212e40ae848f0002218c3b588a9084200ac1fa8575004a22ec00c832f060e00840d5860307a206fc1db40258a2e06d43418267083e13745a140198a8215d43b588630002015c45d899f041e082c109832f0ab60c1c0d587510846202a000c001003218e400484c300ca07da00cc00106da03a409f802500f2077c0598a61003210c42e386390872015407f801100ba01d200cc001027e00641b680e900a607e4081807480a70db4074800100a6017603284f280a700241b680e90aee02cc03a80ff00ca0e6a013c67f002100961b680e9000204fc012815f0156025c00c4025800204fc1b286cf00331e34008400186da03a4059801904a200040138829004a014c02e806901020f32034c0b302c6057c3fe80ab00fe0a24198405d8166094403c80690aba077c17a8189019605942238b42804b02cc128837506f625645f5801102be021404b83630b4e1d2c055819100ba0092029c7d500a622ec16e800106da03a400c80b304a202944018b43010a15cc0c840a586da000404080e880a7000400c836d01d20c4c029808183f2019417d405381660944401855d079a2d0c0af8085060a02aa013c0e90166094409f802700aa07e42e140278166094409a87fd00fe004427a85c310ca0e7c02e8beb004b111c14d844b006d00061b680e9003202cc128876b10c6015c189843108760a342e982290b8e057c1ba87fd00fe0cc43ea800111760b7401380ad0aba0294414802500221634040805309da0ed406086c10382176c3d3898a814b0db407480b3086210ec2e387fd00fe0a3400c85d302be0cc401381df04a201741148375064e20a418983ab06b20542013c31306da03a41d580b3086210ec2e387fd051a00642e9815f00fe0cc43ea800111760b74114837504a202ac27a81a9004e0d641da81bb02b500661b680e90c2a02ec05980a7034a1ff403f818f075a102c3078019089e148405240198166029c0d287fd00fe063c1d681a7017a0a9400c8289102d) (q (ReplayFast.packedGroup 6 0x274304826d0dfa02ac3fe8481051616f442e8536802320a4431876b098601544078001121200940218acd07a20dd41bc86a505c200441db85d10bbe3102046c3390982006443c406d83e6075c303806c80d72fe4029400b85ee11fc005809280ab08741aa81c8806b210431c8841004e18ec3fc804100a6015401a8c5b096220e419c81350eba129a02ac841004e18ec3fc801700ae01042378587096220e419c8013026a02bc2e882cf08d2044c2a0805510620cfc05581d907ea155a02ac405050900ee12380ce806b06fc2a681c1014e159c035813506ca0ce409d4019867e09b407f4017802e1efc05180170f7e00d43ea81c7004e18ec3dd800101de237c26087bd0f8a029c2a6813506ca1bf4090801902da03544be80d302a500c62138b1c802f0154018803b0c7a04e400b823e807700c431e8055006200d401d845d008206740468829031a22a4058c0c9071a010405880b303121bf443c81bb089103261c681be811b0104523880e807700ec31c82dd101e218c0ce8317049a2e6c1db82b90f8d00c602984c302720324029813d004e0e345fc83390a0216246268031105202341b180110576106a046c33906ea023420d413d8192014c02a813d0c760adc5fc80130672174405980ad01ee2a24130809882b70614005c00b089e006429a413d827a02740ad413d8c762fe2085c63b10f103260298055006a0324013810a8193015401a813d06720324407802b002604d4167815b8dfa056a09ec05500a600d40b480c98192014a085c80f0193083c11d4055844a210402a81f70986071a02ac8410ff2071c02a84b1107202be0138339002614e4325813480ab009c10784eb08d2014c25888390672004c09a85d10226042c2bc8c350dfa204c418800f01921cd201ac0350f7e0154051c775002e0a043dd403580aa02bc06580530c7a028c06580350ef2014c0aa821b01fa04341438580806b1634000820f002e2f2c3bf872f006904e60fb87928197123c26181f70c2902be2c680550efa2104013819b0c76196c31c87f90b6e014c1078aa7139d028e0d381a501fd015602a87d5004e066c32d84270682073458e4055818e02bc02d805300aa01041c6880f014611fc29f800f04d204840d440a3820201040518205064a0d2409c88288147010443c8c350279016e31e823e80ab02bc0b7858d018e0adc16e8055004e066c32d85b7084e0d0431d8af100322bec29d4055818e203c080819902023134202805b040a0c941a48829091e031c13482b3019616dc25888a902b614c40b280a315fe0fd402a416587fa06e20adc339001e004c23585d10c91032e134858d0195016e08082dd0b1a031c09f81650b6e056c132825f04d2012c11682ed0316054c03c807f01aa06bc19b87fd00b602aa0adc2dd04ca012c0ad8349105231ec0fe416585ba16342a983df07c209943058bb50d6102be0b7858d027e0c4c000820f015e11740208165113e076c0bf887883b7083c2c682c0815f0b74057416f818e2104013819b0cb6149c00c853882cb0554063838d089206f209cc139071a04f40eb8595090a0bf4310413d815a0e3404e8287037e17ac0eb825303c60df40b740cb82020c941a480c7013a0a1c10080cb0ba625f421c816502a600dc09e83d70672128c4ef83fc83af027410080aa83330bb404e820103cd03e605281db01f106461a58389048a309c0a1403380660c3a0c6c13103ad053e1ba814f01bd057e0c881990c5103fe04e80aa80ef01e417680e9030e058c27e855f00ee094207ac18f077e15ec0af836705160a5c074818d01fe03d415e425185160af2124c0d903150916099834b077d06f60aa80890379073600c81cc83ab061c0ea818d09c60a741b3421f830e087c0c885108487137c0f7827c8483037c1e2421f89e2061c0ea821e846704cc0f041e583ca296a09cc5d10271088e0c182bf05d9087e288815f015508663228ab8842f07fc0cc81910af60d1a104c2ff01bd033e067833c835302c40d44201820607ca0fec113046507ce0af836483cf01e405541e586ea04920efc121026903e606f80f883bb190c32280231051076609089c48393040419241c5802e08320ddc4dd05c506e608982c50ac901de03b8451088e17ec15740f9815a029409240c58266227c1df80c502fa03e441781eb0e920a3c2e6417d898e1e4a062c635077d02d6002882911b60d5c09982f9018a036425980b4824f01e403f84e30b5e1ff40b18510818b07bc0b583be816b22a4042c6bb03b218a2040c33505d90186001848f037207143b58863101e000400b879301020a5441480b50faa008c24d80c5010a065425b834f0ed6123c43c802100de08145ef82190ae220bc3fe8bd500c202aa062c80f002e1e4c000876b10c6020414a8829091e02d43ea834f00460ecc0dd8127096e21e40108a83040a031441740b5802e00041078bcb0fa200d601a83dd0041020640780170f2616342ba87d5010202161ba837b0e2220a2040c80f0b1a1f542ba83ab0b0e117400b87930b1621e40be88a900de00043b5863f07660ec416980b50e3220a41848081010906f60e481bc810b021417241c58c72000a0dcc63d000506b62fe81dc8283165402088790faa1a3c00a882901ee23b42e888a90c32186c29589b50bf90056227800b0082137400180150d1e) (ReplayFast.packedGroup 6 0x81449e801111b5011631c863d02660a9c145804500b201f43fe806707d21044298849880b3170456787fc80972ebc02c88a88093000404386390c7a203c431876b0c7e04cc2cc805f0be61c1c1c18381009205540f4805d00d50126468822d0612003407188db040a082c13d80490096070c0a34087810e0236000808b80c228d2043c0090c7a01d611f800503de04cc2bf809f0d1a05ac4144009801204e2036c15503d218e4035828700b901ae09382ec80bb03f408687fc80670bb40c5807f036900a61ab81ef0065007e24b80410002018409687d504ae010431e880f0d1e06cc3c9822110520c24014805d00d622a44fa821906ea08b40fd8045003d01ae2cb806d0bde01ac227819680db1a3c27484790f4101ae02085ef16850176020880f0f2620a44318309001a08e4023c4f103f500a60208221105218f4407868f0366000423f80350b3601740618015089e0e7428382070a7e14d407381f10a260b3416488a9032a00a40238417010e09cc1524063892e000425e889f00a61f2c1dd80070eda1e24031809900ca12d444b4065946e06dc251406380a6166c175403786ae00da024c6b50d4a1a6c369823d0d31010e0f78108807716643b84037831e010a01ac68f03d20554224402f8202043c3c4401b82a2106c11784d30315003e00787750f12043c0ac400f80aa2c12005c20f0b1a018a000c00b000218ec31e81808003000400580350c72003c02484c704b6203c3c9801b014a22ec05e802f10520d3424485f6805f083c1e084c510f22f742f08443083604bc060816d06c9006e3c9801b05d220a200dc793101e006c262820f0b1a218c3b58879007622ec01b88db017a05e407580dd005d006e184858d0a8208d400d88ed05a222a200dc58d0035012600584c7006a18e4024879280af16643494049806a18e400087d5017a15fc04e8748801f00d431c800b001e05f2008c0db0de1003e00080350c72203c0c7808900921f542c6800f105202ec2ee400f806a18e4000880f001e002c0088025898a21e2008c08900921f5402b820f014a22ec1e0858d031e0ccc1168bdd08360ff40548564801f00d431c880f0002022402487d500220194044818f0446003c1e281f9168600942bd4011802220a4107858d027e018e203801a8093063c00283570afe053c4144047808e2eba017c02f0e9201b201ac00b0302002c1e780350016012425e8804809301242c68001012e0ba4005820f097a213c40f830900c6001c44e88db017a03ac06e802f06361d240bc806c80c7002c25e881f0002025c0318578809300040248957001501261ab8097026e10bc0f580de806b002c01a8180807702b40d980f8806b002c1e7803b0002025c0c782e9009200d4402881f13f6036403580650586059c007884680db049409a83c50ba2140c169857b07d62e6c0c987ae80d7025c32d82ed00f20a8412040498002025c174803b0016012422a4065817a0002024c0010af21744024403b80160f3c000800b0076255a031c5d103c9017e08a811b0bc222a2021c089150500ee0c78357012e0f0c10481e0806f12f4010402582c2062a000c0430001008e25884288003002c26388410076002c3b5879300ca123c01b846f004a20a41a7863d101e00040118575098a21e401082050209008e011849b069e02b402f824b01f61c243fe402588de0bdc3c9806300da08342ba854108de1e4c0ee88630ed60004184802511be01ac1028213041603741bb84c50d3a1a8443c87210d8601bc2cd827b045a2344091855b0ab2127c13585e280db131443c843717b9018e17b848f0f260774431876b00aa203c000802511be0814109820b098a03cc43c821500de2f6a01bc793006e035c414403790c61dac01b826f041900de247879310c61dac02a8089101e000401288df040a084c10580f3050e03343fe807f00c6131401b83e910f101960058065108100c61a08030807700ec021c00b097a071a01dc7d5108200ec31e876b091e002c4078001041e163426280208077014c01ac4bd001500be05f8124804f161c25040198eaa022a00bc1d30011003e08981248017003c005401389d2151a007c119017a02740a1800e80230d3410b400f878a077c2bd400b801e18e401a800b038a003a005c793006a005c008800b005e003c24788290046004c00c80b108dd00661a788630ed60c5c1ba8703184e07d403a8129105d004e1a78089007601d2008c63d001d002e01a80170ed6218c407801104de11bc1c6800b0032074400980990159006643c876b10c609bc23788a903120e3400c8107020602ac242815a80330e340924011806a0004431876b001e005c063804306ea01b40de400f802e004402984c303ee0e4400b8011008211bc01a8053098607dc013808d067204d405783750336024c0138339002604d416786fd001e11ac2e8804108de161c30285b70032009c19c8013026a0b3c37e800f015e13bc26f8a3f0082121c31d85bd01361e8a049c00101de237c3a18815062d023601a805300220234029801109622a52046c4b1007a000426181f71042214c0bb88df0086031c0cd80d906ea0bb40c585af00fe058c39e401180a6130c008813880d700040214011802e00d403583390936014c011876b10c620a4046838d08de0044137880f06aa130443c8339147e))) (q (q (ReplayFast.packedGroup 6 0x87c4234003801a032c06380050002002400188410336007a002c00d03d2001400880cb002e22ec0d9868f0032049c1f9820f090a28bc43c8c350a7e0c5413440178196004400681e9000a1a34015819b092600841e5853913f6134c1244011801a07a4002858d000200240018011041e020c58b84c3027212fc01e8017041e00044fd8a47029a0c2407080f106e21b94373869d0db615145394011801a07a40658019033618ec0084019901e049c1a9810101d2058c1484005800200240018005001a21040cd8019098604e400fc287035600ca00cc001000a00340638156800b00340f480050faa066c24981d5006100160c88001001a07a400280090006032c01a83570032008a00bc829033607a4414849303aa023a008c1e9101e124c0ea8b38800b0004002800d0012000c3df805502ad001600280ca801b000431f8009001a00443ab884f002e096c2c68029100a083c44f80410d1a227401c8bf1012203ac06e82f905d2207c523814d02f205c402185530a9e2ccc315869d0d36007c0a283d9005a182a00fc6310c56000437887cf003e133428686a4808716dc249812b051a06c41b182270772172201cc017002200240148805113e0034107858d11b60c7c40f86330712153c11485b70256124a014c0111221005e0088009113e003400480110f9604cc346822b003a027c40f8bf10f12236c10285c9025613c40a1801702f50046065800d002218ec1b082ef0a0200a4260810b17f200043f7882905620ff422184a30ffa144c2de402980220034002c63b05de00143ea81590266087461c84c110f2080c02b402180820ba44134011802200340008021101e1a3401582e90fee0ac426087ff09621a34403824308862ce404a81b115e10086008858d00020084076800d03de03bc10789fb0962130418f84bf0e8609d4319830b061a20a440a88190a9e1a9c020868d0b6e1bec4138243012a0fe45848ac3088606c2010c011001a135c010880f0d1a196c59c824302d1008626d84d90b1a00340f780ef041e27ec18f84bf0e8618cc185830d10522054108854f0fca01042dc88268023008400680010012000c01a80110b0e15d42c580270086001c01487d4802300340028023061203bc0f780010c7e236c2588205042600f402480450f821f543e680410d1a090c008849709de073c58e8039019a06c2022c357026615fc1ba84e310661c12010c00d000200240018035000a0084011400583de00141a687d50d1a07fa010c00d0962008201ac1ef0f76203c48f8148804707bc3de83451051008626b80210f9a0d7c454402183de00441ab80198afe0dd400c84e280231f5434682430021004e0998056801b004c000800900061d1c41680530c7e00843df82250ff203bc096858700460c2446d8b81008a12c40e78839009200e42468047092a00d42a5806900190126000863f0caa122c2a48636808f123424a84c107ae1bcc41840458002002400180530026008411287f9025a161c077802306122e0446f88db0e8e20b431f84d909b605cc01a8039091a034408a811f107213045604039841600041e8869b0fca1f9c2ea83931626181405c86fe806b0c242c380010012000c3a3882d00a618fc2a085d7180a231c01a848d03da0344329811d0656047c37187130ccd00d62a0820b00020f443f286d90fce194c14185ac8047000400480030046014a010c013000200240018747105a014c2c680210ff203bc10784c1025a20c446d8813063e18cc185830d04221a9c37d84b110720fe40988ac30bc1008600480010006089200ac0010fca1a6c1c98b1305be1bfa009c0010012055c029400d800215042eb88c7016d0026046806d004200240f7800d04b6288c02081b30d1e004c01a830f08fe137400a8b430c3e10242e8807101ed00d60108a23001207bc006825b006a0d3403981ac806b0084511868f001207bc0098041001a096c1a884e3090a14fc26e81410545008601a8639080a0004006858d0c7e00240f7813f091e016c3b58863041e138401088290562236c06c80eb01ba05c40bc833304621a9c34e869b0dea00e41f185bb087e153c305862b005b0b7c01686ff0342199201cc001041e218c2c68b9f0aa21f9c3158631099a140c285841b115100d602d80090c02003412d85a30002163431f81ef041e138431c88290ed6218c43c82b111b6291c58b80d901d603740b88179066608b411886a70d3a1bec01a83d70f621264265865509d210042018b4307fe16cc5208110806b0004158820f0b1a2e7c2a887e70c5618c4266850d0f5e014423883fa80130024072401f85be00e2004c009008a18e445d8035001218e445d801f0712011a00fc1390012003412d831306b6007a022c00902721324021c24f10ed007e07189fb0296209a004c1390012007c193806d080a00340008be7041e163431f83ab091e038c31c831f0ed618bc319830b126215442dd86f1009a013c16b86030cc619840d18384803f04e4006801f02aa07a4021863900d5010e06c810d01fa27ec03d87e0803f003407189fb141900360068c8e802300c432d400d810e0034000808b008601d2006c0010116064409c801f0b0e00041d58087080a123c31c863d0ed6218c414880f0612003402485410bae2b0c60288c704720fd411b804b070602dc2db85bb008a) (ReplayFast.packedGroup 4 0x40308840800b0024002884f0c72218c002c005001b131c0014005800a002400680190f11003600680058012003c00286390f110016002800f0aea000c00083ab0012063c31c881f004612cc402800b0f96018c60283570eda15fc12a822d080a138c050807908b21b22007c793000a005c00086470012000c0c780890042003c00f84b300520c243ea83570afe0dd453440298112063c00180010f76201c01b809900ca020200fc3ab0006007c0004021800a005c414863d0016203a00bc009000600043c4881f031e0084158800b113a20140d9802f06a603d403b84e2800b001400b85f70033072c1c4822902be006200bc005001217dc3c44005802e18e400180090f12207c0c784b3112e008c40280050f9615fc1ba8705045a00ec4378025898a000a011c00912210016004881f000612cc44b878913f60364002801b898a21ba002c18f0012000c00083fd050e019400240198032088c00d818a803f1c7c00f87bc8043002400180010f96018c00fc2330c02057200bc0170f25006e0c3866c8033060c117866c802f005c00180010012063c44f88a90112006c01240178966000a008c23100061ebc34e87e70d6d00360c784be801312f4001400585da062c03f81630eb1000e0018009113e0034004800300a6066c2498341084e)) (q (ReplayFast.packedGroup 3 0x236a003c009001e005c44f83090002000c25988970eae014c31f8005000e22740138013041e23a40a689fb162e03ac06e817502f2009443783fd002214a42368473033e08c43d7801507061b02008c0030002140c2828509094a00442324013801e002400184b3112e00343e5801b0012014c037801307fa1664233401780120072007c08d001e17b4006400f946a283402d800f001a04fc00580250c72000c25988a910f2000c00085e102a2106c08a84d312b21c1a007c05b001a18e441487d5000612cc45483570266002405a82050c4e011404283bd0189003600183cf0c7200343c94005801200140298639000a) (ReplayFast.packedGroup 2 0x80030012213c31c8862800301840004003801200340078003103e00242f6805280070024007875700a6003409f8003000218fc00284b3002e001c2ba800b00c61f2c60286010bae09540998357045a08dc08b857d08ae16e42dd8205007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292763 : (runProg 6 (evenMask 217) (s2292763,get4 s2292763 0) p2292763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h22 h28 h44 h50 h58 h60 h62 h64 h93 h94 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292763 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4023,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z849 65),Z1814,Z2859⟩,⟨⟨Z291,Z4116,Z291,Z291⟩,Z1022,Z2055,Z3294⟩,⟨Z478,Z1226,Z2380,Z3665⟩,⟨Z685,Z1571,(R u60 Z2655 60),Z3947⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,Z904,(R u37 Z1880 37),Z2910⟩,⟨⟨(R u71 Z327 71),Z4139,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1118,Z2188,Z3323⟩,⟨Z512,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2430,Z3821⟩,⟨(R u7 Z723 7),(R u93 Z1594 93),(R (R Z2697 u114 114) u124 124),Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4077 u62 62),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z944,(R u37 Z1908 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z366 71),(R u71 Z1163 71),(R u60 (R u44 Z2237 44) 60),Z3424⟩,⟨Z547,(R (R Z1391 u89 89) u123 123),(R u57 (R u50 Z2490 50) 57),Z3904⟩,⟨Z768,(R Z1654 u94 94),Z2783,Z3985⟩⟩,⟨⟨⟨Z180,Z4096,Z180,Z180⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R (R Z3232 u64 64) u191 191)⟩,⟨Z450,Z1202,Z2359,Z3598⟩,⟨Z629,(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2630,Z3926⟩,⟨Z796,(R u50 Z1732 50),Z2829,(R Z4004 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4027,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 Z868 50),Z1831,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z296 u69 69),Z4123,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u93 Z1051 93),Z2061,Z3304⟩,⟨Z482,(R u57 Z1239 57),Z2392,Z3690⟩,⟨(R Z699 u94 94),(R u93 Z1580 93),(R u50 Z2660 50),Z3951⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4048 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z915 u114 114),(R u37 (R Z1888 u5 5) 37),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z332 71),(R Z4145 u62 62),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1125,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3328⟩,⟨Z522,Z1355,(R (R Z2459 u64 64) u176 176),Z3854⟩,⟨(R u71 Z736 71),Z1604,(R u37 Z2712 37),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z950,(R u101 Z1934 101),(R u57 Z3011 57)⟩,⟨(R u71 Z370 71),(R u71 Z1171 71),(R u60 (R u44 Z2243 44) 60),Z3471⟩,⟨Z575,Z1423,(R u50 Z2551 50),Z3910⟩,⟨Z774,(R Z1658 u94 94),Z2795,Z3989⟩⟩,⟨⟨⟨Z184,Z4102,Z184,Z184⟩,Z999,(R u101 (R u71 Z2000 71) 101),(R (R Z3236 u64 64) u191 191)⟩,⟨Z456,Z1210,Z2366,Z3603⟩,⟨(R u93 Z641 93),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z2643 u113 113),Z3932⟩,⟨Z800,Z1753,Z2834,(R Z4008 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z880 50),(R Z1866 u108 108),Z2889⟩,⟨⟨(R u7 Z311 7),(R Z4129 u62 62),(R u7 Z311 7),(R u7 Z311 7)⟩,(R u93 Z1064 93),Z2126,(R Z3311 u124 124)⟩,⟨Z490,(R u57 Z1251 57),Z2404,Z3750⟩,⟨(R Z704 u94 94),Z1584,(R u60 Z2665 60),Z3956⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R u65 Z69 65),(R u65 Z69 65)⟩,Z919,(R u101 Z1892 101),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z340 7),(R Z4151 u62 62),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1132 7),(R u60 (R u44 Z2226 44) 60),Z3359⟩,⟨Z529,(R (R Z1364 u28 28) u155 155),Z2475,Z3896⟩,⟨(R u71 Z745 71),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 Z2736 101),Z3975⟩⟩,⟨⟨⟨Z157,Z4086,Z157,Z157⟩,Z961,(R u101 Z1939 101),(R u57 Z3015 57)⟩,⟨(R Z410 u137 137),Z1177,(R u101 Z2311 101),Z3500⟩,⟨Z593,Z1431,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3918⟩,⟨Z780,(R u37 (R u1 Z1678 1) 37),Z2806,Z3994⟩⟩,⟨⟨⟨Z188,Z4106,Z188,Z188⟩,Z1009,Z2030,Z3257⟩,⟨Z460,Z1217,Z2370,Z3632⟩,⟨Z658,(R (R (R Z1524 u22 22) u29 29) u62 62),Z2647,Z3938⟩,⟨Z804,(R Z1762 u114 114),Z2841,(R Z4013 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4038,Z35,Z35⟩,Z892,(R Z1870 u108 108),Z2906⟩,⟨⟨(R u71 Z319 71),Z4133,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1108,(R (R Z2165 u105 105) u108 108),Z3318⟩,⟨Z499,Z1305,Z2415,Z3757⟩,⟨(R u7 Z714 7),Z1589,Z2683,(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,Z935,(R u101 Z1899 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u7 Z344 7),Z4161,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1146 7),(R u60 (R u44 Z2233 44) 60),Z3386⟩,⟨Z540,Z1384,(R Z2484 u108 108),Z3900⟩,⟨(R u71 Z751 71),Z1637,(R u50 Z2754 50),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z162,Z4090,Z162,Z162⟩,Z969,Z1958,(R u122 Z3201 122)⟩,⟨Z440,Z1191,Z2336,Z3521⟩,⟨(R Z597 u108 108),(R Z1442 u124 124),(R Z2616 u179 179),Z3922⟩,⟨Z790,(R u50 Z1724 50),Z2813,(R Z3999 u22 22)⟩⟩,⟨⟨⟨Z287,(R Z4112 u62 62),Z287,Z287⟩,Z1018,Z2051,(R Z3262 u123 123)⟩,⟨Z470,Z1222,Z2374,Z3649⟩,⟨Z671,Z1559,(R u50 Z2651 50),Z3942⟩,⟨(R u1 Z819 1),Z1787,Z2855,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4024,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z859 u89 89) u113 113),Z1817,Z2863⟩,⟨⟨Z292,Z4117,Z292,Z292⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2056,Z3298⟩,⟨Z479,Z1227,Z2382,Z3666⟩,⟨Z687,Z1572,(R u60 Z2656 60),Z3948⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,Z907,(R u37 Z1882 37),Z2911⟩,⟨⟨(R u71 Z328 71),Z4140,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1121,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3324⟩,⟨Z515,(R u122 Z1334 122),Z2432,Z3823⟩,⟨(R u7 Z725 7),(R u93 Z1595 93),(R (R Z2699 u114 114) u124 124),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4078,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z945,(R u37 Z1911 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z367 71),(R u71 Z1165 71),(R u60 (R u44 Z2239 44) 60),Z3427⟩,⟨(R u44 Z553 44),(R (R Z1393 u89 89) u123 123),(R u57 (R u50 Z2493 50) 57),Z3905⟩,⟨Z769,(R Z1655 u94 94),Z2788,Z3986⟩⟩,⟨⟨⟨Z181,(R Z4099 u62 62),Z181,Z181⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R (R Z3233 u64 64) u191 191)⟩,⟨Z452,(R Z1203 u22 22),Z2361,Z3599⟩,⟨(R u93 Z631 93),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2639,Z3929⟩,⟨Z797,Z1734,Z2830,(R Z4005 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4029,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 Z873 50),(R Z1841 u164 164),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z298 u69 69),Z4124,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u93 Z1054 93),(R u57 Z2070 57),Z3305⟩,⟨Z483,(R u57 Z1244 57),Z2394,Z3691⟩,⟨(R Z701 u94 94),(R u93 Z1581 93),(R u60 (R u50 Z2661 50) 60),Z3952⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4049,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z916 u114 114),(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4146,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1126 u94 94),(R (R Z2222 u105 105) u123 123),Z3351⟩,⟨Z523,Z1358,Z2463,Z3866⟩,⟨(R u71 Z739 71),Z1606,(R u37 Z2714 37),Z3971⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,Z952,(R u101 Z1936 101),(R u57 Z3012 57)⟩,⟨Z386,(R u71 Z1172 71),Z2276,Z3472⟩,⟨Z577,Z1425,(R u50 Z2560 50),Z3913⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),Z2799,Z3990⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,Z1000,Z2011,Z3245⟩,⟨Z457,Z1212,Z2367,Z3604⟩,⟨(R u93 Z644 93),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R Z2644 u113 113) u123 123),(R Z3935 u62 62)⟩,⟨Z801,Z1756,Z2836,(R Z4009 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4035,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u50 Z884 50),Z1867,Z2890⟩,⟨⟨(R u7 Z315 7),Z4130,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1072 u69 69),(R u44 Z2132 44),(R Z3312 u124 124)⟩,⟨Z491,Z1288,Z2409,Z3752⟩,⟨Z705,Z1585,Z2666,(R Z3958 u62 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R u65 Z70 65),(R u65 Z70 65)⟩,Z922,(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z341 7),Z4152,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1135 7),(R u60 (R u44 Z2229 44) 60),Z3382⟩,⟨Z531,(R (R Z1365 u28 28) u155 155),Z2476,Z3897⟩,⟨(R u71 Z746 71),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u101 Z2742 101),Z3976⟩⟩,⟨⟨⟨Z158,Z4087,Z158,Z158⟩,Z964,(R u101 Z1940 101),(R u57 Z3116 57)⟩,⟨(R u65 Z418 65),Z1182,(R u101 Z2317 101),Z3501⟩,⟨(R Z594 u108 108),Z1432,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3919⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),Z2807,Z3995⟩⟩,⟨⟨⟨Z190,Z4107,Z190,Z190⟩,Z1010,Z2031,(R (R Z3258 u123 123) u125 125)⟩,⟨Z462,Z1219,Z2371,Z3635⟩,⟨Z662,(R (R (R Z1525 u22 22) u29 29) u62 62),(R u50 Z2648 50),Z3939⟩,⟨Z808,(R Z1763 u114 114),Z2843,(R (R Z4015 u22 22) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4039,(R u1 Z37 1),(R u1 Z37 1)⟩,Z895,(R u37 Z1873 37),Z2907⟩,⟨⟨(R u71 Z320 71),Z4135,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1109,Z2170,Z3319⟩,⟨Z503,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2418,Z3810⟩,⟨(R u7 Z716 7),(R u93 Z1590 93),Z2692,Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4072,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z938,(R u101 Z1901 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z361 71),(R Z4163 u62 62),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1148 7),(R u44 Z2234 44),Z3388⟩,⟨Z541,(R Z1388 u89 89),Z2485,(R Z3901 u22 22)⟩,⟨Z758,Z1641,(R u50 Z2765 50),Z3981⟩⟩,⟨⟨⟨Z163,Z4093,Z163,Z163⟩,Z970,(R u37 (R u7 Z1962 7) 37),(R (R Z3208 u94 94) u125 125)⟩,⟨Z443,Z1199,Z2347,Z3522⟩,⟨(R Z598 u108 108),(R Z1444 u124 124),(R Z2618 u179 179),Z3923⟩,⟨Z791,(R u50 Z1726 50),Z2815,(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z288,Z4113,Z288,Z288⟩,Z1019,Z2052,(R (R Z3263 u123 123) u125 125)⟩,⟨Z472,Z1223,Z2375,Z3651⟩,⟨Z679,Z1560,(R u60 Z2652 60),Z3943⟩,⟨(R Z833 u145 145),Z1791,Z2856,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4025,(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,Z1818,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z293,Z4118,Z293,Z293⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2057,Z3299⟩,⟨Z480,Z1228,Z2385,Z3670⟩,⟨Z691,(R Z1574 u29 29),Z2657,Z3949⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z912 u114 114),(R u37 Z1883 37),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z330 71),Z4142,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1123 u94 94),(R (R Z2218 u105 105) u108 108),Z3325⟩,⟨Z519,(R (R Z1335 u89 89) u94 94),Z2435,Z3824⟩,⟨(R Z728 u143 143),Z1597,Z2700,Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4079,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z947,(R u101 Z1932 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z368 71),(R u71 Z1167 71),(R u60 (R u44 Z2240 44) 60),Z3469⟩,⟨Z557,Z1421,(R u57 (R u50 Z2497 50) 57),Z3906⟩,⟨Z770,(R Z1656 u94 94),Z2793,Z3987⟩⟩,⟨⟨⟨Z182,(R Z4100 u62 62),Z182,Z182⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R (R Z3234 u64 64) u191 191)⟩,⟨Z453,(R Z1205 u22 22),Z2362,Z3601⟩,⟨(R u93 Z635 93),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z2641 u113 113) u123 123),Z3930⟩,⟨Z798,Z1749,Z2832,(R Z4006 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,Z878,Z1856,Z2886⟩,⟨⟨(R u7 Z305 7),Z4125,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u93 Z1058 93),(R u57 Z2074 57),Z3306⟩,⟨Z484,(R u57 Z1245 57),Z2398,Z3692⟩,⟨(R Z702 u94 94),(R u93 Z1582 93),(R u60 (R u50 Z2662 50) 60),Z3953⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4065,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,(R u101 Z1890 101),(R u57 Z2924 57)⟩,⟨⟨Z334,Z4148,Z334,Z334⟩,(R Z1127 u94 94),(R u44 Z2224 44),Z3352⟩,⟨Z525,(R (R Z1362 u28 28) u155 155),Z2465,Z3868⟩,⟨(R u71 Z740 71),Z1608,(R Z2722 u181 181),Z3972⟩⟩,⟨⟨⟨Z153,Z4084,Z153,Z153⟩,Z954,(R u101 Z1937 101),(R u57 Z3013 57)⟩,⟨Z387,(R u71 Z1174 71),(R Z2299 u173 173),Z3475⟩,⟨Z578,Z1426,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3915⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R Z2800 u114 114),Z3991⟩⟩,⟨⟨⟨Z186,Z4104,Z186,Z186⟩,Z1002,Z2025,Z3246⟩,⟨Z458,Z1213,Z2368,Z3610⟩,⟨(R Z647 u69 69),Z1512,(R Z2645 u123 123),(R Z3936 u62 62)⟩,⟨Z802,(R Z1759 u114 114),Z2837,(R Z4010 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4036,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z885 u22 22),(R Z1868 u108 108),Z2892⟩,⟨⟨(R u7 Z316 7),Z4131,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1103,(R (R Z2142 u58 58) u170 170),(R Z3315 u124 124)⟩,⟨Z493,Z1293,Z2411,Z3754⟩,⟨(R u7 Z710 7),Z1586,Z2679,Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4069,(R u65 Z71 65),(R u65 Z71 65)⟩,Z926,(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z342 7),Z4158,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1137 7),(R u44 Z2230 44),Z3384⟩,⟨Z535,(R (R Z1366 u28 28) u155 155),(R Z2482 u108 108),Z3898⟩,⟨(R u71 Z748 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2748 u113 113) u125 125),(R Z3978 u62 62)⟩⟩,⟨⟨⟨Z160,Z4088,Z160,Z160⟩,Z966,(R u101 Z1941 101),(R u57 Z3117 57)⟩,⟨(R u65 Z424 65),Z1187,(R (R Z2325 u105 105) u125 125),Z3505⟩,⟨(R Z595 u108 108),Z1434,Z2594,Z3920⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),Z2808,(R Z3997 u62 62)⟩⟩,⟨⟨⟨Z284,Z4109,Z284,Z284⟩,Z1011,Z2033,(R (R Z3259 u123 123) u125 125)⟩,⟨Z467,Z1220,Z2372,Z3641⟩,⟨Z664,Z1553,(R u60 (R u50 Z2649 50) 60),Z3940⟩,⟨Z811,Z1765,Z2847,(R Z4016 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,Z901,(R u37 Z1874 37),Z2908⟩,⟨⟨(R u71 Z321 71),Z4136,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1112,(R u44 Z2175 44),Z3321⟩,⟨Z505,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2420,Z3816⟩,⟨(R u7 Z720 7),(R u93 Z1591 93),(R (R Z2694 u114 114) u124 124),Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4074,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z940,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u71 Z362 71),Z4164,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1149 7),(R u60 (R u44 Z2235 44) 60),Z3390⟩,⟨Z545,(R (R Z1389 u89 89) u123 123),(R Z2486 u108 108),(R Z3902 u22 22)⟩,⟨Z761,Z1642,(R (R Z2777 u22 22) u62 62),Z3982⟩⟩,⟨⟨⟨Z178,Z4094,Z178,Z178⟩,Z971,(R u37 (R u7 Z1971 7) 37),Z3211⟩,⟨Z446,Z1200,Z2356,Z3545⟩,⟨Z626,(R Z1446 u124 124),(R Z2619 u179 179),Z3924⟩,⟨Z794,(R u50 Z1728 50),Z2817,(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z289,Z4114,Z289,Z289⟩,Z1020,Z2053,Z3292⟩,⟨Z473,Z1224,Z2376,Z3661⟩,⟨Z680,Z1562,Z2653,Z3945⟩,⟨(R u65 Z840 65),Z1799,Z2857,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,Z866,Z1822,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z295 u69 69),Z4119,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1050,Z2060,Z3300⟩,⟨Z481,Z1233,Z2388,Z3689⟩,⟨Z696,(R Z1579 u29 29),(R u60 (R u50 Z2658 50) 60),Z3950⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z914 u114 114),(R u37 Z1885 37),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z331 71),Z4143,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1124 u94 94),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3327⟩,⟨Z520,Z1341,Z2444,Z3825⟩,⟨(R u71 Z733 71),Z1598,(R u37 Z2703 37),Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z948,(R u101 Z1933 101),(R u57 Z3010 57)⟩,⟨(R u71 Z369 71),(R u71 Z1169 71),(R u60 (R u44 Z2242 44) 60),Z3470⟩,⟨(R (R Z567 u28 28) u140 140),Z1422,(R u50 Z2547 50),Z3909⟩,⟨Z772,Z1657,Z2794,Z3988⟩⟩,⟨⟨⟨Z183,Z4101,Z183,Z183⟩,Z997,(R u101 (R u71 Z1999 71) 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z454,Z1209,Z2365,Z3602⟩,⟨(R u93 Z637 93),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z2642 u113 113) u123 123),Z3931⟩,⟨Z799,Z1751,Z2833,(R Z4007 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4032 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z879 50),(R Z1865 u108 108),Z2888⟩,⟨⟨(R u7 Z306 7),(R Z4128 u62 62),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1060 93),Z2117,Z3310⟩,⟨Z485,(R u57 Z1250 57),Z2401,Z3696⟩,⟨(R Z703 u94 94),(R u93 Z1583 93),(R u50 Z2663 50),Z3955⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4066,(R u65 Z68 65),(R u65 Z68 65)⟩,Z918,(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z339 7),Z4149,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1128 u94 94),(R u44 Z2225 44),Z3353⟩,⟨Z526,(R (R Z1363 u28 28) u155 155),Z2469,Z3895⟩,⟨(R u71 Z742 71),Z1620,(R u101 Z2729 101),Z3973⟩⟩,⟨⟨⟨Z155,Z4085,Z155,Z155⟩,Z958,(R u101 Z1938 101),(R u57 Z3014 57)⟩,⟨(R u1 Z389 1),(R u71 Z1175 71),(R u101 Z2304 101),Z3495⟩,⟨Z584,Z1428,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3916⟩,⟨Z778,(R u37 (R u1 Z1677 1) 37),(R Z2802 u114 114),Z3992⟩⟩,⟨⟨⟨Z187,Z4105,Z187,Z187⟩,Z1008,Z2028,Z3247⟩,⟨Z459,Z1215,Z2369,Z3613⟩,⟨Z652,(R (R (R Z1522 u22 22) u29 29) u62 62),(R (R Z2646 u113 113) u123 123),Z3937⟩,⟨Z803,(R Z1761 u114 114),Z2839,(R Z4012 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,(R Z1869 u108 108),Z2895⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4132,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1105,Z2161,Z3317⟩,⟨Z496,Z1294,Z2414,Z3756⟩,⟨(R u7 Z713 7),Z1588,Z2680,Z3960⟩⟩,⟨⟨⟨Z87,Z4070,Z87,Z87⟩,Z932,(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u7 Z343 7),(R Z4160 u62 62),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1139 7),(R u60 (R u44 Z2231 44) 60),Z3385⟩,⟨Z538,Z1373,(R Z2483 u108 108),Z3899⟩,⟨(R u71 Z749 71),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2753,Z3979⟩⟩,⟨⟨⟨Z161,Z4089,Z161,Z161⟩,Z968,Z1957,(R u122 Z3196 122)⟩,⟨(R (R Z436 u89 89) u105 105),Z1189,Z2329,Z3519⟩,⟨(R Z596 u108 108),Z1437,(R Z2615 u179 179),Z3921⟩,⟨Z788,Z1712,Z2811,Z3998⟩⟩,⟨⟨⟨Z285,Z4110,Z285,Z285⟩,Z1017,Z2049,(R (R Z3260 u123 123) u125 125)⟩,⟨Z469,Z1221,Z2373,Z3645⟩,⟨Z668,Z1558,(R u50 Z2650 50),(R Z3941 u22 22)⟩,⟨(R u1 Z814 1),Z1773,Z2850,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4041,(R u1 Z43 1),(R u1 Z43 1)⟩,Z902,(R u37 Z1879 37),Z2909⟩,⟨⟨(R u71 Z322 71),(R Z4138 u62 62),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1115,Z2185,Z3322⟩,⟨Z509,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2427,Z3820⟩,⟨(R u7 Z722 7),(R u93 Z1592 93),(R (R Z2695 u114 114) u124 124),Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4075,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z943,(R u37 Z1906 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z365 71),(R Z4167 u62 62),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1161 71),(R u44 Z2236 44),Z3412⟩,⟨Z546,(R (R Z1390 u89 89) u123 123),(R Z2487 u108 108),Z3903⟩,⟨Z764,(R Z1653 u94 94),Z2781,Z3984⟩⟩,⟨⟨⟨Z179,Z4095,Z179,Z179⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),Z3225⟩,⟨Z447,Z1201,Z2358,Z3551⟩,⟨(R u93 Z628 93),(R u93 Z1487 93),Z2626,Z3925⟩,⟨Z795,(R u50 Z1729 50),Z2824,(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z290,Z4115,Z290,Z290⟩,Z1021,Z2054,Z3293⟩,⟨Z477,Z1225,Z2377,Z3663⟩,⟨Z682,Z1563,Z2654,Z3946⟩,⟨(R u65 Z843 65),Z1813,Z2858,Z4022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292763 ok2292763)
