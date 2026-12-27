import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2076002 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 12953460897) (lf 100066027552796) (lf 141839281831940)) (node (lf 6641530511650192507012) (lf 121510330736797) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 88521223381137) (lf 8389615723) (lf 88521223381137) (lf 88521223381137)) (node (lf 3691421747) (lf 3424565) (lf 3691421747) (lf 3691421747))) (node (node (lf 95118293082253) (lf 7315497029) (lf 1736788) (lf 95118293082253)) (node (lf 10330573015638421438472) (lf 15705333922) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 99517413499043) (lf 208915598770268) (lf 99517413499043) (lf 99517413499043)) (node (lf 11437512784544503578662) (lf 3342661) (lf 11437512784544503578662) (lf 11437512784544503578662))) (node (node (lf 10134659219) (lf 1744981) (lf 10134659219) (lf 10134659219)) (node (lf 121506840682651) (lf 8389501005) (lf 121506840682651) (lf 121506840682651)) (node (lf 102815948431523) (lf 3187075) (lf 102815948431523) (lf 102815948431523)) (node (lf 35738356244535) (lf 3539297) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 86321931657363) (lf 14967070875) (lf 86321931657363) (lf 86321931657363)) (node (lf 14966595743) (lf 1007735) (lf 14966595743) (lf 14966595743)) (node (lf 12819226795) (lf 3358995) (lf 12819226795) (lf 12819226795)) (node (lf 140200686117051) (lf 3391869) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 4630585349) (lf 14295801989) (lf 1409068) (lf 4630585349)) (node (lf 1237015) (lf 1826911) (lf 1237015) (lf 1237015)) (node (lf 2617548835) (lf 8523833403) (lf 2617548835) (lf 2617548835)) (node (lf 3959873587) (lf 3359031) (lf 3959873587) (lf 3959873587))) (node (node (lf 1433745) (lf 15906611405) (lf 2080894) (lf 1433745)) (node (lf 84122707067016) (lf 1612353545167224870) (lf 84122707067016) (lf 84122707067016)) (node (lf 450599) (lf 69827243663455) (lf 450599) (lf 450599)) (node (lf 12752183446) (lf 3195211) (lf 12752183446) (lf 12752183446))) (node (node (lf 1220629) (lf 120960574963908) (lf 1220629) (lf 1220629)) (node (lf 720662262378037388) (lf 139104127393965) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97318390292621) (lf 3285391) (lf 97318390292621) (lf 97318390292621)) (node (lf 35738356211759) (lf 3457383) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 117108525670547) (lf 68725718605909) (lf 117108525670547) (lf 117108525670547)) (node (lf 14966841503) (lf 1007667) (lf 14966841503) (lf 14966841503)) (node (lf 1450033) (lf 3424537) (lf 1450033) (lf 1450033)) (node (lf 105015911309471) (lf 3506557) (lf 105015911309471) (lf 105015911309471)))) (node (node (node (lf 13221568645) (lf 1630345) (lf 116560447045686) (lf 13221568645)) (node (lf 100615985504407) (lf 139652943790238) (lf 100615985504407) (lf 100615985504407)) (node (lf 11476983971) (lf 16980598971) (lf 11476983971) (lf 11476983971)) (node (lf 169328347856916) (lf 3359035) (lf 169328347856916) (lf 169328347856916))) (node (node (lf 10805715081) (lf 1728595) (lf 10805715081) (lf 10805715081)) (node (lf 10404368998033204142098) (lf 109412288176133265261609002) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1333091880531165192) (lf 14093884496544365527102) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 11585104751532957909018) (lf 3391829) (lf 11585104751532957909018) (lf 11585104751532957909018))) (node (node (lf 46732801122323) (lf 14899888326) (lf 46732801122323) (lf 46732801122323)) (node (lf 1302559) (lf 909359) (lf 1302559) (lf 1302559)) (node (lf 1062944631225090188) (lf 3449251) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 69823350956063) (lf 3408241) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 117108525703317) (lf 6241820701) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362346525) (lf 2056419) (lf 4362346525) (lf 4362346525)) (node (lf 401453) (lf 3326235) (lf 401453) (lf 401453)) (node (lf 9371810785588751483038) (lf 3408255) (lf 9371810785588751483038) (lf 9371810785588751483038)))) (node (node (node (lf 1677860873) (lf 1925339) (lf 1523770) (lf 1677860873)) (node (lf 819742003801809042) (lf 1585317652275527712) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1351717) (lf 2072701) (lf 1351717) (lf 1351717)) (node (lf 1482916) (lf 3440961) (lf 1482916) (lf 1482916))) (node (node (lf 1543675923) (lf 14698586323) (lf 1543675923) (lf 1543675923)) (node (lf 981871590655615122) (lf 9224444023324234498218) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 10994736874783114616866) (lf 2089213) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 137451705688234) (lf 3318163) (lf 137451705688234) (lf 137451705688234))) (node (node (lf 46732801155093) (lf 5973385241) (lf 46732801155093) (lf 46732801155093)) (node (lf 6375596059) (lf 17047609518) (lf 6375596059) (lf 6375596059)) (node (lf 11879702699) (lf 3162383) (lf 11879702699) (lf 11879702699)) (node (lf 69823216672815) (lf 3449251) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 99516339626117) (lf 68725718556701) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362346513) (lf 8523800631) (lf 4362346513) (lf 4362346513)) (node (lf 401425) (lf 3195179) (lf 401425) (lf 401425)) (node (lf 175926223028256) (lf 3539327) (lf 175926223028256) (lf 175926223028256))))) (node (node (node (node (lf 1335429) (lf 106115624206496) (lf 1277980) (lf 1335429)) (node (lf 7822122132367603810436) (lf 139103053717661) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106113677893785) (lf 8389615707) (lf 106113677893785) (lf 106113677893785)) (node (lf 3959857203) (lf 3473717) (lf 3959857203) (lf 3959857203))) (node (node (lf 95118293049477) (lf 7315628109) (lf 138552693194836) (lf 95118293049477)) (node (lf 84122774184073) (lf 1612353545167454278) (lf 84122774184073) (lf 84122774184073)) (node (lf 99517413499013) (lf 16980599005) (lf 99517413499013) (lf 99517413499013)) (node (lf 11437512784544503578646) (lf 3227975) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 10403094675) (lf 12544200349672429731908) (lf 10403094675) (lf 10403094675)) (node (lf 121506572230797) (lf 8389500973) (lf 121506572230797) (lf 121506572230797)) (node (lf 129205167038635) (lf 3195139) (lf 129205167038635) (lf 129205167038635)) (node (lf 35738356244527) (lf 3359079) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 99516071190675) (lf 1810525) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819095707) (lf 974899) (lf 12819095707) (lf 12819095707)) (node (lf 12819226791) (lf 3211543) (lf 12819226791) (lf 12819226791)) (node (lf 106115691372719) (lf 3416479) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 2483200005) (lf 1630279) (lf 1474612) (lf 2483200005)) (node (lf 30238247673875) (lf 8523604059) (lf 30238247673875) (lf 30238247673875)) (node (lf 11208532131) (lf 17114833147) (lf 11208532131) (lf 11208532131)) (node (lf 3691405331) (lf 3424567) (lf 3691405331) (lf 3691405331))) (node (node (lf 11678236816) (lf 14832738445) (lf 11678236816) (lf 11678236816)) (node (lf 87971199107208) (lf 1925227) (lf 87971199107208) (lf 87971199107208)) (node (lf 100617059360931) (lf 14093884496544902529118) (lf 100617059360931) (lf 100617059360931)) (node (lf 12282282134) (lf 3244363) (lf 12282282134) (lf 12282282134))) (node (node (lf 29138736029715) (lf 120960574963860) (lf 29138736029715) (lf 29138736029715)) (node (lf 990879889489084564) (lf 130307833036972) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 130303739076749) (lf 3293443) (lf 130303739076749) (lf 130303739076749)) (node (lf 35738356211743) (lf 3539303) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 117110136283283) (lf 68725718605853) (lf 117110136283283) (lf 117110136283283)) (node (lf 1318945) (lf 811091) (lf 1318945) (lf 1318945)) (node (lf 4362477615) (lf 3490073) (lf 4362477615) (lf 4362477615)) (node (lf 140200551866551) (lf 3539325) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 11074183301) (lf 1613961) (lf 1490998) (lf 11074183301)) (node (lf 12282175639) (lf 6376071249) (lf 12282175639) (lf 12282175639)) (node (lf 15235080355) (lf 17114816699) (lf 15235080355) (lf 15235080355)) (node (lf 1387137825643986964) (lf 3350935) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 11879456905) (lf 6107603027) (lf 11879456905) (lf 11879456905)) (node (lf 102815008792731) (lf 15906726115) (lf 102815008792731) (lf 102815008792731)) (node (lf 162730942447652) (lf 14093884494345342271550) (lf 162730942447652) (lf 162730942447652)) (node (lf 11585104749883086422042) (lf 3424597) (lf 11585104749883086422042) (lf 11585104749883086422042))) (node (node (lf 29139004497941) (lf 14899888278) (lf 29139004497941) (lf 29139004497941)) (node (lf 2214846491) (lf 8523735087) (lf 2214846491) (lf 2214846491)) (node (lf 1062946280693858444) (lf 3482023) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 69823216705591) (lf 3457393) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 99516071190661) (lf 8389369933) (lf 99516071190661) (lf 99516071190661)) (node (lf 35736342700049) (lf 2056403) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362477613) (lf 3522845) (lf 4362477613) (lf 4362477613)) (node (lf 9371810785588483047582) (lf 3441023) (lf 9371810785588483047582) (lf 9371810785588483047582)))) (node (node (node (lf 10268778629) (lf 15705260236) (lf 138550948364346) (lf 10268778629)) (node (lf 1253401) (lf 876643) (lf 1253401) (lf 1253401)) (node (lf 3557072931) (lf 1711436586065690716) (lf 3557072931) (lf 3557072931)) (node (lf 1482900) (lf 3473729) (lf 1482900) (lf 1482900))) (node (node (lf 1812111379) (lf 14295916691) (lf 1812111379) (lf 1812111379)) (node (lf 10478164982626875818004) (lf 1941613) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 96218878664867) (lf 2089153) (lf 96218878664867) (lf 96218878664867)) (node (lf 137451705688218) (lf 3440993) (lf 137451705688218) (lf 137451705688218))) (node (node (lf 29139004465157) (lf 6241869851) (lf 29139004465157) (lf 29139004465157)) (node (lf 6375858207) (lf 202317522370640) (lf 6375858207) (lf 6375858207)) (node (lf 11879702695) (lf 3211535) (lf 11879702695) (lf 11879702695)) (node (lf 106115691405495) (lf 3187075) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 117108525670533) (lf 68725718491165) (lf 117108525670533) (lf 117108525670533)) (node (lf 88521357631641) (lf 974903) (lf 88521357631641) (lf 88521357631641)) (node (lf 106114751783085) (lf 3309867) (lf 106114751783085) (lf 106114751783085)) (node (lf 1441187619047604256) (lf 100065759117336) (lf 1441187619047604256) (lf 1441187619047604256))))) (node (node (node (node (lf 1335443) (lf 178125984538628) (lf 100067101294636) (lf 1335443)) (node (lf 7822230218758660702340) (lf 139103053652125) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106113677893777) (lf 8389615675) (lf 106113677893777) (lf 106113677893777)) (node (lf 3557187619) (lf 3506485) (lf 3557187619) (lf 3557187619))) (node (node (lf 112711552966797) (lf 14832771277) (lf 139652204838996) (lf 112711552966797)) (node (lf 720660063086346376) (lf 1612353545167454246) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691372583) (lf 139105000063196) (lf 3691372583) (lf 3691372583)) (node (lf 11437512780695877238806) (lf 3342663) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 14161191059) (lf 12544200349672429731860) (lf 14161191059) (lf 14161191059)) (node (lf 88521223348365) (lf 68726792233005) (lf 88521223348365) (lf 88521223348365)) (node (lf 129205167022243) (lf 3227907) (lf 129205167022243) (lf 129205167022243)) (node (lf 35738356244511) (lf 3408231) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 117108257235091) (lf 6241869909) (lf 117108257235091) (lf 117108257235091)) (node (lf 14966579355) (lf 1007715) (lf 14966579355) (lf 14966579355)) (node (lf 16040583343) (lf 3227927) (lf 16040583343) (lf 16040583343)) (node (lf 106115691372703) (lf 3441021) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 4630814725) (lf 2670663) (lf 138550545711156) (lf 4630814725)) (node (lf 1252030385236402194) (lf 8523603999) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 11476967587) (lf 16980599019) (lf 11476967587) (lf 11476967587)) (node (lf 1482805) (lf 3473719) (lf 1482805) (lf 1482805))) (node (node (lf 1187857) (lf 663629) (lf 1187857) (lf 1187857)) (node (lf 87971199090824) (lf 7315742763) (lf 87971199090824) (lf 87971199090824)) (node (lf 11678310562) (lf 14093884496544902529086) (lf 11678310562) (lf 11678310562)) (node (lf 104465886920854) (lf 3260747) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 46730922074131) (lf 117112082825364) (lf 46730922074131) (lf 46730922074131)) (node (lf 990879889489084556) (lf 8523735147) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 792728653582860428) (lf 3326211) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 69823350956087) (lf 3391851) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 86321931657349) (lf 6241820749) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362346527) (lf 811059) (lf 4362346527) (lf 4362346527)) (node (lf 401455) (lf 3522841) (lf 401455) (lf 401455)) (node (lf 140200551866543) (lf 3359103) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 13221798021) (lf 181426532859980) (lf 138550679928886) (lf 13221798021)) (node (lf 12282159251) (lf 1585318752055656480) (lf 12282159251) (lf 12282159251)) (node (lf 15235113123) (lf 16846250171) (lf 15235113123) (lf 15235113123)) (node (lf 1387137825643986964) (lf 3375425) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 11879587985) (lf 5704933395) (lf 11879587985) (lf 11879587985)) (node (lf 102814874558611) (lf 15906726059) (lf 102814874558611) (lf 102814874558611)) (node (lf 162730942431240) (lf 17114718399) (lf 162730942431240) (lf 162730942431240)) (node (lf 138001528610971) (lf 3490133) (lf 138001528610971) (lf 138001528610971))) (node (node (lf 29138736029701) (lf 14094483606) (lf 29138736029701) (lf 29138736029701)) (node (lf 4228128799) (lf 8523735147) (lf 4228128799) (lf 4228128799)) (node (lf 7449468971) (lf 3514795) (lf 7449468971) (lf 7449468971)) (node (lf 69823216705583) (lf 3482023) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 117108257235077) (lf 8389369885) (lf 117108257235077) (lf 117108257235077)) (node (lf 2214797329) (lf 16779067602) (lf 2214797329) (lf 2214797329)) (node (lf 4362477585) (lf 3424553) (lf 4362477585) (lf 4362477585)) (node (lf 1581121) (lf 3473791) (lf 1581121) (lf 1581121)))) (node (node (node (lf 10268844169) (lf 1679437) (lf 1572928) (lf 10268844169)) (node (lf 10330573015638421454868) (lf 811043) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 3557138469) (lf 208915598884972) (lf 3557138469) (lf 3557138469)) (node (lf 12148048020) (lf 3522881) (lf 12148048020) (lf 12148048020))) (node (node (lf 1812127763) (lf 1794259) (lf 1812127763) (lf 1812127763)) (node (lf 88521223397525) (lf 8389501035) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816082665643) (lf 2072769) (lf 102816082665643) (lf 102816082665643)) (node (lf 137451504222362) (lf 3490145) (lf 137451504222362) (lf 137451504222362))) (node (node (lf 46732801187861) (lf 6376087579) (lf 46732801187861) (lf 46732801187861)) (node (lf 10805829787) (lf 202317522370608) (lf 10805829787) (lf 10805829787)) (node (lf 12819243183) (lf 3244303) (lf 12819243183) (lf 12819243183)) (node (lf 106115691405487) (lf 3219847) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 117110136348821) (lf 139103053766869) (lf 117110136348821) (lf 117110136348821)) (node (lf 106113677910173) (lf 2056315) (lf 106113677910173) (lf 106113677910173)) (node (lf 106114751766673) (lf 3375413) (lf 106114751766673) (lf 106114751766673)) (node (lf 175926222913568) (lf 1245208) (lf 175926222913568) (lf 175926222913568))))) (node (node (node (node (lf 10872832132) (lf 14295867589) (lf 105564659515436) (lf 10872832132)) (node (lf 7822230220957683957892) (lf 1135028616763703500) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106113677861009) (lf 8523833435) (lf 106113677861009) (lf 106113677861009)) (node (lf 3557187603) (lf 3522869) (lf 3557187603) (lf 3557187603))) (node (node (lf 148437157003280) (lf 15906513101) (lf 2064508) (lf 148437157003280)) (node (lf 87971199107220) (lf 1612353544361918502) (lf 87971199107220) (lf 87971199107220)) (node (lf 385063) (lf 2089087) (lf 385063) (lf 385063)) (node (lf 12752183462) (lf 3162443) (lf 12752183462) (lf 12752183462))) (node (node (lf 945840594210685075) (lf 12544182333624451366932) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 121506840682637) (lf 139104127639725) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053937981860438178) (lf 3252619) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 69823350956091) (lf 3424615) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 99516339626131) (lf 8389369947) (lf 99516339626131) (lf 99516339626131)) (node (lf 14966579351) (lf 1007699) (lf 14966579351) (lf 14966579351)) (node (lf 8781505959783715651750) (lf 3408153) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 105015911309487) (lf 3473789) (lf 105015911309487) (lf 105015911309487)))) (node (node (node (lf 11074084997) (lf 13356277897) (lf 105565330604086) (lf 11074084997)) (node (lf 10268893331) (lf 1576329145188302878) (lf 10268893331) (lf 10268893331)) (node (lf 15235063971) (lf 16980599003) (lf 15235063971) (lf 15235063971)) (node (lf 169328347856932) (lf 3522871) (lf 169328347856932) (lf 169328347856932))) (node (node (lf 2214731785) (lf 663569) (lf 2214731785) (lf 2214731785)) (node (lf 1269787) (lf 7449960491) (lf 1269787) (lf 1269787)) (node (lf 12215238823) (lf 14093884496544902398014) (lf 12215238823) (lf 12215238823)) (node (lf 11585104751532957909034) (lf 3342667) (lf 11585104751532957909034) (lf 11585104751532957909034))) (node (node (lf 29139004465171) (lf 120960574849172) (lf 29139004465171) (lf 29139004465171)) (node (lf 990879889489035404) (lf 1040495) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1062946280693907596) (lf 3350935) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 69823350956079) (lf 3375473) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 99516339658901) (lf 8389369941) (lf 99516339658901) (lf 99516339658901)) (node (lf 2214830105) (lf 679987) (lf 2214830105) (lf 2214830105)) (node (lf 4362477615) (lf 3244315) (lf 4362477615) (lf 4362477615)) (node (lf 140200551866527) (lf 3383707) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 1677795333) (lf 1925325) (lf 139650191573046) (lf 1677795333)) (node (lf 12282224791) (lf 1585318752055590944) (lf 12282224791) (lf 12282224791)) (node (lf 1017906985415508131) (lf 16846119099) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 169328347742228) (lf 3408193) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 7674638256168252833928) (lf 1745107) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 120409073885339) (lf 15772442795) (lf 120409073885339) (lf 120409073885339)) (node (lf 1400875) (lf 17114587327) (lf 1400875) (lf 1400875)) (node (lf 104466155389082) (lf 3277151) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 46730922074117) (lf 14899789974) (lf 46730922074117) (lf 46730922074117)) (node (lf 2080595991) (lf 17047609578) (lf 2080595991) (lf 2080595991)) (node (lf 4228243495) (lf 3547567) (lf 4228243495) (lf 4228243495)) (node (lf 69823216705567) (lf 3252619) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 117110136316053) (lf 68725718556749) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362346521) (lf 1040503) (lf 4362346521) (lf 4362346521)) (node (lf 532529) (lf 3457321) (lf 532529) (lf 532529)) (node (lf 175926223028272) (lf 3506559) (lf 175926223028272) (lf 175926223028272)))) (node (node (node (lf 95117487743109) (lf 6241755205) (lf 139650862661696) (lf 95117487743109)) (node (lf 10330573015638421454856) (lf 15772442787) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 3557072901) (lf 208915598884956) (lf 3557072901) (lf 3557072901)) (node (lf 34638307581975) (lf 3178821) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 82814444134824463330082835) (lf 1728659) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 88521223397517) (lf 68726792478765) (lf 88521223397517) (lf 88521223397517)) (node (lf 129204361732267) (lf 17047716032) (lf 129204361732267) (lf 129204361732267)) (node (lf 1564735) (lf 3514795) (lf 1564735) (lf 1564735))) (node (node (lf 46732801122309) (lf 14967087323) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819112095) (lf 202317522141232) (lf 12819112095) (lf 12819112095)) (node (lf 11745452199) (lf 3326223) (lf 11745452199) (lf 11745452199)) (node (lf 106115691405471) (lf 3375485) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 117110136283269) (lf 121510733455517) (lf 117110136283269) (lf 117110136283269)) (node (lf 106113677910169) (lf 8523849851) (lf 106113677910169) (lf 106113677910169)) (node (lf 105564995960976) (lf 3391797) (lf 105564995960976) (lf 105564995960976)) (node (lf 12953575585) (lf 139648178307096) (lf 12953575585) (lf 12953575585))))))
set_option maxRecDepth 65536 in
private def p2076002 : Prog := (q (q (q (q (q (q (q (q (w 0x4a415282ed0341 0xdfe1f1837e8857 0xe02216c3050639 0xf8c1d8435186a2) (w 0xe761ab839c8763 0xd12217c1810321 0xd1e0008345868e 0xe22218c3d90731)) (q (w 0x10ce1ca838987de 0xf821e1c3ef0785 0x10d61cb83e187c6 0x10de07b81f9063e) (w 0xed221cc1830321 0xd441f2435586aa 0x9c1a7835e876b 0x6921afc3a5069f))) (q (q (w 0xe9617d82a505da 0x9421aac3550709 0xd5c1c34385846e 0xe2e1ec838a870f) (w 0xa24195443b87e6 0x10fe18882f4887b 0xe3a1f6c3ef07d9 0xf641e3438f86ae)) (q (w 0x1ae035819a878f 0xcac1e7c3ed079d 0xf841e8444185ba 0x110e11b825487a3) (w 0x7f21dec3bf0779 0xf741d44435886a 0xea6013821506b6 0xe5a1bcc3dd06f1)))) (q (q (q (w 0x18c0cd444586fe 0x112611c824a888f 0xe0a1b9c35706e5 0x37c015444b86a6) (w 0x77e0ef802a81bf 0xc7a226c2e7063d 0x11140cb444f860a 0x4840cc445183fa)) (q (w 0x115622281fc88a7 0xa620cac3550329 0x96c14b445784de 0x7ac0d4425b84ba) (w 0x7760ee81de84bb 0x6f20efc2370495 0x7bc01542978282 0x79c0dc41ef83da))) (q (q (w 0xb6e16782da83cf 0x6ea0f3c13d03cd 0x79c01580b303d2 0xbe40e981a283cf) (w 0xece1ec83b28347 0xcc222cc309035d 0xa42198c33305c2 0x10aa072c0e504c2)) (q (w 0x98617c81cd059e 0xc72199c3d907c9 0xf741a1442b85fe 0x11760c1818e88b7) (w 0xd061a083a70429 0xaa1d3c1cd03ed 0x1640cb445f806a 0x3dc21a831c88c3))))) (q (q (q (q (w 0xbec09481a0886b 0x119604981aa88c7 0xdaa218c43106d1 0x81c124436b877e) (w 0xd241d643bf85e6 0x1641234349842a 0x119e04981a8875b 0x272078c0f103f9)) (q (w 0x852234c25901ee 0xf641ba43ab8756 0xd4e1a9837686eb 0x11ae1cc838b08c5) (w 0x9a03bc0770335 0xd5c1b6435b86b6 0xda61ec836886af 0xdb60be817b0055))) (q (q (w 0x9121bbc44b06ed 0x112e0c983d985de 0x63a236c1810325 0xb9c122446f8302) (w 0x11ce137824488e3 0x6ac0d4816301bd 0x6960c081a481bf 0x27e04f843103f9)) (q (w 0xc7a10ac3af0429 0xd5412243af84ea 0xbec20b43558322 0x95c11e8290882f) (w 0xa24129423d84aa 0xccc18f44758112 0xe060c883338702 0x90e18f82e70485)))) (q (q (q (w 0xaa173c0930155 0xcca0f2c1e503c6 0x24c053433385fe 0x11e6047825288ef) (w 0xc7a23dc18108c5 0xb3c154447d85fe 0x1741c0447f8252 0xc540a181b88703)) (q (w 0x8a4115814e8903 0xf661ec81908457 0xdba04bc0970351 0xd160588001068a) (w 0x6e21b7c3150371 0xfbc1c844838282 0xd0e1a180008723 0x61c0c2811f068d))) (q (q (w 0x9e613c8380890b 0xd8e000845b06c5 0x20d1c1890345 0xd2c000434d869a) (w 0xd2e1ae80268003 0xfa013c359004d 0xf34158403f86c2 0xfe1f7803e8563)) (q (w 0xf4a1acc3d50791 0xf8c158435d87aa 0x9e1ed80268563 0xe8a1a1c3dd0685) (w 0xf5c1b2436187ae 0x61dc800086cb 0xd321b8c39306e1 0x2cc0db434d8726)))))) (q (q (q (q (q (w 0x5ec0be81dd0056 0x5f618981b882f7 0x61c1a341eb83d6 0x120410d4381830a) (w 0x5041b7821a8727 0xdb404881a88747 0x92a048c1db0406 0xbe40d042f385e6)) (q (w 0xf2619e841c8773 0xf3607b817703f5 0x6000837b0271 0x3dc0fd42af855e) (w 0xf4e11683a886f7 0xf321eac17703ed 0xf360c8837f072e 0xcb21ebc0590321))) (q (q (w 0x49416981a10876 0xb3c196412585f2 0x8d4045803e8343 0x6407a80a0807f) (w 0xa2c14683a88117 0x68617b81a087b7 0x8521eec39507da 0x7ea1f1c26504da)) (q (w 0xc240d043dd87ba 0x14001808287df 0x6ac0b1812c88b7 0x19c00344818352) (w 0x122607b81fc890f 0x122e0e781d10695 0x12361ca83ed0661 0x10e40e3844503f1)))) (q (q (q (w 0x6b604481ac891f 0xb72248c445031d 0xb3c22043cf879e 0x8cc13282448883) (w 0xb3c17b832a8467 0x124e0c183d684cb 0xfba24ac1bf0351 0x16424743ef838e)) (q (w 0x125e169832c891f 0x81224cc30903aa 0x8d41228247043e 0x9c1ad839f0686) (w 0x87e1b1808c804f 0x5ae0b581c303ed 0x70e0338079000d 0x91e00c80f30141))) (q (q (w 0x69a1b1c0890351 0x35c0d8449b8216 0x80c04b836c81af 0x5d407981fc893b) (w 0xd6c08d834281e7 0x7e406981b0893f 0x9bc21b40d3838a 0x10de12c8472838b)) (q (w 0x66c0098121090d 0x3d422b44878332 0x85222bc259045e 0x6c415680b106e2) (w 0xf60d8803d035e 0x63a058c3b5089d 0xeea156c31d076a 0xf4416e437186d2))))) (q (q (q (q (w 0xd641c643bb8856 0xd7c10643d18552 0x27423a829486bf 0xd7a1b5c36b077a) (w 0xd7e15282a3024e 0x10ae10683610755 0x51a23ac11f093d 0x101a0a3c15f0222)) (q (w 0x11142494407890e 0xd741cd444583f2 0x2a408080868737 0x3b40fc44878156) (w 0x10ec0d044938396 0x73423583a68877 0xd341d043a782ee 0x8bc1e9434d840a))) (q (q (w 0xf4e10482488743 0x92a183c3070655 0x44054427d84fa 0x25a008c075049a) (w 0x1d612b823d01d2 0x25e0d082e50545 0x94407380410131 0xba418d409984aa)) (q (w 0x58c07481f0847b 0x6a20f8c2530356 0x9460498257066e 0x95e0cb84850321) (w 0xb4e16982cd0751 0xcde15e83010639 0xc82235c2d105bd 0x12c0c844858586)))) (q (q (q (w 0xd6c1a583430702 0x63c02a83808687 0x98c125449f832e 0x3e40fe44a18092) (w 0x3e41d4417582ea 0x7dc0fe84930392 0x88c13383aa8927 0xc7a111c31f063a)) (q (w 0x1c405344a38606 0x6041d344a58206 0x68416783ce874f 0x92c12f8290879f) (w 0xe14221809901ce 0x9bc14a4099846e 0xc7a073c0f704b2 0x10da14ac1910942))) (q (q (w 0xf841d8826f089a 0xa3e1db828e886f 0xede18082bf0639 0x113608280fd0055) (w 0x128a027c04f0321 0x58c08b426b84d6 0x37422f416182c2 0xf8411e818e81bb)) (q (w 0xbfc1d7423d86fe 0x80c0b3844c875f 0x113618881ba82cf 0x19e00380670805) (w 0x117e17b81cf092d 0x90e1d883e10485 0x19e201807900cd 0x69a03cc28b0855))))))) (q (q (q (q (q (q (w 0xddc0c7442b83b6 0x125e0bb813286ef 0xfa088c1110259 0x5b4235403f8316) (w 0x110617b84408317 0xd1a01fc04d007d 0xc82026c11f0236 0x734209446b84e6)) (q (w 0x8fc23c44a18852 0xad615a836e88f3 0x112a1b7c3150379 0x7840be44a38762) (w 0x2dc18b829682fb 0x16e02d838083c3 0x92214bc1d30771 0x1072103c2070502))) (q (q (w 0x9262058413074e 0x86c14f831505e9 0x86a1d3c1e1040e 0xae2163c2c9058e) (w 0x7cc0b081650296 0xdbc18a80e303ce 0x86c0ee81ef053e 0x5040f080250042)) (q (w 0x59611b83a68297 0x102c0fb823d072d 0x60420941e7884e 0x5dc0f341ef831e) (w 0x10a417f81a083cf 0x7ce1ea839507da 0xbfc1e781770839 0x8f40f9841e847b)))) (q (q (q (w 0x940a583a2847b 0xcd416c414b83c2 0x784142821b0572 0x5440dc815d021e) (w 0x5040a5814f0622 0xcd62138311064a 0x78419a82c7084d 0xe1c1d9844a858f)) (q (w 0x96418d83eb07ca 0x5fa19ac05904de 0x5fe0a6811702b6 0x4840f3826f0841) (w 0x6fc18c81650232 0x78416382bb0746 0x7ac0fa823c83cf 0x79c08b8161025e))) (q (q (w 0x5041d181bf053e 0xb1c0f0821b0576 0x11ec17f843a822f 0x102c2098429025f) (w 0x6fc163817d03b6 0x10740f081410746 0x5ec20e4117822e 0x45a0b0c119029a)) (q (w 0xdfc0f7411788a6 0x107420583d5072e 0x5ec0ae82d903d6 0x53c15c81190242) (w 0xc540df811702a2 0x52c10d83a3053e 0x125a08bc1e10282 0x104c094818106ee))))) (q (q (q (q (w 0x11ea0aec41d0816 0x6e40df83d50866 0x102c20984290626 0x52c0ae81610492) (w 0x59a0aec4530282 0x52c0bd814d0216 0x7404241618282 0x7740828037019e)) (q (w 0x89c09082d702c2 0x5f40a7814d0456 0x52c002815d02f6 0x85c0b280030282) (w 0x76c0b0415d822e 0x5840f9841c82c3 0x45c10b82c705ae 0x59e0a0815d03d6))) (q (q (w 0x59c0df849b0299 0x5ee0a0814b02ba 0x5f6210805907f9 0x37606e815b034d) (w 0x55c1d482690841 0x4cc18f8337005e 0xd441a983e5026a 0x11440cb80d50706)) (q (w 0x6fc06e80cf0092 0xbe0b4841d0816 0xd406784670109 0x4640a8817f0452) (w 0x6fc24182f1000a 0x85c16b816102ce 0x7ac08b817b02ca 0x504001814b02ba)))) (q (q (q (w 0x8a424d8150806b 0x8740b28035005e 0x6fc24182fd036e 0xb5c0b0817b02ce) (w 0x7ac0a58117042e 0x114c163814102ba 0xd60c48296805f 0xb7a042c0f9069d)) (q (w 0x12c02640d58736 0xb0c1dd40dd8446 0x2b207cc2cf02e2 0x11ea08bc06d0036) (w 0x16c0cb41338876 0xb0413d832080b7 0x4e609c81b2826b 0x11aa0a5c2c10641))) (q (q (w 0x3540fd41578582 0x56e188832481ab 0xb8c0aec49103f9 0x5960ff81a882c3) (w 0xf5a0b3c333031d 0x164234416988aa 0x396072825282f7 0x5a6211817702d1)) (q (w 0xdfc1f080dd0321 0x12240b082bd072e 0x3dc0b48177086a 0xa5206ec2e105c6) (w 0xb84171837f07c2 0x5a617d841282c3 0x12220bfc2fb0829 0xbdc214418982e6)))))) (q (q (q (q (q (w 0x65c19c8426832f 0x79e0bb848883c3 0x37411b8161072e 0x65c19d841d0632) (w 0x8dc10340dd83c2 0x78617b83fe82c3 0xff20f5c2f7082d 0x7401541ef81ba)) (q (w 0xe6424a81f8803b 0x124075819106a2 0x94410880a90156 0x10740f7809305c6) (w 0x7da0b4c169032e 0x2aa0b7c1c902de 0x24c03a821102ca 0xcec0f081eb0676))) (q (q (w 0xaa06ec16901ba 0x11a07fc10701fe 0x11e11f809501ca 0x63a01ec0d70079) (w 0x44202dc04d00b6 0xec41ec40d782be 0xca415240e586fe 0xb541ed410785ca)) (q (w 0x292088c32d08be 0x97c107829101c2 0x8dc129824b049a 0x37a052c0930886) (w 0x24c05480a70062 0x740cc84868063 0x4ac08581e90056 0x6ac0d480050006)))) (q (q (q (w 0x10fa054c0930902 0x8dc0d580070226 0x7c40d440e18126 0x13a089c093046e) (w 0x1d2027c05b030e 0x5dc1ee405b8126 0xc240e380ab01d6 0x2a402d84190422)) (q (w 0x384089405b8126 0x8dc052801100ca 0x107419f805b0126 0x16e0b584748023) (w 0x212008c0110851 0x8d41aa406581da 0x46008841280eb 0x982042c3a105bd))) (q (q (w 0xfe41fa838f06b2 0x440e682cf0662 0xf1c1f981a0814b 0x734231826105d2) (w 0x4a408381a08153 0xe2c1f9838d06b2 0x29400881cd0152 0xb3c24681fa8023)) (q (w 0x43400340a582ee 0xd7c17281108153 0x8bc11683c307da 0xa340fd80d5072a) (w 0x2e2055c2cf02ee 0x4420e40b981c6 0x6e405c81bc8023 0x1d602880748173))))) (q (q (q (q (w 0x25a06ac23904f9 0x25e16783c307da 0xd32008c0110851 0x6140c383ad0012) (w 0xe040c7400985de 0x2340c3807481c3 0x9e08d802680eb 0xc92046c37f0945)) (q (w 0xff2071c2850592 0x3410f40eb8022 0xeb42308469051a 0xdfc1d88369065e) (w 0x6040c2818707da 0xe5c1cc82e905de 0x1640fc83cd072a 0x3b607580f704b2))) (q (q (w 0xc9416982bb0561 0x9b41f182e905da 0xdfc046819304c6 0x9a083c3b10466) (w 0x41c12c8059023e 0x1641a781b9026e 0x106418883b104b2 0xe4a083c0f7091e)) (q (w 0xc4407181bb016e 0x73c0e8810681c7 0x51c0d34107837e 0x4461318325056a) (w 0xadc23481470359 0x8c41e082f506ae 0x3dc12c82450532 0x16420281b90222)))) (q (q (q (w 0xac2088c3b10622 0x38c0884113859a 0x6fc0e68107045e 0x3dc247841901da) (w 0x6a4202410781d6 0x4ae0d484008223 0xe641b480090141 0x41c1eb826d0312)) (q (w 0x1641bf83b101ca 0x2607580f704b2 0x11a404480e30221 0x241cb83670312) (w 0x3dc247841900b2 0x3b40e681bf01d6 0xe0408983aa8013 0xeb415d8137001a))) (q (q (w 0xbb417783250372 0x8cc131826d05d2 0xec407283d708c2 0xc4412c805906fe) (w 0x4ac1388074801b 0x11a4245808906ca 0x341cb836702ea 0x106412c80590012)) (q (w 0x6fc07580f7091e 0x2607681d1039a 0x1082006c3630139 0xfb41f740098012) (w 0x2ac0524075872a 0x2419f409d81ee 0x5e00b80a08013 0x1a004c0090839)))))))) (q (q (q (q (q (q (q (w 0x664020810b0026 0x2860d481a70336 0x2a2004c0090815 0x10c0cc80138026) (w 0xc440dc844d0336 0x2740df81c70832 0x2619f80eb0012 0x2200bc057002d)) (q (w 0x2619381f50482 0x27619381f5067d 0xf5a052c269063d 0x61c0c840a98302) (w 0xbdc04b40ab80a2 0x38e0ec8124812f 0xa82004c2f70011 0x42072c2b7022a))) (q (q (w 0xff419381f505ee 0x5600a800681d7 0x92c1e98069000d 0x134025825681db) (w 0xa741a34107893e 0xafc10a4111854e 0x4961338113858a 0x6e2004c0090841)) (q (w 0x1064188843f01ca 0x86a072c1bf038e 0xc341878323077e 0x1c11b810f05ea) (w 0x6640cd806b00fe 0x11a03fc09d0012 0xadc05c81bd0086 0x35405c40438432)))) (q (q (q (w 0x1400181150102 0xe18880430542 0x3b4159802f0595 0xc141816102b6) (w 0xdea001c237087e 0xc20c817700ea 0x26c19380e500fe 0x3ac04e8009046e)) (q (w 0xdec04b83948007 0x82c19384a102ee 0x2419380030132 0x1062001c0eb0136) (w 0xc0c0524009805e 0x11e13b814a8087 0x67c09881190339 0xc04110834880eb))) (q (q (w 0x10c18f83210486 0x10c4079407f87c2 0x12421b4081848e 0x1d204bc3970336) (w 0xdd4040809f0092 0x6600c81fd0732 0x97203ac39d03cd 0x1d41e040818112)) (q (w 0x10c147407581ce 0x7f41cb83e100fe 0xc03a80db02ee 0x1d6137825901ee) (w 0x1fe18583130835 0x83409480170221 0x5fc1e1803f06d2 0xd2c1ca839906c2))))) (q (q (q (q (w 0x2bc0bb80190912 0x72c0e481bf0376 0x1fc03a80f7082a 0x4a00bc33900ea) (w 0x6a40cd8199012a 0x1d403f81bf0372 0x1032009c419002e 0x96400980750672)) (q (w 0x6fc05084148027 0x1d420680130382 0x5dc0fe40138672 0xd441cc81e6802f) (w 0xfe00980198152 0x105402c81bf0019 0xe6400b400d80ea 0x4c07b800d06d2))) (q (q (w 0x812006c03f04b2 0x2040bd4013873e 0x10a419c800c802f 0x25c0fc400d8006) (w 0xfe213800d01ee 0x15c11083410025 0xf8421b82430642 0x7e41808303072e)) (q (w 0x3dc12c826f038a 0xda400b4013801a 0x7e422283990832 0x103407b8019082a) (w 0xce4006803f0026 0x340018428801b 0xeac1818222801b 0x113c1da84388027)))) (q (q (q (w 0x4607f8010802f 0xe9200cc18104f1 0xf0c1c482cf0252 0x6bc0aa832c807f) (w 0x341ff405783aa 0x6e203ac003084a 0x364197407f828a 0xea2040c1d70362)) (q (w 0x97204ac17902da 0x49c15440978126 0x424157409985a2 0xd422c832d0072) (w 0x15c00581d30346 0xd613a84848017 0xe618f81250639 0x16a01bc00f006d))) (q (q (w 0x5dc078405b82ea 0x27e137844e813b 0x10ba050c1db0371 0xbc05c40a580a6) (w 0xa8a017c0050282 0xfb400540a98416 0x59c1ef83890722 0xc1406e844f002e)) (q (w 0x17c070400b8306 0x10b2026c257009a 0xa4008405f8576 0xa618480808023) (w 0x4b202bc30900ad 0x43400a40818216 0x2e6089846a802b 0xb9c049801101bd)))))) (q (q (q (q (q (w 0x35606e81a48023 0xcd4174819508e1 0x16612c826f00b2 0x36608f805508d9) (w 0x440b180e90039 0x8dc129846708ca 0x4a406a401d8126 0x22c1b8845681ab)) (q (w 0x8ec00a81b88117 0x5612582f3049e 0x9ac02783370755 0xc5403f404f826a) (w 0x36e145830680ff 0x124a06fc26f0635 0xedc01c83030172 0x2e600683fc8073))) (q (q (w 0xab2058c0b108b9 0x9cc01e40e18586 0x74c227842d0346 0xe441c4818105fe) (w 0xf61a883e506fa 0x39621480030839 0x21615e80950109 0xa6c1ed80790131)) (q (w 0x8bc116828d06be 0x114c2044079859e 0x13e1f0804e812b 0x102204cc14d0811) (w 0x23c05340e7827a 0x1022074c10300c2 0x48c20440098012 0x3b6090840881d7)))) (q (q (q (w 0x1022079c1530811 0x53c2044025804a 0x3fe0a8840881ef 0x1022084c1410811) (w 0x50c20440238046 0x4360a484088217 0x1022087c13b0811 0x7c2044111827e)) (q (w 0x860108408803f 0x1022048c0910811 0xdb420441138456 0x47e24e8408822b) (w 0x1072017c02f0811 0x1ac00340b98172 0x1ae0cc80eb01da 0x70a076c0b90841))) (q (q (w 0x66c0358083012a 0xfdc21e40838136 0xbe41b58253059e 0x19c21480ef05fe) (w 0x10400280490676 0x9bc12c819b008a 0x109a002c09b0172 0x1405c8045867a)) (q (w 0x1603584210136 0x1404180eb0331 0xff42238006800b 0x140cc809501d6) (w 0x18c04a8006800b 0xfea031c19b00e6 0x19e2078411001a 0xff4035800d0841))))) (q (q (q (q (w 0x36031833b083a 0x6a40d581e30101 0x66407580070082 0x1420980950336) (w 0x6ac0b1808080e7 0x3ac00380410352 0x19c203819908b6 0x18c006807500e6)) (q (w 0x160cd806b000a 0xe741c3805b08b9 0x27c00b83eb00a2 0x19401c400d84de) (w 0xcdc02683aa8073 0x1060558043008e 0x272021c37f009d 0x102023c043072e))) (q (q (w 0x55c009404187c2 0xdfc1f08107066e 0x4e0bb8489072e 0x1360c1830501c1) (w 0xb7a027c0710805 0xf9c1e1835d00f2 0x14616782f707be 0x35420180890949)) (q (w 0xfe41f8838f0086 0x82c1e880d48087 0xa2412983850112 0x8dc17f80430656) (w 0x10e09482cf05ee 0x104c02180770815 0xcfc21482f7003a 0x39200ec4210632)))) (q (q (q (w 0x21200ec01d008a 0x2a2021c18b0582 0x8c41758255059e 0x18e053804908e6) (w 0x11f2032c2ff04c9 0x24c209803f07be 0xcf421380a70112 0xb0c004403f8206)) (q (w 0x2613780df089e 0xb3c06d804305b5 0xa3405180630526 0xb9c21784128087) (w 0xecc1ae80650086 0xf9c1e183ed070e 0x241ef83eb07ca 0x45c003803f0092))) (q (q (w 0xbfc06e80e90206 0x2619e842704de 0x7400880190825 0xcf421382ff01ba) (w 0x104a008c4030852 0x6c043842f0062 0x19414484790022 0xf7c1f583ed070e)) (q (w 0x24201805d075e 0x9040c6833d084e 0x1102004c429003a 0xbfc16180df00a2) (w 0x14022801182e2 0x10a400e80090816 0x6619d800981ca 0x100a00dc3390851))))))) (q (q (q (q (q (q (w 0x9fc201401d80fa 0xbfc08e80e08063 0x10e0658402807f 0x1062022c0cf0805) (w 0xc00d405180b6 0x16c009842680b7 0x1061bf80408027 0x6040b9803902b9)) (q (w 0xd441cc816f07ca 0x25c004403988de 0x17617b847e8013 0x10a2031c3130851) (w 0x7b421440658676 0x1ae05a840280cf 0x100a038c0bf0805 0x30c20140738166))) (q (q (w 0x1de060840280eb 0x100a03cc0b70805 0x94201407d8502 0x1be0378402804b) (w 0x100a034c0690805 0x40c201406180c2 0x20e08084028103 0x100a042c1050805)) (q (w 0x2f42014087818a 0x1ee03d84028113 0x100a036c06d0805 0x31c20140238046) (w 0x8601084028127 0x100a04ac0fd0805 0x334201409781f6 0x27606484028137)))) (q (q (q (w 0x42401780790379 0x2a601884488147 0xd0a055c0210135 0x15e06e80570052) (w 0x3ca059c0e70371 0x7c1148225006e 0x1bc00e80ec803f 0x18c03380b2806f)) (q (w 0x7d401b819a80cf 0xfac1ce80f0806f 0x6c0b98427006a 0x6e0028003006e) (w 0xb3c03240378792 0xd41f3835d05ba 0x5c4161801b083a 0xd601b8427000a))) (q (q (w 0xdc21380110009 0x6c20e842100ca 0x1400e819a800b 0x8c0034005806a) (w 0x1f401280448023 0xcf402d841c8037 0xf540208396803b 0x1ec01780068047)) (q (w 0x2ac022807900d6 0x1ac008402f8042 0x2aa008c043008a 0xbe0ee802f036a) (w 0xd6034807b000d 0x19420e40378022 0xaec08c80588083 0x16e084800680b3))))) (q (q (q (q (w 0x104c00e812f084d 0x1420580810122 0x184003406f837e 0x43404e806180da) (w 0x45403981b70212 0x1b603780810406 0x2c02484770825 0x109c002840b002e)) (q (w 0x2040368419003a 0x74213842104de 0x102c09784128017 0x76c00e8427000a) (w 0x7c02d406d837e 0x1e403582870226 0x7e0108045013a 0xec404680d9004d))) (q (q (w 0x861e583c5070e 0x172013c2590115 0xd2c1b0820d0042 0x45406880e3004e) (w 0x9bc20981810406 0x5f400e842705fe 0xff412c80050816 0x47c03684210016)) (q (w 0x16407b402180da 0x39c0db80710132 0x80404280950056 0x5c20c802103fe) (w 0x102c00583fd02fa 0x1084137841d000a 0x2e00e84270082 0x4ca010c0670055)))) (q (q (q (w 0xbfc002840b037e 0x9e00e84270082 0x86c08c81110131 0xc403e80930162) (w 0x109c002840b04c6 0x80a022c00b003a 0x6dc02cc073022a 0xc410d810b004e)) (q (w 0x9e20e800b0036 0x10c03f80790435 0x6c0138037005e 0x162013c00b083a) (w 0x9403e809b005e 0x28c18b83150436 0x9a012c00b083a 0x42c0508413006a))) (q (q (w 0xc403e821b062a 0x2c20e8025006e 0x22400a8098804b 0x39c0db807700e2) (w 0x80404280950056 0x2c20e802503fe 0x6cc12d8344802b 0x15c000822f01ea)) (q (w 0xef401484990236 0xaac1c883ed070e 0xfac1f4804b00aa 0x5c058821b07be) (w 0x3741318031089e 0x10640c1804105fe 0x109c002840b002a 0x107400c83fd003a)))))) (q (q (q (q (q (w 0x2c00d81df0016 0xb40f2811e8003 0x126419b84130752 0xfb41f2803d0052) (w 0xd4413982670722 0x12421c801706fa 0x10420e80dd0002 0x102c00a84190306)) (q (w 0x600e8427000a 0x80400a80450831 0x404280950056 0x17c07b401b883a) (w 0x1c1a8810f07ca 0x1a403d80870872 0x109c002840b0092 0x5420c800b003a))) (q (q (w 0x21404a802b0402 0x6c0ef841d0002 0x6fc01140018016 0x14205801d084e) (w 0x2b2005c0010842 0x44a00ac01f0066 0x1cc143802b01ce 0x3c056401b80f2)) (q (w 0x6c015815901fe 0x8a403a8073002a 0x18c0dd8079050e 0x440dd806b000e) (w 0x4c1fe801d0016 0x28c00080050816 0x18c051806100c6 0x102c000801307fa)))) (q (q (q (w 0x34c006400b800a 0xf7c1f58391073a 0x60c182800d813e 0x109c210800b0832) (w 0x142058001003a 0x93410480068017 0x28c0538237011e 0xff4005804f00c6)) (q (w 0x1420580010026 0xec1bc8138800f 0x1440b5811b06b6 0xe441ce80d302ea) (w 0x86c1ef83eb0556 0x1f422780170162 0x102c0c1800104c6 0x109c20c8305000a))) (q (q (w 0x84c127400f803a 0x2a400380ad001e 0x4c1fe800b009e 0x1e002840b0002) (w 0x1c04180970041 0x102c000801307fa 0x340004007800a 0xc14002840b0306)) (q (w 0x7421380070832 0x2a400781de8017 0x1c0058421009e 0x102c000801307fa) (w 0x60008003000a 0x109c000811d0071 0x1074002840b003a 0x102001c4130032))))) (q (q (q (w 0x102c00183fd0026 0xfc2134003800a 0x142058181003a 0xe00184130002) (w 0x109c02680090831 0x408e8003003a 0x14205801307fa 0x7421380f90082)) (q (w 0x11c20e40018002 0x102c00e84270002 0x1e0328003800a 0x6da004c0190005) (w 0x10640ed842b01ae 0x2ec00b8413015e 0xff40778053014a 0xe1c00182750012))) (w 0x1c1d783eb06e6 0x7421380050816 0x2 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076002 : (runProg 5 (evenMask 217) (s2076002,get4 s2076002 0) p2076002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h28 h30 h48 h50 h56 h58 h64 h89 h92 h94 h100 h107 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u124 (R u107 (R u100 Z2257 100) 107) 124)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u124 (R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123) 124)
  have u116 := (R u124 (R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u100 Z2681 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2687 100) 116) 124)
  have u84 := (R u124 (R u116 (R u100 Z2693 100) 116) 124)
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u20 := (R (R (R Z3993 u50 50) u84 84) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u51 := (R (R (R Z4153 u50 50) u114 114) u115 115)
  have good : Claims4 f s2076002 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u128 Z1652 128),Z3963,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z487,Z2373,Z487,Z487⟩,⟨Z795,(R u57 Z3110 57),Z795,Z795⟩,⟨(R u57 Z1239 57),Z3566,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z287,(R u37 Z1911 37),(R (R Z4134 u50 50) u114 114),Z287⟩,⟨(R Z572 u28 28),(R (R (R Z2537 u97 97) u114 114) u115 115),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z895,(R (R (R Z3184 u30 30) u58 58) u64 64),Z895,Z895⟩,⟨(R Z1363 u28 28),Z3641,(R Z1363 u28 28),(R Z1363 u28 28)⟩⟩,⟨⟨(R u65 Z415 65),Z2117,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z682,(R u56 Z2767 56),Z682,Z682⟩,⟨Z1054,Z3318,Z1054,Z1054⟩,⟨Z1554,Z3764,Z1554,Z1554⟩⟩,⟨⟨Z467,(R u101 Z2317 101),Z467,Z467⟩,⟨(R u71 Z740 71),(R u57 Z2919 57),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z1169 71),Z3401,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1583,Z3874,Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u100 Z1753 100),(R (R Z4011 u50 50) u114 114),(R u1 Z39 1)⟩,⟨Z493,Z2382,Z493,Z493⟩,⟨(R u1 Z814 1),(R u57 Z3118 57),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z1248 57),Z3572,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1939 101),(R (R Z4157 u50 50) u114 114),(R u71 Z321 71)⟩,⟨(R (R Z596 u92 92) u108 108),(R (R u51 Z2619 51) u52 52),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u51 (R u20 Z926 20) 51),Z3225,(R u51 (R u20 Z926 20) 51),(R u51 (R u20 Z926 20) 51)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3663,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z440,(R (R Z2164 u108 108) u122 122),Z440,Z440⟩,⟨(R Z699 u94 94),Z2799,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1105,Z3324,Z1105,Z1105⟩,⟨Z1558,Z3789,Z1558,Z1558⟩⟩,⟨⟨Z473,Z2335,Z473,Z473⟩,⟨(R u71 Z751 71),(R u57 Z2925 57),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1182,Z3434,Z1182,Z1182⟩,⟨Z1591,Z3878,Z1591,Z1591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u116 (R u100 Z1854 100) 116),Z4041,(R u65 Z65 65)⟩,⟨Z525,(R (R Z2432 u103 103) u112 112),Z525,Z525⟩,⟨(R u65 Z849 65),(R u121 Z3138 121),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3589,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),Z2064,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z621 u5 5),Z2722,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R u20 Z991 20) u28 28),(R Z3235 u64 64),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R Z1470 u30 30),Z3708,(R Z1470 u30 30),(R Z1470 u30 30)⟩⟩,⟨⟨Z450,(R (R (R u107 Z2217 107) u108 108) u123 123),Z450,Z450⟩,⟨Z705,(R u56 (R u51 Z2813 51) 56),Z705,Z705⟩,⟨(R Z1127 u94 94),Z3333,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1563,Z3827,Z1563,Z1563⟩⟩,⟨⟨Z479,(R u48 Z2342 48),Z479,Z479⟩,⟨(R u48 Z774 48),(R u121 Z2939 121),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z3449,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z1603,Z3882,Z1603,Z1603⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R u101 Z1901 101),(R (R Z4059 u50 50) u114 114),(R u20 Z158 20)⟩,⟨(R Z540 u67 67),(R (R u48 Z2461 48) u64 64),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z864,Z3158,Z864,Z864⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z3616,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R u121 Z2096 121),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z647 u69 69),Z2748,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1046 u5 5),(R u128 (R u124 Z3291 124) 128),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R Z1495 u89 89) u94 94),Z3756,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩⟩,⟨⟨Z456,(R u48 Z2236 48),Z456,Z456⟩,⟨(R u7 Z720 7),(R (R (R Z2857 u103 103) u115 115) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z1158 71),Z3382,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1571,Z3861,Z1571,Z1571⟩⟩,⟨⟨Z483,Z2348,Z483,Z483⟩,⟨(R u48 Z778 48),(R u57 Z3012 57),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z3519,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3886,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1653 u92 92) u94 94),(R (R Z3974 u50 50) u114 114),(R u65 Z22 65)⟩,⟨Z488,Z2374,Z488,Z488⟩,⟨Z796,(R u57 Z3111 57),Z796,Z796⟩,⟨(R u57 Z1242 57),Z3568,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z290,(R u37 Z1913 37),Z4138,Z290⟩,⟨Z574,(R (R u51 Z2615 51) u52 52),Z574,Z574⟩,⟨Z907,(R u128 Z3187 128),Z907,Z907⟩,⟨(R Z1364 u28 28),Z3645,(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨(R u65 Z418 65),(R Z2138 u58 58),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z687,(R u56 Z2768 56),Z687,Z687⟩,⟨Z1058,Z3319,Z1058,Z1058⟩,⟨Z1555,Z3784,Z1555,Z1555⟩⟩,⟨⟨Z469,Z2329,Z469,Z469⟩,⟨(R u71 Z745 71),(R u57 Z2922 57),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z1172 71),Z3424,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1584,Z3875,Z1584,Z1584⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1765,(R (R Z4028 u50 50) u114 114),(R u1 Z43 1)⟩,⟨Z496,(R u48 Z2385 48),Z496,Z496⟩,⟨(R u65 Z840 65),(R u121 Z3132 121),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z1251 57),Z3575,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z1940 101),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R Z597 u92 92) u108 108),Z2700,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z954,(R Z3232 u64 64),Z954,Z954⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z3665,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z443,(R (R Z2166 u108 108) u122 122),Z443,Z443⟩,⟨(R Z701 u94 94),(R (R Z2802 u114 114) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1121,Z3325,Z1121,Z1121⟩,⟨Z1559,Z3792,Z1559,Z1559⟩⟩,⟨⟨Z476,Z2339,Z476,Z476⟩,⟨Z758,(R u57 Z2926 57),Z758,Z758⟩,⟨(R u20 Z1187 20),Z3437,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1592,Z3879,Z1592,Z1592⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u116 (R u100 Z1860 100) 116),(R (R Z4044 u50 50) u114 114),(R u65 Z69 65)⟩,⟨(R u107 Z529 107),(R u48 Z2440 48),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u65 Z853 65),(R u121 Z3144 121),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3613,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),(R u57 Z2070 57),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z628,(R u101 Z2732 101),Z628,Z628⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z3236 u64 64),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1472 u30 30),Z3710,(R Z1472 u30 30),(R Z1472 u30 30)⟩⟩,⟨⟨Z452,(R (R (R u107 Z2219 107) u108 108) u123 123),Z452,Z452⟩,⟨(R u7 Z707 7),(R u56 Z2815 56),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1128 u94 94),Z3335,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1566,Z3829,Z1566,Z1566⟩⟩,⟨⟨Z480,(R u48 Z2343 48),Z480,Z480⟩,⟨Z775,(R u121 Z2940 121),Z775,Z775⟩,⟨(R u56 Z1197 56),Z3458,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1604,Z3883,Z1604,Z1604⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4063,(R u100 Z182 100)⟩,⟨Z546,(R u57 (R u51 Z2499 51) 57),Z546,Z546⟩,⟨(R u20 Z866 20),(R (R Z3179 u58 58) u64 64),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z3617,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R u121 Z2100 121),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z675 u30 30),Z2753,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1050,(R u128 (R u124 Z3297 124) 128),Z1050,Z1050⟩,⟨(R (R Z1496 u89 89) u94 94),Z3760,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩⟩,⟨⟨Z457,(R u37 Z2285 37),Z457,Z457⟩,⟨(R u7 Z725 7),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z1161 71),Z3384,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1580,Z3866,Z1580,Z1580⟩⟩,⟨⟨Z484,Z2349,Z484,Z484⟩,⟨Z785,(R u57 (R u51 Z3014 51) 57),Z785,Z785⟩,⟨Z1210,Z3524,Z1210,Z1210⟩,⟨(R (R Z1631 u28 28) u64 64),Z3943,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z1735 u33 33) u36 36) u50 50),Z4000,(R u65 Z31 65)⟩,⟨Z490,Z2375,Z490,Z490⟩,⟨Z798,(R u57 Z3112 57),Z798,Z798⟩,⟨(R u57 Z1244 57),Z3569,(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩,⟨⟨Z293,(R u101 Z1933 101),Z4139,Z293⟩,⟨(R Z594 u108 108),(R (R u51 Z2616 51) u52 52),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u20 Z922 20),(R (R Z3209 u94 94) u122 122),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1365 u28 28),Z3651,(R Z1365 u28 28),(R Z1365 u28 28)⟩⟩,⟨⟨(R u65 Z422 65),(R Z2140 u58 58),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z689,Z2773,Z689,Z689⟩,⟨Z1067,Z3321,Z1067,Z1067⟩,⟨Z1556,Z3786,Z1556,Z1556⟩⟩,⟨⟨Z470,(R u48 Z2330 48),Z470,Z470⟩,⟨(R u71 Z746 71),(R u57 Z2923 57),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z1175 71),Z3425,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1585,Z3876,Z1585,Z1585⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),Z4032,(R u1 Z45 1)⟩,⟨(R (R Z519 u3 3) u43 43),(R u48 Z2392 48),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u65 Z843 65),(R u121 Z3136 121),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1288,Z3577,Z1288,Z1288⟩⟩,⟨⟨Z334,(R u56 (R u48 Z2025 48) 56),Z334,Z334⟩,⟨(R (R Z598 u92 92) u108 108),(R u37 Z2710 37),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R (R (R Z966 u67 67) u84 84) u115 115),(R Z3233 u64 64),(R (R (R Z966 u67 67) u84 84) u115 115),(R (R (R Z966 u67 67) u84 84) u115 115)⟩,⟨(R (R Z1393 u89 89) u123 123),Z3666,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z444,(R (R Z2167 u108 108) u122 122),Z444,Z444⟩,⟨(R Z702 u94 94),(R u56 Z2808 56),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1123 u94 94),Z3327,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1560,Z3803,Z1560,Z1560⟩⟩,⟨⟨Z477,(R u48 Z2340 48),Z477,Z477⟩,⟨(R u48 Z768 48),(R u57 Z2927 57),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z3439,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z1594,Z3880,Z1594,Z1594⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z4048,(R u65 Z71 65)⟩,⟨(R u107 Z535 107),(R (R u48 Z2458 48) u64 64),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z856 65),(R u121 Z3149 121),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z3614,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),(R u57 Z2074 57),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z631,(R u101 Z2736 101),Z631,Z631⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R u128 Z3246 128),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1489,Z3713,Z1489,Z1489⟩⟩,⟨⟨Z454,(R (R (R u107 Z2220 107) u108 108) u123 123),Z454,Z454⟩,⟨(R u7 Z713 7),(R u51 Z2817 51),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1145 7),Z3337,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1568,Z3830,Z1568,Z1568⟩⟩,⟨⟨Z481,(R u48 Z2345 48),Z481,Z481⟩,⟨(R u48 Z776 48),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u20 Z1199 20),Z3510,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1606,Z3884,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z1905,(R (R Z4073 u50 50) u114 114),(R u100 Z185 100)⟩,⟨(R Z569 u28 28),(R u57 (R u51 Z2503 51) 57),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u20 Z875 20),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3619,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R u121 (R u107 Z2102 107) 121),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z679,(R u56 Z2755 56),Z679,Z679⟩,⟨Z1051,(R u128 (R u124 Z3303 124) 128),Z1051,Z1051⟩,⟨(R (R Z1498 u89 89) u94 94),Z3762,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩⟩,⟨⟨Z459,(R u37 Z2291 37),Z459,Z459⟩,⟨(R u71 Z733 71),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z1163 71),Z3385,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1581,Z3868,Z1581,Z1581⟩⟩,⟨⟨Z485,Z2361,Z485,Z485⟩,⟨Z787,Z3105,Z787,Z787⟩,⟨Z1222,Z3563,Z1222,Z1222⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z3954 u50 50) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u100 Z1749 100),Z4002,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z491,(R Z2376 u112 112),Z491,Z491⟩,⟨Z801,(R u57 Z3117 57),Z801,Z801⟩,⟨(R u57 Z1245 57),Z3570,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u101 Z1934 101),(R (R Z4156 u50 50) u114 114),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R Z595 u92 92) u108 108),(R (R u51 Z2618 51) u52 52),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u51 (R u20 Z924 20) 51),Z3211,(R u51 (R u20 Z924 20) 51),(R u51 (R u20 Z924 20) 51)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3661,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R Z436 u89 89),(R Z2141 u58 58),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z693,Z2788,Z693,Z693⟩,⟨(R Z1072 u69 69),Z3322,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1557,Z3787,Z1557,Z1557⟩⟩,⟨⟨Z472,(R u48 Z2332 48),Z472,Z472⟩,⟨(R u71 Z749 71),(R u57 Z2924 57),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1177,Z3433,Z1177,Z1177⟩,⟨Z1590,Z3877,Z1590,Z1590⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u100 Z1848 100),Z4035,(R u65 Z64 65)⟩,⟨(R u107 Z523 107),(R (R Z2408 u39 39) u43 43),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u65 Z847 65),(R u121 Z3137 121),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3579,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),(R u56 (R u48 Z2031 48) 56),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z599,(R u37 Z2716 37),Z599,Z599⟩,⟨(R (R (R Z968 u67 67) u84 84) u115 115),(R Z3234 u64 64),(R (R (R Z968 u67 67) u84 84) u115 115),(R (R (R Z968 u67 67) u84 84) u115 115)⟩,⟨(R Z1469 u30 30),Z3670,(R Z1469 u30 30),(R Z1469 u30 30)⟩⟩,⟨⟨Z446,(R (R Z2169 u108 108) u122 122),Z446,Z446⟩,⟨(R Z704 u94 94),(R u56 (R u51 Z2811 51) 56),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1126 u94 94),Z3328,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1562,Z3826,Z1562,Z1562⟩⟩,⟨⟨Z478,(R u48 Z2341 48),Z478,Z478⟩,⟨(R u48 Z771 48),(R u57 Z2928 57),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u56 Z1191 56),Z3445,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1595,Z3881,Z1595,Z1595⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R u101 Z1892 101),Z4049,(R u20 Z155 20)⟩,⟨(R u107 Z538 107),(R (R u48 Z2459 48) u64 64),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z859 u89 89),(R u121 Z3150 121),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3615,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z386,(R u121 (R u107 Z2093 107) 121),Z386,Z386⟩,⟨Z635,(R u101 Z2745 101),Z635,Z635⟩,⟨Z1023,(R u128 Z3247 128),Z1023,Z1023⟩,⟨(R (R Z1494 u89 89) u94 94),Z3754,(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩⟩,⟨⟨Z455,(R (R (R u107 Z2221 107) u108 108) u123 123),Z455,Z455⟩,⟨(R u7 Z716 7),(R (R (R Z2853 u103 103) u115 115) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1146 7),Z3339,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1569,Z3854,Z1569,Z1569⟩⟩,⟨⟨Z482,Z2346,Z482,Z482⟩,⟨(R u48 Z777 48),(R u57 (R u51 Z3010 51) 57),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z3512,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3885,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z285,(R u37 Z1910 37),Z4078,Z285⟩,⟨(R Z571 u28 28),(R u121 Z2532 121),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u20 Z878 20),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1358,Z3632,Z1358,Z1358⟩⟩,⟨⟨Z410,(R u121 (R u107 Z2106 107) 121),Z410,Z410⟩,⟨Z680,Z2762,Z680,Z680⟩,⟨Z1053,(R u128 (R (R Z3314 u112 112) u120 120) 128),Z1053,Z1053⟩,⟨Z1553,Z3763,Z1553,Z1553⟩⟩,⟨⟨Z460,(R u101 Z2304 101),Z460,Z460⟩,⟨(R u71 Z739 71),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z1167 71),Z3390,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1582,Z3873,Z1582,Z1582⟩⟩,⟨⟨Z486,Z2362,Z486,Z486⟩,⟨Z790,(R u57 Z3106 57),Z790,Z790⟩,⟨(R (R Z1233 u84 84) u120 120),Z3564,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u128 Z1642 128),Z3959,(R u128 Z1642 128),(R u128 Z1642 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076002 ok2076002)
