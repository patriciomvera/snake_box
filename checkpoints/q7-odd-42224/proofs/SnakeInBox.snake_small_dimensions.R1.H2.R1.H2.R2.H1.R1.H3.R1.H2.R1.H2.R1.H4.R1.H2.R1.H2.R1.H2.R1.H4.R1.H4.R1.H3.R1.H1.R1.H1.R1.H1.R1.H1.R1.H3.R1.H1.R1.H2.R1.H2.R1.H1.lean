import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s1717802 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (lf 29139809902627) (lf 119311039013063) (lf 1925227)) (node (node (lf 385031) (lf 13892780056) (lf 385031) (lf 385031)) (lf 32438747504683) (lf 6107603027) (lf 2023635)) (node (node (lf 117108525703317) (lf 12483739706) (lf 117108525703317) (lf 117108525703317)) (lf 11879686313) (lf 53332555817045) (lf 3293449)) (node (node (lf 990879889489035404) (lf 123159530176596) (lf 990879889489035404) (lf 990879889489035404)) (lf 106115691405471) (lf 1013431976714698912) (lf 3473729))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 1794253) (lf 68726792429645)) (node (node (lf 2214731785) (lf 13892812828) (lf 2214731785) (lf 2214731785)) (lf 59926672416811) (lf 119311307530437) (lf 16510681304)) (node (node (lf 100615582834835) (lf 12482895930) (lf 100615582834835) (lf 100615582834835)) (lf 12148170915) (lf 105181121531399715726917660) (lf 3375385)) (node (lf 14966579351) (lf 12953567408) (lf 1876069) (lf 3342667))) (node (node (node (lf 1368199) (lf 12482723847) (lf 1368199) (lf 1368199)) (lf 8412526037914533249156) (lf 15906513101) (lf 139104127590605)) (node (node (lf 1812111379) (lf 116559507521576) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 1540282755513368598) (lf 2072701)) (node (node (lf 119307817394325) (lf 138551351017536) (lf 119307817394325) (lf 119307817394325)) (lf 12148162708) (lf 139103053652125) (lf 3522851)) (node (lf 53330676293649) (lf 46734143692805) (lf 1892455) (lf 3244381))) (node (node (node (lf 7379454313395251101828) (lf 15301927012) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1384489) (lf 1827023) (lf 15638077617)) (node (node (lf 29138736029701) (lf 125355869110316) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 15101272265) (lf 1720442135247568958)) (node (node (lf 120409073868947) (lf 13893173320) (lf 120409073868947) (lf 120409073868947)) (lf 855786745484361882) (lf 122610177917086) (lf 3359023)) (node (lf 8264866511433774596240) (lf 8412670172895966150788) (lf 57731139051561) (lf 3539301)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 29140078370853) (lf 8560262142083443769540) (lf 7449960547)) (node (node (lf 1187975) (lf 126454038577176) (lf 1187975) (lf 1187975)) (lf 10994736874783114616866) (lf 14698586323) (lf 2056371)) (node (node (lf 99516339626117) (lf 13423263816) (lf 99516339626117) (lf 99516339626117)) (lf 106114751733905) (lf 68725718605853) (lf 3162383)) (node (node (lf 2080595991) (lf 125359358771296) (lf 2080595991) (lf 2080595991)) (lf 105015911309471) (lf 6913040483) (lf 3227973))) (node (node (node (lf 10000375941) (lf 10200743943) (lf 10000375941) (lf 10000375941)) (lf 95119098552453) (lf 1794243) (lf 13429788191944845393964)) (node (node (lf 5436088337) (lf 126454307012636) (lf 5436088337) (lf 5436088337)) (lf 97318390292645) (lf 119311307415701) (lf 8389615723)) (node (node (lf 819742003734659206) (lf 125356808634426) (lf 819742003734659206) (lf 819742003734659206)) (lf 12282388627) (lf 139103053766869) (lf 3490073)) (node (lf 35736342749209) (lf 565315) (lf 13134568226422340206660) (lf 3375445))) (node (node (node (lf 40133852209157) (lf 1105987) (lf 40133852209157) (lf 40133852209157)) (lf 56628003282983) (lf 13758931085) (lf 1957999)) (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 5973385241) (lf 1711436586065690716)) (node (node (lf 972861642219094152) (lf 1695939) (lf 972861642219094152) (lf 972861642219094152)) (lf 855784546461073558) (lf 9298167940976811278492) (lf 3375401)) (node (lf 106113677910169) (lf 97926090784102505085681668) (lf 13208364209916567142438) (lf 3375457))) (node (node (node (lf 24740957888517) (lf 16912539772) (lf 24740957888517) (lf 24740957888517)) (lf 10920940892388331929636) (lf 44535388905489) (lf 130857723101360)) (node (node (lf 46732801187861) (lf 102266661453876) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 1794139) (lf 3252619)) (node (node (lf 51129505521685) (lf 126457259802696) (lf 51129505521685) (lf 51129505521685)) (lf 1126002723126591642) (lf 53332689952801) (lf 3391797)) (node (lf 2885984291) (lf 927851487757353094) (lf 1908967) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 55528894308389) (lf 8560262142083443753096) (lf 16040960235)) (node (node (lf 1302663) (lf 98966515908636) (lf 1302663) (lf 1302663)) (lf 129205167038635) (lf 1744981) (lf 1126035161941164210)) (node (node (lf 6641530511650192507012) (lf 15033876576) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7084346957107568115856) (lf 68725987057741) (lf 3293455)) (node (node (lf 10805829787) (lf 138553766936676) (lf 10805829787) (lf 10805829787)) (lf 1581121) (lf 6913024035) (lf 3424585))) (node (node (node (lf 13221666949) (lf 11274616839) (lf 13221666949) (lf 13221666949)) (lf 125905424130181) (lf 1679437) (lf 139104127639781)) (node (node (lf 10805715081) (lf 12215189544) (lf 10805715081) (lf 10805715081)) (lf 130303739076749) (lf 972894631594852500) (lf 1007707)) (node (node (lf 10330320810210796666888) (lf 13087801408) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387137825643986964) (lf 139103322218709) (lf 3277083)) (node (lf 35736342732825) (lf 1614019) (lf 13134568226422339960868) (lf 3490133))) (node (node (node (lf 40134926016521) (lf 1695751) (lf 40134926016521) (lf 40134926016521)) (lf 127004935774371) (lf 8707854109071898083468) (lf 13503516619794991923246)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 53332287332425) (lf 16980590812)) (node (node (lf 32437673631771) (lf 15033983072) (lf 32437673631771) (lf 32437673631771)) (lf 1107989974220062870) (lf 6510338139) (lf 3506473)) (node (lf 123705863938201) (lf 125908377215173) (lf 8781695141208057757862) (lf 3490145))) (node (node (node (lf 95118293082253) (lf 98966247473176) (lf 95118293082253) (lf 95118293082253)) (lf 128104447402149) (lf 15101206733) (lf 1007699)) (node (node (lf 86321931657363) (lf 109963242962996) (lf 86321931657363) (lf 86321931657363)) (lf 11215841098488869093392) (lf 14967087323) (lf 3350935)) (node (node (lf 121506840682651) (lf 15033172047) (lf 121506840682651) (lf 121506840682651)) (lf 4362592315) (lf 12986944728738332016672) (lf 3522869)) (node (lf 11476967587) (lf 44535120453701) (lf 15638241481) (lf 3309933)))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (lf 55528894275589) (lf 876611) (lf 1941613)) (node (node (lf 1695919) (lf 10469531676) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 12544200349672429731860) (lf 16577798361)) (node (node (lf 1677910035) (lf 105565599039546) (lf 1677910035) (lf 1677910035)) (lf 3557187603) (lf 51132995575837) (lf 3227925)) (node (lf 10671579287) (lf 175926223028256) (lf 15772475619) (lf 3195211))) (node (node (node (lf 319495) (lf 12080021511) (lf 319495) (lf 319495)) (lf 125906229436549) (lf 7315497029) (lf 15906676909)) (node (node (lf 14027071633) (lf 13087604776) (lf 14027071633) (lf 14027071633)) (lf 1062944631225090188) (lf 6375923735) (lf 16980598971)) (node (node (lf 10330573015638421438472) (lf 116561118134336) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1387137825643986964) (lf 139103322218653) (lf 3490077)) (node (lf 53330676293661) (lf 1613893) (lf 1062977070778040484) (lf 3424599))) (node (node (node (lf 92919001325701) (lf 14228185172) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 778319) (lf 1076488969238724782)) (node (node (lf 46732801122323) (lf 11543371820) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 15101272277) (lf 210014909087838)) (node (node (lf 10404369013426501148690) (lf 15436636262) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11585104749883086422042) (lf 6510338079) (lf 3309867)) (node (lf 106113677861009) (lf 117111747289221) (lf 1908841) (lf 3391845))) (node (node (node (lf 918820095555379332) (lf 10201096216) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044928033423917192) (lf 15101206673) (lf 679987)) (node (node (lf 117108525670547) (lf 123157382692916) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783081) (lf 16846151899) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 15435874383) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4228341791) (lf 123709890961569) (lf 3350935)) (node (lf 15235080355) (lf 99135164195684672269221896) (lf 1908937) (lf 3309935))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969251) (lf 128107668906183) (lf 7449976939)) (node (node (lf 647199) (lf 116558433779736) (lf 647199) (lf 647199)) (lf 32438613270563) (lf 5704933395) (lf 2023603)) (node (node (lf 99516071190661) (lf 12886392896) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766673) (lf 68725987057755) (lf 3326217)) (node (node (lf 1302559) (lf 125358553464916) (lf 1302559) (lf 1302559)) (lf 106115691372719) (lf 1013431976446263456) (lf 3506497))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (lf 125905692565667) (lf 1925325) (lf 68726792429613)) (node (node (lf 3288473609) (lf 116558702215196) (lf 3288473609) (lf 3288473609)) (lf 11068262641749675245580) (lf 119311307530389) (lf 1900760)) (node (node (lf 100615985504407) (lf 13893058618) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 123709890978005) (lf 3408153)) (node (lf 14966841503) (lf 12953567392) (lf 59930162520101) (lf 3178833))) (node (node (node (lf 1630343) (lf 12483354682) (lf 1630343) (lf 1630343)) (lf 8412526040113757855876) (lf 14027432077) (lf 139104127590573)) (node (node (lf 3422724115) (lf 123156577386536) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 1777753) (lf 1711436586065690716)) (node (node (lf 119307817394313) (lf 13422362691) (lf 119307817394313) (lf 119307817394313)) (lf 99517749035156) (lf 9298167940976811344076) (lf 3178789)) (node (lf 87046200935750735069642768) (lf 55530236715013) (lf 13208364209916567371846) (lf 3277149))) (node (node (node (lf 1155085) (lf 15435874311) (lf 1155085) (lf 1155085)) (lf 26940786663461) (lf 1958095) (lf 130857723298000)) (node (node (lf 46730922074117) (lf 126455380754476) (lf 46730922074117) (lf 46730922074117)) (lf 26941189365801) (lf 15101272217) (lf 3162371)) (node (node (lf 981871590655615122) (lf 116561655005256) (lf 981871590655615122) (lf 981871590655615122)) (lf 1126004372998078634) (lf 1843297) (lf 3309873)) (node (lf 8265006124671624741008) (lf 1630279) (lf 15638257893) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 24741763391493) (lf 7969930299079227113608) (lf 8255299691)) (node (node (lf 1302673) (lf 138548666662936) (lf 1302673) (lf 1302673)) (lf 10994736881380318601250) (lf 14295916691) (lf 1859795)) (node (node (lf 117108525670533) (lf 1491023) (lf 117108525670533) (lf 117108525670533)) (lf 12953460905) (lf 53332555767885) (lf 3211535)) (node (node (lf 4228112411) (lf 126458870415456) (lf 4228112411) (lf 4228112411)) (lf 864796144299262110) (lf 7181475939) (lf 3227975))) (node (node (node (lf 11074117765) (lf 10201653272) (lf 11074117765) (lf 11074117765)) (lf 125905692598437) (lf 1925315) (lf 15906726117)) (node (node (lf 5436219409) (lf 138548935098396) (lf 5436219409) (lf 5436219409)) (lf 130304007577771) (lf 121510330671253) (lf 8389615707)) (node (node (lf 1253401) (lf 126456320278586) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 121510733455517) (lf 3522841)) (node (lf 53328528793625) (lf 581699) (lf 13134568226422340206628) (lf 3391829))) (node (node (node (lf 40134925950981) (lf 1597575) (lf 40134925950981) (lf 40134925950981)) (lf 10846892702916925472774) (lf 15906611405) (lf 7449960551)) (node (node (lf 12013707411) (lf 98967589650476) (lf 12013707411) (lf 12013707411)) (lf 7449600047) (lf 6510288969) (lf 208915598770268)) (node (node (lf 972865490711134344) (lf 14227767363) (lf 972865490711134344) (lf 972865490711134344)) (lf 1107989974220161190) (lf 9298154428528259072156) (lf 3408169)) (node (lf 123708011454623) (lf 97926681079912863791333380) (lf 13208364209366475784230) (lf 3408225))) (node (node (node (lf 9887797112474236461060) (lf 85772107743256) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10920940888539839889416) (lf 53331750363153) (lf 130857454665904)) (node (node (lf 46732801122309) (lf 105565196386356) (lf 46732801122309) (lf 46732801122309)) (lf 26941055115281) (lf 6376104027) (lf 3285391)) (node (node (lf 10478164982626875818004) (lf 138551887888456) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1564735) (lf 53332555735073) (lf 3424565)) (node (lf 3422871587) (lf 8486430125394151096454) (lf 15638257865) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (lf 55528088969221) (lf 647245) (lf 15906726059)) (node (node (lf 1433735) (lf 12215091228) (lf 1433735) (lf 1433735)) (lf 129205167055019) (lf 46734814781461) (lf 2023655)) (node (node (lf 7822122132367603810436) (lf 15302312036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1466419) (lf 53332555702301) (lf 3326223)) (node (node (lf 10805829783) (lf 138553901154406) (lf 10805829783) (lf 10805829783)) (lf 35738356162593) (lf 15504023779) (lf 3457353))) (node (node (node (lf 13221798021) (lf 11275395112) (lf 13221798021) (lf 13221798021)) (lf 99517413499013) (lf 5436448837) (lf 139104127639725)) (node (node (lf 11879456905) (lf 102265856147496) (lf 11879456905) (lf 11879456905)) (lf 792728653582860428) (lf 990909030104334484) (lf 1007675)) (node (node (lf 10330573015638421454868) (lf 109964048269376) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 169328347856932) (lf 123709890928797) (lf 3326235)) (node (lf 53328528777241) (lf 1630403) (lf 130307766132933) (lf 3539285))) (node (node (node (lf 40134926082057) (lf 1105999) (lf 40134926082057) (lf 40134926082057)) (lf 100617059377319) (lf 1695823) (lf 16040943847)) (node (node (lf 29138736029715) (lf 11543273516) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 53332287332377) (lf 139105000063196)) (node (node (lf 32437539397651) (lf 15301640259) (lf 32437539397651) (lf 32437539397651)) (lf 9076653868811560468630) (lf 6510338139) (lf 3522857)) (node (lf 106113677893777) (lf 117111478853765) (lf 9076843046387410583718) (lf 3514795))) (node (node (node (lf 112711552868493) (lf 12215058456) (lf 112711552868493) (lf 112711552868493)) (lf 128104984289417) (lf 14027432081) (lf 1007667)) (node (node (lf 99516071190675) (lf 12080242740) (lf 99516071190675) (lf 99516071190675)) (lf 11215908654132681342992) (lf 14832853203) (lf 3416479)) (node (node (lf 121506572230805) (lf 15034081376) (lf 121506572230805) (lf 121506572230805)) (lf 4362592303) (lf 12986944727638820388896) (lf 3359035)) (node (lf 12013838499) (lf 44535120437257) (lf 15638241449) (lf 3342701)))) (node (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (lf 88255274378863047984037892) (lf 12175328519692063703106) (lf 68726792478821)) (node (node (lf 927837191354318982) (lf 13087506460) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064430763) (lf 12544182333624451366932) (lf 16510681304)) (node (node (lf 2080579607) (lf 12482797626) (lf 2080579607) (lf 2080579607)) (lf 3959840803) (lf 68725718556701) (lf 3211543)) (node (lf 12819095707) (lf 1441187619047604256) (lf 15504007331) (lf 3244363))) (node (node (node (lf 581639) (lf 12080701492) (lf 581639) (lf 581639)) (lf 6641602578041397330052) (lf 7315628109) (lf 16980484301)) (node (node (lf 14027202705) (lf 109962437656616) (lf 14027202705) (lf 14027202705)) (lf 1062946280693858444) (lf 1540282755513466950) (lf 16846250171)) (node (node (lf 119307280507029) (lf 123158187999296) (lf 119307280507029) (lf 119307280507029)) (lf 169328347742228) (lf 139103053717709) (lf 3522845)) (node (lf 35736342700049) (lf 46734412161093) (lf 1044961022799544484) (lf 3473751))) (node (node (node (lf 110512261243017) (lf 15033171975) (lf 110512261243017) (lf 110512261243017)) (lf 6715398561535624495238) (lf 909391) (lf 16040927409)) (node (node (lf 15944596496389) (lf 13892943916) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 14564368585) (lf 210014909087806)) (node (node (lf 102815008792731) (lf 16912449603) (lf 102815008792731) (lf 102815008792731)) (lf 105015911211163) (lf 778331) (lf 3391789)) (node (lf 123705863905425) (lf 125908377182341) (lf 57731273498697) (lf 3424613))) (node (node (node (lf 918828891648401540) (lf 13087473688) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915957384) (lf 8265082710607389065360) (lf 1666398938913718322)) (node (node (lf 117110136283283) (lf 125356405981236) (lf 117110136283283) (lf 117110136283283)) (lf 11879702697) (lf 14967070875) (lf 3547567)) (node (node (lf 990879889489084564) (lf 15436734566) (lf 990879889489084564) (lf 990879889489084564)) (lf 11732417495893935505438) (lf 123709890896033) (lf 3375425)) (node (lf 12013887651) (lf 99135754527523827993837576) (lf 1908905) (lf 3482023))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 29140078338083) (lf 119311039013001) (lf 7315742819)) (node (node (lf 647215) (lf 123155503644696) (lf 647215) (lf 647215)) (lf 58827831877675) (lf 745555) (lf 2056419)) (node (node (lf 117108257235077) (lf 1491011) (lf 117108257235077) (lf 117108257235077)) (lf 12953460909) (lf 53332555816989) (lf 3178765)) (node (node (lf 2214846491) (lf 126458065109076) (lf 2214846491) (lf 2214846491)) (lf 106115691372703) (lf 1013430876934635680) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 125906229436579) (lf 1794255) (lf 59930162339885)) (node (node (lf 5435957257) (lf 123155772080156) (lf 5435957257) (lf 5435957257)) (lf 11068532859376786292772) (lf 121510599237829) (lf 2056315)) (node (node (lf 100615985488019) (lf 116560715481146) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 139103322218715) (lf 3424537)) (node (lf 1318945) (lf 106115624206496) (lf 59930430971941) (lf 3211601))) (node (node (node (lf 1122313) (lf 12885426183) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 14832738501) (lf 139104127393965)) (node (node (lf 1812127763) (lf 125355600674856) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 6510288981) (lf 208915598884972)) (node (node (lf 7969714099905612644488) (lf 13423370312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 99517749035156) (lf 8265136760400524181660) (lf 3227943)) (node (lf 106113677910173) (lf 55531042086981) (lf 13208364209916567371814) (lf 3342685))) (node (node (node (lf 24740957921293) (lf 15436144742) (lf 24740957921293) (lf 24740957921293)) (lf 22542605918217) (lf 1712209) (lf 130857723297968)) (node (node (lf 46732801155093) (lf 138550008840236) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622125) (lf 14564270233) (lf 3195139)) (node (node (lf 981886983952621714) (lf 123158724870216) (lf 981886983952621714) (lf 981886983952621714)) (lf 1126004372998078618) (lf 53332690051153) (lf 3326257)) (node (lf 1335331) (lf 6912811079) (lf 15638257893) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (lf 55528357437477) (lf 8560262138234951729288) (lf 7449960491)) (node (node (lf 1433745) (lf 92369446043676) (lf 1433745) (lf 1433745)) (lf 102816082665643) (lf 14698569875) (lf 1859763)) (node (node (lf 117110136348821) (lf 1695926) (lf 117110136348821) (lf 117110136348821)) (lf 11879653521) (lf 68725987057749) (lf 3244303)) (node (node (lf 4228112407) (lf 138553498501216) (lf 4228112407) (lf 4228112407)) (lf 864796144030826654) (lf 6778806307) (lf 3375433))) (node (node (node (lf 13221601413) (lf 10469212167) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 1925339) (lf 16980484331)) (node (node (lf 82209907429036952849055752) (lf 94569274638376) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125925) (lf 990910679573217476) (lf 8389615675)) (node (node (lf 18143619768341) (lf 138550948364346) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 139103053766813) (lf 3195163)) (node (lf 53330676293663) (lf 680003) (lf 13134550210374361710628) (lf 3424597))) (node (node (node (lf 22541666230281) (lf 13422362631) (lf 22541666230281) (lf 22541666230281)) (lf 10847144907794593103878) (lf 14832738445) (lf 7449960495)) (node (node (lf 10403111059) (lf 12215222316) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122169894) (lf 6510288921) (lf 139105000063196)) (node (node (lf 972865490711117960) (lf 14228676692) (lf 972865490711117960) (lf 972865490711117960)) (lf 1107989974220161174) (lf 9298167940976408625308) (lf 3424553)) (node (lf 88521223381137) (lf 97926681115943859833552900) (lf 9076870068535266394310) (lf 3440993))) (node (node (node (lf 9887797121271134789636) (lf 92369177608216) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10920940892388331929608) (lf 12396576851988690042896) (lf 129757943038128)) (node (node (lf 83418980732527781374738436) (lf 12080144436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416605713) (lf 6241869907) (lf 3293443)) (node (node (lf 10478164982626875817996) (lf 14227767375) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 35738356244527) (lf 12986944728738600517712) (lf 3473717)) (node (lf 87650737709102135901454371) (lf 1035941177349128326) (lf 15638257833) (lf 3539303)))) (node (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (lf 29140078338053) (lf 745551) (lf 16040943787)) (node (node (lf 1433759) (lf 102265050841116) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 51133264076869) (lf 2023607)) (node (node (lf 7822230218758660702340) (lf 15436529766) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959857203) (lf 68725987057693) (lf 3457297)) (node (lf 12819112095) (lf 1441187619047604256) (lf 15772459235) (lf 3490121))) (node (node (node (lf 73735) (lf 11543085063) (lf 73735) (lf 73735)) (lf 125906229502117) (lf 6241787981) (lf 16980484325)) (node (node (lf 14026940553) (lf 105564391079976) (lf 14026940553) (lf 14026940553)) (lf 1062946280693907620) (lf 990910679573102740) (lf 16980599019)) (node (node (lf 10330573011789929414664) (lf 12885549120) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 169328347856916) (lf 139103322218701) (lf 3391773)) (node (lf 35736342732817) (lf 1728707) (lf 130307766132901) (lf 3359063))) (node (node (node (lf 79790579942186610048679940) (lf 1695879) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875314855) (lf 663631) (lf 16040943791)) (node (node (lf 46730922074131) (lf 13087637548) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 48933972287513) (lf 16980476124)) (node (node (lf 50031738724379) (lf 15302418532) (lf 50031738724379) (lf 50031738724379)) (lf 11585104751532957909034) (lf 794719) (lf 3195179)) (node (lf 123705863938193) (lf 125907571875973) (lf 9076870068535266164902) (lf 3539297))) (node (node (node (lf 95118293049477) (lf 102264782405656) (lf 95118293049477) (lf 95118293049477)) (lf 792726454291169416) (lf 15101206729) (lf 811091)) (node (node (lf 117108257235091) (lf 13893009460) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783085) (lf 16846135515) (lf 3449251)) (node (node (lf 121506840682645) (lf 15301640271) (lf 121506840682645) (lf 121506840682645)) (lf 4362592287) (lf 123710025212065) (lf 3522875)) (node (lf 15235063971) (lf 57729796874249) (lf 15638241481) (lf 3211631)))) (node (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (lf 95119098552483) (lf 1695949) (lf 59930565189677)) (node (node (lf 1187857) (lf 109961632350236) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 12544200348022960848916) (lf 2015464)) (node (node (lf 2080563219) (lf 13087752250) (lf 2080563219) (lf 2080563219)) (lf 12282405043) (lf 68725718491165) (lf 3227927)) (node (lf 14966579355) (lf 1441187619047604256) (lf 15772442787) (lf 3260747))) (node (node (node (lf 1122439) (lf 1490951) (lf 1122439) (lf 1122439)) (lf 8412526040113757855906) (lf 14027432133) (lf 16980484269)) (node (node (lf 7674638256168252833928) (lf 11274936360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 1540282755513466902) (lf 16846119099)) (node (node (lf 119307817394327) (lf 125357211287616) (lf 119307817394327) (lf 119307817394327)) (lf 99517816152213) (lf 121510330736797) (lf 3178785)) (node (lf 53328528744465) (lf 55530505183301) (lf 1062975421309026468) (lf 3490135))) (node (node (node (lf 6198790635083801870468) (lf 15033491552) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486285992611741450374) (lf 1712335) (lf 15906709713)) (node (node (lf 29139004497941) (lf 116559775957036) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 119311307448473) (lf 210014908956734)) (node (node (lf 102814874558611) (lf 16913031292) (lf 102814874558611) (lf 102814874558611)) (lf 138001528610971) (lf 6376087583) (lf 3457325)) (node (lf 123708011454617) (lf 7822338331541218279556) (lf 57731273498665) (lf 3457381))) (node (node (node (lf 139271) (lf 109961363914776) (lf 139271) (lf 139271)) (lf 1044931881915941000) (lf 1728595) (lf 2056439)) (node (node (lf 86321931657349) (lf 126455917625396) (lf 86321931657349) (lf 86321931657349)) (lf 12953460911) (lf 9224371956933029675162) (lf 3383707)) (node (node (lf 990879889489084556) (lf 16912449615) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115691405495) (lf 1013431976714764496) (lf 3408193)) (node (lf 8338730055520019054755) (lf 99135754527527676485877768) (lf 15638012073) (lf 3359091))))) (node (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 55528894275619) (lf 128107132035209) (lf 7315742763)) (node (node (lf 9961593105864873607174) (lf 125354526933016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831861283) (lf 679955) (lf 2056403)) (node (node (lf 117110136316053) (lf 1597622) (lf 117110136316053) (lf 117110136316053)) (lf 11879686289) (lf 68725718605909) (lf 3244301)) (node (node (lf 6375612447) (lf 138552693194836) (lf 6375612447) (lf 6375612447)) (lf 105015911309487) (lf 1859683) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 99517413531813) (lf 1925327) (lf 13429720636300764741676)) (node (node (lf 3288604689) (lf 125354795368476) (lf 3288604689) (lf 3288604689)) (lf 11068532859376786243596) (lf 121510599237781) (lf 1024123)) (node (node (lf 711652314142883974) (lf 123157785346106) (lf 711652314142883974) (lf 711652314142883974)) (lf 12282388643) (lf 123709890977949) (lf 3473689)) (node (lf 35736342749213) (lf 12953452704) (lf 59930162274341) (lf 3342673))) (node (node (node (lf 22541666164741) (lf 12886007872) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 15906480325) (lf 9298226494919463764140)) (node (node (lf 10134659219) (lf 126455112319016) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 5973385289) (lf 208915598884956)) (node (node (lf 972865490711134356) (lf 1695811) (lf 972865490711134356) (lf 972865490711134356)) (lf 12148048020) (lf 9298167940976811344028) (lf 3309863)) (node (lf 123705863954589) (lf 55531042021381) (lf 13208337187768711561254) (lf 3318163))) (node (node (node (lf 42333143965709) (lf 16912449543) (lf 42333143965709) (lf 42333143965709)) (lf 10920688686960707141640) (lf 53331750395977) (lf 1071986469257216176)) (node (node (lf 29139004465157) (lf 12215287860) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622121) (lf 1008925627771322520) (lf 3227907)) (node (node (lf 1286173) (lf 125357748158536) (lf 1286173) (lf 1286173)) (lf 1126004372998013082) (lf 53332690051105) (lf 3375413)) (node (lf 2617548835) (lf 98531217785703672605851654) (lf 128108608659625) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 8560262142083443769480) (lf 109412288176133265261609002)) (node (node (lf 1695889) (lf 94568469331996) (lf 1695889) (lf 1695889)) (lf 102815948431523) (lf 981901281160872082) (lf 1728691)) (node (node (lf 117110136283269) (lf 14228570196) (lf 117110136283269) (lf 117110136283269)) (lf 12953460881) (lf 53332555767837) (lf 3260687)) (node (node (lf 6375596055) (lf 126459138850916) (lf 6375596055) (lf 6375596055)) (lf 860289795624386718) (lf 7181492323) (lf 3408201))) (node (node (node (lf 11074183301) (lf 10470088732) (lf 11074183301) (lf 11074183301)) (lf 125906229469349) (lf 1053962173398220994) (lf 15906726061)) (node (node (lf 10805715085) (lf 98967321215016) (lf 10805715085) (lf 10805715085)) (lf 130304007577765) (lf 990910679573217428) (lf 1007723)) (node (node (lf 13745439023113) (lf 12885450816) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 123709890928845) (lf 3244315)) (node (lf 18143888220177) (lf 811075) (lf 13134568224772871192612) (lf 3473749))) (node (node (node (lf 40133852274697) (lf 13422878792) (lf 40133852274697) (lf 40133852274697)) (lf 100616656707747) (lf 15906480269) (lf 7449927727)) (node (node (lf 7748434236364146507923) (lf 102266124582956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 5973286937) (lf 16980590828)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 1107986125593821334) (lf 1826911) (lf 3457321)) (node (lf 106113677893785) (lf 125907840344261) (lf 9076870068535266394278) (lf 3473761))) (node (node (node (lf 95117487743109) (lf 94568200896536) (lf 95117487743109) (lf 95117487743109)) (lf 10920940892388331913224) (lf 12396644407632502292496) (lf 1007715)) (node (node (lf 83418980840616371454885892) (lf 13087703092) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416572945) (lf 6241869851) (lf 3326211)) (node (node (lf 10478164982626875768844) (lf 14228774996) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 35738356244511) (lf 12986944728738600517664) (lf 3506485)) (node (lf 11208532131) (lf 1646665) (lf 1908965) (lf 3539307)))) (node (node (node (node (lf 873787397950718084) (lf 3506557) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894341157) (lf 876623) (lf 9224444023324234498218)) (node (node (lf 1695903) (lf 105563585773596) (lf 1695903) (lf 1695903)) (lf 837765199746654370) (lf 12544200349672429731908) (lf 16577781943)) (node (node (lf 1237015) (lf 16912924796) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 68725718556749) (lf 3178773)) (node (lf 14966595743) (lf 175926223028272) (lf 15369789603) (lf 3539273))) (node (node (node (lf 188423) (lf 11543830572) (lf 188423) (lf 188423)) (lf 125905692565637) (lf 6241755205) (lf 15906676941)) (node (node (lf 11879587985) (lf 11274838056) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907596) (lf 6376022039) (lf 16980599003)) (node (node (lf 10330573015638421454856) (lf 13893107776) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1387137825643986964) (lf 123709890863261) (lf 3440925)) (node (lf 53328528777233) (lf 1859779) (lf 1062977070778040516) (lf 3408215))) (node (node (node (lf 79791760605864921497911300) (lf 14227767303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875298467) (lf 647239) (lf 16040911023)) (node (node (lf 29139004465171) (lf 109962706092076) (lf 29139004465171) (lf 29139004465171)) (lf 12819226795) (lf 53332287234073) (lf 7449862207)) (node (node (lf 10404368998033204142098) (lf 15435874371) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11585104751532957909018) (lf 6510338079) (lf 3244331)) (node (lf 123708011454621) (lf 125908377247941) (lf 9076870067985174806694) (lf 3375461))) (node (node (node (lf 112711552966797) (lf 105563317338136) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915957412) (lf 14027399313) (lf 811059)) (node (node (lf 99516339626131) (lf 116560312827956) (lf 99516339626131) (lf 99516339626131)) (lf 11879702701) (lf 14832853147) (lf 3482023)) (node (node (lf 720662262378037388) (lf 15302516836) (lf 720662262378037388) (lf 720662262378037388)) (lf 4228341807) (lf 123710025179345) (lf 3277119)) (node (lf 11476983971) (lf 99135754527527676485877828) (lf 15638241449) (lf 3285391)))) (node (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (lf 99517145063587) (lf 1679555) (lf 68726792478765)) (node (node (lf 2214731789) (lf 10469629980) (lf 2214731789) (lf 2214731789)) (lf 1417261) (lf 12544200349672429617172) (lf 2015448)) (node (node (lf 10256524826167014998022) (lf 109963645616186) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12550840499) (lf 105180088500219139439820828) (lf 3277079)) (node (lf 12819095703) (lf 175926222913568) (lf 8634112179769926238370) (lf 3293515))) (node (node (node (lf 1237127) (lf 1491079) (lf 1237127) (lf 1237127)) (lf 8412490009117514285188) (lf 14832771277) (lf 15906480301)) (node (node (lf 1543675923) (lf 13892911144) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 1540279456575832086) (lf 1135045110511911098)) (node (node (lf 88520954912905) (lf 126456722931776) (lf 88520954912905) (lf 88520954912905)) (lf 12148162724) (lf 139103053717661) (lf 3424547)) (node (lf 53330676293657) (lf 55531042054213) (lf 1062977070777794724) (lf 3539287))) (node (node (node (lf 7379382255801213173892) (lf 15301640199) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486322024707295297670) (lf 1695943) (lf 15906709681)) (node (node (lf 46731190542357) (lf 123156845821996) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 14564368537) (lf 210014103650366)) (node (node (lf 120409073885339) (lf 13422420040) (lf 120409073885339) (lf 120409073885339)) (lf 138001260044443) (lf 778271) (lf 3522861)) (node (lf 123708011454609) (lf 8412634141899923931268) (lf 57731273269289) (lf 3506533))) (node (node (node (lf 647185) (lf 10201194520) (lf 647185) (lf 647185)) (lf 1400875) (lf 696403) (lf 2023651)) (node (node (lf 99516339658901) (lf 138550545711156) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 1810525) (lf 3178761)) (node (node (lf 990878240020267148) (lf 16913129596) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115691405487) (lf 1013431976714764448) (lf 3440961)) (node (lf 1351717) (lf 99135754527527676485861384) (lf 15638012073) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p1717802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d263b48334968f1a042564b458a7e12ba5a1c46b07f929261a7834d05b629225a0cb33167f2ab43634b3d8d1e0d1259dc3430d1e12c259cc7dd0b552cde23f84c7077e126c52885a8966b163c2c8899c9667143424c4b318bf228a2597c67109311eae3d583fb10221e3a596c245069d2c0e1df8b02965719e424c4b298f6a1d22593c6c9164b2ab424c4b238cfa26b2127c24f141d2c861f285c6963f0c0c17a809a94b31b0c3eeca590fb92bb633e8a4d89b21a7a395c4d715d91ca652687288e4b201c39246fb8df61caa385c70b010d0cc618a821106622c763b48138963704341a0419d8d0e161421e84ac82cb06740b24b198bd61a6a3a7c07705711bde37b874e962f11b404387a310121c2258ac25506952c4e0f78a0e935f1a2433e8011018e26bc1a782db06992c46220843f0da92c3e344833e961b05bc137474d900e1d32585c5e30b712c261b5834c82df05bc3a64b0782de1e423cdc79b08352c160d8839893c327843d54b038b1216a2580c67d0d392bfe27286a095fb134c0df813295f703a457cc50f15e52bde2d6867509352bce2688af295eb0efc51e4af3877e127a576c1b315d92bc627085f50d352bbe26a8aed80a604e2575c4e30d3d2ba6072849a95cf073c36a844f03011f0e127834a8417082c137479d8f861bae20d86eb0f392b9603b82ba95c71f4c39449a18d0a16544d086cc95c30d3c1a5811706d62b7e0998add872a2b6e0b7872495b30c544e94ad7863a0d3a547c5ab0cde1b12546ca8d0d9e11145474ad58bde1a72500c1bf14021b12569c53109b212d2568c0e506751ed640e87b484870c941be8364847b08f40048242959f032427b8162959b076418483a4959717dc11882788e2f02dc04d40ed800603b437188090e2d2b2611883db0b752b1e32985990b99206e40d881d0ecd0bee17d809a958b0c3c17e809a95870c541994ac18d4e1b1255fc3150672271c3624abd900e204a546c6d50da218b431d8a8c957711fc25e4ab987f602941fb4ab78d660d5255ac6730db92ace33786730b5a2ac64d48332955f0b74169827a955b204c3d6c8070f592aae33986c695531ce404d8aa782b60e241b24739851a1ce2552c3d10b6d28960ae8a249547165c2dc4aa18f32106a39cc38706c51be637c8738953f136c3504a9d863a0d02379c6f30f56126a54dc63512792a66147836894a70dfc5294a978aaa1b7254ac77b15271acc37ec5550dfa206c36e42a38bfe28b2145c2a3054e181c1454a918bf21a6a547c6b5151b1adc2174a8b93ee2032544c5550ae12a1e13d81ef04f92a161be834c9503137c5404a8393be126a540c101029129fe34a86a094fb28c41cf4a7b8b2616da53cc221068929de32185b894eb088419f473590221cd2539c39f14e328c419d4a6f8c6a16e2536c61909fe1b32535c30104f929a622384450d99299e27186a294cb1a9c31186c494c71ab43634a61898628f252fc69307d929761a6867d06c9296e3e585708ebb0a9c3ae86c494b31fec40a4a5783ba138c0a54a55935216b2529c381013529463ee87fb0f5d293e3418350949b1f4c40b4a4b85a229260ca809a948f117422f840e8e771bec39d475d902a1fec3ae4a4585f2026a3ecc8110fb1290e10f833e94830c8419f4a3f8c7a1b3a37ac6f50f9928f623f849a9477146c364472d90161cb23adc8110eb528e619180f3068128de180830b11a128d632186ce94670e541988a3186b61df23aac80b0ea926ee4dd8734945f0c7c19f4a2d89ca1a8a515c5ff0d4525364a68016945313843514a2790b225bc04d4a258916033a3edc8070fb5247648e8843002d288e34a869e94431a4c2f2869a943f17dc3514a1d8db2286e4fb87c8943319f434f4a178b2e16ea50ac1070d060d02509c08708361c2c4058798942310b42a44a0f86960d3c0cf8126941b1a2c25085ba941714cc2574a098bde1a6a503c6b9140b14fc3684a038d26179434e4a0193720e7a4ffc7830fa31f4c3e849fd8ade203e40788110f9527ee19180fb068127b636d89e393c6206a3c2c78513da1b723f3c8070fcd27e628781b90add27de40e881a93eb1f9c403882093e70c741a649f18d721a424f7c5550add27b637d882693d712f44f4c82113cf201c3dc49e589121a424f1c81d0ef51dc637d87708ed31da44f0c8110e45277e3d8876e93bb146c36347fd8ffa19ea4edc1ff0b71276618581c907491bfe04380570e12202437f49d7821a0d12389c07105751bc604386f10e25275628a856e93a7082419949d1842e0cca4e7c1cb03be026a4e5c5ef1395273631c82350b71272e31c85b893930c543648335138f266440947b18df21ec24e2c3150669270e26189c188fe12624dfc2bb056e07c414e49bd93720e624ddc8110ef926e63be89b79022203a4dac4df0d3d26ce23c858093631f5c3f1c81d0fc526be00b825d018e0d3a2cfc007002208fa0fac1f50b3d26b62fd869c82df201c3bf406982de05ac034815302a21ba600180870dca202c38546e780061ba437349ab8b5626a63b689a78ff61f724d2c6fb0f09268e40887aa9343149429a842e933f03441a2499d8006106c37388050f35266e29886cc93331bd43b5435b90221da20eac35b056d071e0ea81c70135265e48f8929124a0efc24b442b8856005a282c5050aa215ba4cac3d10959) (q (ReplayFast.packedGroup 6 0x2f5635b86d097a7154c2ac8a1285d701340de8138854f0bac03282a696f325bc5db8b7897a3236c31d8bb180162ec25e7c0130f8d2f362418498979723d436a86d10c5a18ec35b8bc9802a004c00587ee978f0054009800b0ff5202e47a86d50da22edc31986450d6e005400987ee855f1b54368868910160e9c157833e90171b4435b86d50c8a18cc49b8bb7002a202a549ca930ecd2f165d6877d06b6274a5e1c0e506692f064448bbf8d262eca5d3c923176e2e9a5dec32301ee0d025ddc73f07f52ee631e86d4976f1b4436a86b50d6e19140054bb58d262c625d9c5e90d392ec600980150f3d2ebe3598a96933f07fc4cf4bad85d20e5a5d5c015002620025d4cb850add2e9e36886d50d6a1adc3228ba5802a004c48e4b95802a004c3e94b798da21b5435a86b70c8a207600a881c92bb25744814b6f8bf21a8a4acc95912592afe2628884954317942c98a198b7616e4223c44707b926be34985e90d35257636a86d11602197c1d3495994321b424aac20d04dd25460cc80cd0251253603882b292931a1c2574945851e1fd400a4931865a2e540094907865a13d429e815d00261aec1b244fd8d7a13f2477c32d065610a246ac31706321b9a45cc44b088e12ca417c6bd105e0d9244dc15b07120d8217ac2f5060621ee529809b02b60d822eac4f70d7a175442cc32b06d1212e34784b28bab1af4214882f065a0da22e8c5d10cfe1752417c1610851207600988048e8715545b446e3876212ca10dc6e30dce1d0c3cd86210435204615b82b30c5e18e400a800b0481202e00987fa901300344d748078d5a2afa00bc85d002d200e4348802900320ac40047ff907e1ffa3fdc8470ff51fbe41d87ee900b21644a647e990ca1fa23e9c82f0fa51f1e43087c68f7b20cc3de479f906e1e7a3cac84f0f2910be42a842e8767117c1d943ed88be0fb21f4c45f07d10fae22f83ea8ef321543bc43e788ae0eac1f3442f909610ba00ac015085d002e005842e8027004c217401792a2005a401c95d002d200643d80168fff241c00b47fb9262005a3f7c8ef002d1fa64ac80168fa7226c00b47c792aa005a3dec8b9002d1e7e46a80168f2b251400b47799292005a214c429002d0ed61da8016883f107c00b43b18762005a1dbc3b7002d1bbe3bc86ee8ecb1de43b247338ef21cca381c7790e05106e3e3841a810f1f1c04340038f8e000a380c7c70e011d1640287448e3b201438e4719900a1c623c5c8050f151e1e4058aa08dcb202c372470990121c220f6c78703d91d4e3c387528ebf1e1c3af470d900e1c323c8c8070f211c4640887108f271f4c3de47618fa61e52056c7fb01591d063fd87e88e7f1fec3c942cd903a0b3233dc8010cf51c56401867a8e231ffc33d460f8fde183a20dc79f08350b363b082cc83db1d040f6470d8e7e07b2056c7150159021e38880868e131c2404346ed8e1a021a001c6ed00051bbe377800287e3132c1f84b5f96ee2de24d7c013135d2aa61928aa88f33116c3cc4b35875e2cd2546c3b115191bfe01a86fe833b14bc0ce49a1876e2682573c54115cd29761928a5c8e730c9439c4a79864229e2126c0390499092e01c824a823f00dc08f446d88aa11b21e5c3a90795194622d8650879b0ea41e643c987520f2202bc03500ad015601a805487cf00ec1f3446f88aa11ba53ac46316dd27ce34a89f294bf0c8453a43b38766297a1eec3b107b9018601e806080bb00f402e405f807a017a23dc45d08f5049e01f8126825300fc094425d8082097212dc04104b5097e020825e891f0ed424743df87620f7a0fac3b703e91586230856087db0ecc1f643e987660fa232cc4630cb10fae1d983ea959f00f45af413f807a04fa0b9c173159d0d9e1b3808696e3146c5b84ba386320c5c10786e68dcb1b9400147758f0e1dd25d0c3570ece1dce40e8772949702dc52547fd903a1ff217bc30705ee026a5cfc0d90dd12e7614783628feb1aec1b14799883619443cc880b0fe92cae59583349737112c22682b6964b2c943634b99957a026c192803f00820d2255ec92315792e5e1928b958d760a441b14b9390da0844443443f887e112c3344b91861e11e43344b8f8abe156c5094b8d8926125a39ec73d010d0fc62b683f109751cf638488090e792e2e324866497130234045838e96e303a45b847f788c211742c1470f8d4e1b1a2a5c41d084a152a1b3c7f70e1d0d861b3868906c12e1e10888e089eb13d427b8364970b15544934b838c7e19a25bccb7917050f861d883e0892719d424985ac8ed71a9c3b54b838cd619b42258611085d2e060e781dd0a8d2dfe0cf809a96fb0e141c1809a96f7085c10488c496f30ec41d98408948b0c245224b7788c611743354b758d8e19c424b4b7388fe12fa2a6c5f10b6d151e2a684210a8d2dc63b58334957b210c04d476b8ed62af43634b6f8b26165432c4b6d843a0a3c1594b6b862a0ce22a8c4850aa212ea5b4c6a70db92d9e03881cd03011b8e40486e300051e26402878896cb045c25f47b98f6a1e3237ac56f0dea1ee2279c17b02ee13cc226854296c718ec366413f8162008c09f805c96c30bfc1d04b5f8162008c09f805e96bb1f8c4064b5b8fc61d225acc33516af277c24c4b558bf61a8a3d0c7a108352d4e19a876902612d4618f8344969f09141a94b4d826e2b6c1cf4b4b8272) (ReplayFast.packedGroup 6 0xe9c62883a28417011c1054c9d83761bb264dcc3f026d18a62cb83b683cf09bc0f3826c878b0f143144c9980ee114261fcc3f04d9325e4bf80150016004c4014c95837e0e6240ec96f10392eae35b86b51102002c5d54c938c6a1b32648c6b50d6e2f1a647c6b50d6e2f3e31a8bce991b18ec5e34bcf92ee18ec00a800b179d322e31a88e099131ad435b8bc8990f045c1a64c858c8a18cc5e44c8391aa1e6a640c2030b5531fe18b8319041e31ea63ec36b169d31ee3738be498f301340dd81389757220435a86b7175531de0dc839898eb03dc084880098e714042b74c71806e00d409b4c6f886a10cc24f4c6d876a0edc3484c6b88aa11642b84437893210dc24d4c69875a0ea424d4c6785ce0db41cb418f8352063c0994c6588b6116436c4c63863631822a6c6b30ab21532630c2030b1a124c3fe42af855e232462fc6d50da2317635a86b70c7630a645f8c2898b7208c3a085c298b30424119834698af158c2734c298016005400987bc8c131acc3fe42af855e245c4c3888b125a182461488fe98ab0dc4629cc1713c60e62614c695186e2b5434f85d90bf217a44c884c312d6264c6258c2898a30e145624c4f81ca084461c4609862a039434a897d12b6219c6238ad50ece1dbc3b68771132227dc57187b1134e084461c896b0bf22cc4351898d09861822626c34103de00bc07b8802989707fc5fb4c47862a2f0a621c77d072d2de62aa86d88c130bac5bc86b308fe2ebc2aa84990e2a1b641bc83770a1618245094c1f822e0d3a5bcc4810a0212622a6c3790db90f3e1e7854c80e701cc4df478b8f42046c37842af8f162494441890f0d2a0abc47b8315183e24e461b8b790bb223741048ad50bf217a44c18963130a0ccc02985890ece1db43b986f7134e09bc2d582e10c320a841d286cd06d61a941aa4c1f924a23dc18a880b1306307c1088a310665307e5bc88dd15c30dc45d6481d801620724aec3711609202e31a86d4855f1a5444189250d3a17645bc88dd0bf217bc4b1898300a608341578b7911ba0ba4570478b8f16202c4ae8bb9183e310c62385ef170d311e2ec80e5188e240434a85f90bde17a434f891f125224ac26183bf0b1231262d687e10fbe1dc43d883370cf22ba2623c5f90bde311c17083a6988f0c545e1876d134e1bdc2ec826f00a6259c2f489690b1216ac622c6190da9310e072891911a22b6410485f90bde1dbc3b68933188624f260fcc37183d310e26a87b1134e2f62620c3a707460e1458f4c3f848a045c1a94c3d986e233261dc909186f1a5434e4bc7926e2f1a4aec0e512ba2ee42f78b8715a21dbc3b687b1134e30dc17488e10bf2235c61cc4d517b130de2f78b8715a20d6c3be876d0dee1764137839700a60dc461ac5f9123d276e568876915dd257607289db12ba0ba45dc88cf170e233447089c50d2a1d9c3b7876d0d3627dc3d889a709862f6446b84e1182e237a619c0e5186327141ad877d172b0dc41cc4a7d80162e524aec9db01ca29f40df895d120224a4493869504221a6c2708ad1123e1db402985e10dee09ba5c3c209170d276e4ed82e105d230c446d86350cda1b3434286b50d6e16dc21e8bb09863190c36a49db81ca276c0df895d1202248c49386950c6a2e9c34d89a1119e130c2db820907722b4423f876f0f622ba2617c037006a04d253eca7d12520844539495d81ca2572616c1190dcd276e53e8c2d0c861b34539868513b529f653e89c487c70f8c32485cc985b233c615c20914e52f961b983750dd925765f289c490171e2c4ae88e70d2a202c56a88cb0d3e1a7447d820d098617642fc85e911e223f4614c053077e1624613c5ad0fbe1d84612c3e507f5098e131839e97c716242ee85aa95c32c345f1495d95c20abc4ae4c23877e30861fd85ad16271f643c745b58f5e269c2d642af8d2a1a7418e82af0daa1b445fb83410cbe18b431d86b70b6a00bc1d3823f126e0052570c78b183e1a5434e85d90d3e130c18e86d50da22fdc58983410d6a1adc0ff837117be138457082e917a318f45e84ae1863a1a541cb877f0e9a09bc1348053048a2b8442780f7141d307e36a8c1d8da218b431d86b71811306e3a986fb18212c4e34a869d063a210c5d386d517ee2c4c1a04c198ef627dc60bc6b306e22a5a60ac61918252f2647a8bc8982708342d54c11863a09bc13681ff048a0d0c1a780d117f7045c09a4ae18d2a22745fd81b101be2b82607c34b069e067c606c0c7024d302e0df81b11149302648680150016004c3ff4ae184d209145704c07897a30163da872098070b6c600c1ef04b92ffe16d825c97fb0dac5d74b0b8b262c2a5fdc1ff17f323c45fbc31d067d2fd61dc85ac8f1721d443986950f160c5423f8bef110e2e4c34e85d90bf217a443e8889077e16242d687d715661ff25f9c0d917e303ac4ce4bef8d2a2b525f6c6d917d727a425d4be9877e16b25f3c5010a161e825f2c35b0efa2f8e1b88396973f0704100820f173d1e2e439878b10e12c4e01785b5047e0044589478b88fe1a5434e85d90d3e130c18e8be3110a138443e85e90bde222444383e5077e16243c585ad0fae1f7c3da876109760fdc2a784650b012f8e34e869f17c3158c5efc5f909cd2f76235846717a51e2e0ff833e87cf1bb43c583e697b716242e34bd98bc20efc57b4bd78f2220825d2c00b1749))) (q (q (ReplayFast.packedGroup 6 0x24b21a8c69515ad0c4e08b890104920914235846707ca132c34a8ad7069e0d44474868d06d60c4c0ff82090422233c4e589288627210448d8921025e1a544968ad7069e23a418983330ece26643da877f102615441cc81ad0ad6284c35486c69aeb14543874d738d2a2932693c5f91a4d285e2f78a169ae316ac0ff821117ee23a26b7cd23098135b6349869a9ad716246784d69963e0e826b3c6850b71346e68d8c9493ff27fc2b84d65844e0cfa4f5c34b069e0dac08b89eb0dbd34fe69f85b68e0b130c49384df10ea2e140df857080d71c24382806a9ac70ee42db4b2d86262cb26abc6af1aad358610889289abf0efc4924d5d88fe12ea6adc3f70b861f8c3c64d59878623526abc6b11425355607f83409aa712ec33a85c29aa314a42574d4f8d2a26b23b4c0dd0ed1353633a85ae9a971f8c2e149db81ca276a6a4c5ef0b6e10f4169c66d0cc60b4c32c4d4781ba1caa53ac66d0cc60b4c53a4be384222f8a6a2c4cd192a1dec3da89f7097a19c454b4d438bf228b25f9c5010a162fca6a0c67d0b6e16e45348d3f80660f7269ec3e508fe34b45c284ba9a5b176c2c48d469a531a4c2f6869c9a3728c419a4b198d26136c58c4ba7974e233a5d2c9a3093104be0978d3d1a5a17e45d284e71a812e964918d290c5a18ec68d8bd517491da619d87690e5534f66968d3f1a5a34f46a084df124a139448f83bf1a8622cc23f84c31a5a17641f285891a8a12ec6a3c7b70f761f6439f87410b5a0fec13285c69a8b04bc5c24d438bf634b26a0ca23120134ee69d85c29a7f17bc4944d3b8fd61f9c3c98821097619c45bc4b0f961e1b3a184c1d306120e9a69cc6b50d9d34b661b89009a3311fc24c84bb12b3268c3db412f825e1a8c34e84e11a7104be68c892912b2249469d84e1123e34b40978d3d8bd224aa69dc69f166234e6349892b1a3224a44ac8925123e04bc696c6191a5934de31d86d492b31364360853112b104be2ed858908fe131c09783bf09fe16a469aca51092d04be26383e508fe16241df8b370b521f5c3ef87b50ec212fc25d83f707f6153c232812f0afa138c43a4c4981ca3122699c57d1a63065c2b04d2f8ffa1d9a696c9230d9e1b5435b86b50a6a2e92695c1a5055d247607d810f123934a636786d50d6a346a693c4e10d35346e49185291a3534960d98132951b18d43678a8d0d0a16da691c7930fd5348611785f706861a0c34e4d199246348435b86b51a322e9429a86d49a431b4436785251a31347e29886d08f9f1cfc3e74d19924618c43208ba496770d0c59d83230642346268ec5930ba52c36586839e9753249c2618ba89a3714ec5d24a6f8be629ba68cc3db0761345e48086ad122d34560d683989a27277c19a430d85aa0c32688c219066d2e761958b9c9a1f0cb40ae8364861b07dc14c42fb861a0bea1f5c69b0bd217e41f54d0d844e2fda685c02f0225342618e834a950b0c945424c498422312433b867515060cda683c5d90bd217ec2fc85ef132623244b589910b12245c1df84d501be341c624c2111891341e47f8c4b0b5a294451e4d0588ea1042681c03107bd340629784710b09036e02380db027133fe24284871339157625f84c1090e1b9c3cd855d0dd933f608d81190dd10476509879b0aae1b9c08e8aba97070c1c2398b8299f70f442dd8cf98d1612c267bc7250f9933d62ef83e507f60ff41dc84650b6e198c2c386490b8533ce18e834117ee088465e4cf199d2188c40ac9a7102a1b121f1c7b513ee12ec1f186d899c70c7409b8139022e03441a78ccf048a07fc1334c61846a2fda249c4d10a1a1b1c40987db0f5a20341df85e115e6338c66d84970c42186c33c848309261e8463082130ddd33be4e38a62998b16dc2dc803307ba108c2388cc499db139c3514ceb860a0e9a674c6231825339e34985d30b9a096e16e825a99cb126c4f0813499c70efc2f08ce18b5219d424b4cdf88ea13842c2473386ae03141aa83570c0e055c39987a099bb037c0d88aee99b712042838cc30d8d287650e856c825b132428686c3101a204c40b87b50f5a1f440964cd986820d1c1918321046a08e43cf4cd7911e2ef43cf4cbf9152042465f4cd5912604243ff4cd382121e5251ec4c91479334607b8344999f0c741a147ab89aa0eac1d683a911da1eac5744ccd8e7e1eba599c4c9138104b6286847f0aaa2ccc25e812d0add332e28686c310261eb43ed831d17ee0d040ff80d10b5619d45994cc98f5a1f6c2d885a903fe19d41a380d10935331e3248662998b19b433182fd0cb1330e40987ad092d32b64b88cac99830ba45004cbf915203dc3f44af78906126a1b7ccab15ed06161b78185073132f608480f7100932ee18d858d0e2132e616482c304d106160c28356996f0b0c3cc4cb5849a09aa659c6750b8d32c63cd858d0dcd2bde3f88a1303520dd41cc47f185ce0dcc1cb47658eaa1c2a313c235067d0bce3ec89a3078e084c57b426d85de284a040c62708361fc203ec7a10eca1bbc01a803900fa0204179826c995f120424b464d8c9a1b6a656c85b129e284a655c2ef03760e7a3cec79d0a3d06260c483569953229407b8109002d329e18e8a9d067e08e411a82250f3e03dc4474ca586461ffa651c3ad0752125a640c58d190131a66178c69142532864ba895310be284a62ecc5d0da9327e35b8c2898a3) (ReplayFast.packedGroup 6 0x2c9a6dfc6a70aaa36fa5d2cba50add371e543825e9b8b143c48e4dbf8a2a06cc4fe4abf936e2992096c911122e04b448746e98dd2132426689808dd32afc44142bf883a117422f8dbf081107a60e0839306aa07a415f86e88b9f06fc6d841998332049a201c5cf0806175a6e1c0e1009204e20a5c061029537060a38023029536fe01383e09b7b146c5994c4989aa17846244dbb800e00441204db981d203744414db78aaa36d60dc8db38d4e29f628a89fc949f0c7c1b248a1914229f21a4ca4f06911f9e3f388210fd61e4c25d86710db134ee1f284cb0aaa34ec337867517d92e865d083328e2f064438b4db180a6135c09c4daf8d721af464b41fd85ae0b6c0fe4a41844a29026d6c8cd041222c26d5cb2f0d8536a6108831901a60cda6d3c49b0cea16a2658c58b1961369659c8a648e0b14243824da389fe1b526d0c14d032605226cfc4af095a03441dc8a55067536763a286ec9b370b0c16085c481af035c19a4d99866619dc2d64d87842216c26bec54116c5358615d82b30c5e0a72666c1d3199934f632985990b9d337e1808ae4999b071404d4c61839e0e9a050c0a5014215c260fccb30975301e33886c880fb01f44804b8587ba108c6a4461f8d52187c3624b5f837e0e7a5aec50d167b134c5ab4b3583ae0e9a589c64b1425155e0d58557180e04da494c5331416075c2568585021610f41ef4475837e134c286856e881f138423a8409081e009c02e80b10166337c2c184f116bd247e0df8a97026e1bec413491d8dba286c2b7491b8c36080c4ce48b3821a282a421c13501ab035407186e49083043459e8a0a901f137c351470d8b522c4c1fb412f8d56154409786c68d4317dc35047058d561b1a2b5c6c70d8a10ec281879a86f70bbc0e0839e86df0f041dd8b34862717bc351412f936e1eda08ec7410f5d01f634a8c370d3e130c4d685f915aa17a4459891f125224ac03e8875136a138c1bd8d3d124901f661b85e912561a5456a89290bf2247c4d688b30d3e130c2ec805300fa249c26c892507ca0efc6c383fb199a28f203ec695023a23a456a8929186e17a449585f9135a22cc2ec869f025e24b42b1812b0b12247c18e83e500fa139c2e387e50fb233a4189407d848a307c03e4313919e2a745fb82211239047634a811d135a22ca08ec12f125a210c48c86a7023a24946ca88750d2a210448d8921062617a434d84d9124e06fc40785030a220dbc38284650ad61864336866305c219241cf89e316f115ae3538a0115820b84406866b13ee19245bc4313823a24946ca88750d2a2a4448f8053025e24b442189191082246c490892b0bbe366c49381bf09ae15ac4078b850a0614441f2836f1afa1c1409b8139062611ac08c80e118c22cd43868b5d0b8d15ae34a811d124a2a4448f8d9510ea366c49384d7108624640df892b0bbe014c420891b12421a6c2f78d6112520b9c17782110b122c7407083e50ad6366467e83170665366e08e8d73124936663b3876f0eda1f8c57186f70b86171c09b826f1972091c1778cfc9b2f03740d88b1d963a0cea6cac6951369364e19d83331b23038446a4a9189b62a426b0c5d90bde358458648958e161bb437288d501a60cd2421c923108622546c88c41119d225644a88cf1b2330dc2ec8695025e24b435389ad15aa17a445989291ad624aa44ac1a5023a249451184d9124e04bc4968923108635a444a851509b2203a6b4c1d3038a2df46b44c358d2a265e2fb869c823b288c26184910d2a04bc49688411236248461a887509ca138c48f892708fe143456a8929132e1ea43d787b50fc61cfc4d3811d176624aa08ec3bf0bb616241f28b030b5a154455c85c30b8e188430d8219040e0b2408e4b5781ca2d5c40c88130ee21eb45954b5781ca2aac3638bc30ce22d5a61acc35186d31261df8c48986b17ec2f788b3186a24a2627c4ff0e1d30d61088ad10ede1db43d889a7189e30d26c7c7db1b1b204c5604d8b842216c455988149b132a0c19d4d8781a2039454e88e898c31e1c630877f073236161b98375142531864f387e70976130433a811b0b96193c385470d825e24b435381bf1082246c49086030c3e186c302860716f2233c4948827104231844d288e9073232ac06980e117ca1b9c46a82010e190dbe35387c90faa1f2c4fb89a5136e0dbc5bc4d83837e27ba6c0c33b17460cd25a0c47f0a1a2d026bfc5f909b629fa6bec6a70e421c8c39289f7136e1dfc36c836f9582180c1b749fd93fa1b1a096c6a7025935ee4fb8b6897531dc41994adb87322b6c09b480f825e24b43538ba9101e1b1a13cc023005e09e26bcc1b313a935de0688cce9ae3186c5604ba5974a1f2a4fac9f50b912d765ae8ac09abf02fc08f4b3b8fa20fc424b47778e3a047a2b4c107046a2cea1bdcad5125226d46af407d80a6177c1f284cb0ac601f41fe878d0f6a2e14260407d825e24b4124856b00a60f942658841124211ac03e8137035615a41b384c10eee279c1bd882116d101f64808695049215ac56a89290b12119c097892d00a6091c2ef83e50996246c49087210e461c9c3da87e30fb21bdc39f8551097e170c6748d7107f6121c30183c300f915ae02985df07ca132c420891b124206fc09b87210e461c9c3da87e3136e1cfc2a884bf09820ff433886750aae1594233846b0b86284c09786030d86)) (q (ReplayFast.packedGroup 6 0x243c48484c70bbe21ec531c913138f188c1df8ce090f718ac66246159ca213fc299853d1c9e244430a86a70e1e12ac406881905c20c2c18289f70ea636b443d867f0d2624545bc86a90c92244c2f7862b154a375a43dc8b1152226d4484887300a6099c13782450bb2177c69e89148c2b0c3c255c3a7052b394441f890d199a071456281d7122205c40e984ff052a0a4c4808a63101a27dc5fe83a08527294c1498360852b394c728412d9c82245c729842d0846245c09688e710f6393446680d109fe18542a1810b01f212ac3ff81f1052a285c48089c71225185643d86150c262e446774e578ede39563d88b3299df04b47268175107e24341d383a30616294c67789009ca7393c487818d1222149e29385371811372618583a6825b3934466817501a213fc096487b9c9a23340ba80d109fe21ec096c109021a03fc07b88730ffe390448b890f107e243452083a70746244c56283810c46345c6e4812c9c970c2c4584dc996622904484891308fe133c6e4487b9c9a20fc4868e4b06160bf4187887b120233bc728ce41122d33be4738dad01a213fc6778b6a938f188c10b89c690b31aec42c4e418a5a15047208d391811393e29e852b181139062258e40938f1ab45b589c70d9139361828e4b82ea0e9a724c6bd1c8f057c1b247f58c261fd2722c52d0da1390e36886cf1afa39062968e3f8c5a302271ec62d0d9d2dfe01e83a707460b440598b7e9af705340a3803d033e2b12354c589116223342ee8cf0831732546bd877a80df252c4b68857042201bc6c8877d06e60dd465586ed1c7620643b88d9280df08442d08261037e04ac4a5896d10ae19cc35286ad0d521aac19989250ede266437c877f10262d7c65582e105ce0ba446e806f1426188428886ca80df0cbc1b581830316243c1928e3d11462e5c1b1836502be2074037863f15c901be1478dbb00de201271ec5151b7205aa037c28d144e0a4440e847300dd38ee3538d7115821b1c3108503142536461ad89b706760ccc6c88e1293db27b41cc4e398d2a2baa35fcc6d085610a435f4e37841e0804373473d8c6e18ac64b41c38e7a070a71acbbd148637844014e33844208cc40149558bc22552718c63f0c5e325a717c2910c5e194c30b4d4989c62d5227ec15f09f933e634585b689bb2a941e884dd19f12c5e31b8d4887d70ecc1f54011801a00421f8c45f08c617420c6c50d0d4e1b1c40689f716f213143da847f0aaa204c3d68497102e1f441f88a9705962aec0c6845b006e15bc2b680a908662c5a671c69519c535162aa8d449c1f0ea47074bdd88b22f7267ec03719f92e3e22c8b8e97a711645e94b41898a2d0267fc3ad19fd38b613082ae928b0cac4a24a499bea2922127c00f049d09e661a827899bf18fc66f440f8bf2103a1f5c04307d5336e3558cda9013001c40440118d7a0042581c5db16050afe15f8a46879f18dc1e74cbd821a32f263ac0ff18e9322e31e8c8a9763236c5d84daf8d7636ba1d9c04307650fb602183ec9c5707dc12e4e298b0613c6278856089370efc33e86cf0da2186427f8d35160504762c4847f07ca131c1df85c7023a126a713c4c707ca11fc2c485db077e16b43eb87df0f6a1d843d884bf07f6126c08b804501a2052250cc67f14312e163f6875304d12b2e11c8b850b6d09f602c8acb04fa0b3c12f4e258ffa1f5a711c103045a0d0a710c29106d1387e00d80ec9baf11ec3314b498c661b3a417c3c3043216b21bfc4cf169204ca154c50d16ad02f62c485db0b5501be03780070066009415482ad06ca02f4228817102c505861bf836903e20a62008c161065a0044003842d105e375c1b445e784aa1a5c2f34e1d81ca0efc24d4d1d86fa0c941a545e78bce3472690c6b50c621b3a50fc37d0d72287a507cdf5141d0fa602183e884a70c9412983870695287e1928243019a0d32223c5410da90be61d083a305f2333213cc5f7143e265c1178d210cfe09e42dd85b90952111a13cc009004609e4018827d0b760b3c2c9825e9c37037c57c4a8b95162a5a5edc5db17b5093e008824e9bab06fc6ea4e198f6a12ea5f4c5db0b122fa270bc46b0ae138560ae817e9643176c2c48b209c2735c42b54e118fb216b2707c3bd07862672706c555152e382e33884ba9c131a9c36c4e078cca19ac22080b908f538164d885c29c07229c0848de49c0312fc33dc7930cf537fe23f851b01be2c9a6f5c4231bd537f63c987de99c31b2440987ad0fb633826fdc217067137e610f822d07692dd64d189b716e937ce56483db1be6165429e852b001537de25884af088a0f7a6fac03f00820d3a668c32319a1267e2ed8589077e1eb43ed8af3133e16b2691c66f0ce2171c69184be849f0c9c12747c3864e1f0a6f9cac902161a2c2594df18916031c2594cb3996612fa0ccc4db0d45033606681989bdf0dcc32786da974b06e42878ba4945317fc5144ded977a378400b8a438642290a6f0c1091bc137ae21685449bd3037c28d8b249bcf0ee451e4de58f8e03dc4534a4f8d72293a6f1c893177a377c19087ff19aa378611683469bbf224c5de833f0682087c66a4ddd89fe1b4255fcabf103d2cfe3538b3e9bb712bc25680fb076137664098a649baf0b5c14c4dd58aaa27f26e9c03d008209ea6e8c5ff186d373e3da8aba9b9b0df41d04dcb88fe037c28d8dc98c46) (ReplayFast.packedGroup 6 0xaea1aec10d15390be65fb8d0b15390a6e0ee87f6812f025c4bb81fb97de243204bc29b03f61864213841d0b420be446d864706ba17a448683d30d2a1a7c18e85a104c2025c5fb8341005e08fc0f7834f027630321e9c97b11ea2f8c3f089a50ee22b6403e83d306d60df45d6893687a70c9435c836286bb30dc48642f98536109431e8e3105f22efc4bd42f98c320be434a890c85f317743538261128a23d417c89610bf22bfc693888112e60d744b784d3199624321aec45f011e117426d8409148e0f4c02e42f9928a23d42e086a70b42098417c896f121a07d642a842717ee0c7415581f5046608844fd83b50d210be62ee8b03077e0be43ef89730ec22bac440805309aa309217cc50d05ef296458142ab8d122fdc1198221068220243bc429b85f222fa14cc2ed142507ee2128099084e09fc0fd863d17a22f3c14d8299061a07c417c82ab05ee0264047845d08c6178a155c8bf0c3217a44bd835d0fc20aac17b893685571d7c10682e9054907ee213841d03f60aac3238427061a0bdc1f845e3862219aa1f8c5ef0132023c5bb831105f3353c48642f788222432155c2ab16ee25fc17b8619055a18e417c890c86bb2f8c51788f485f31a9c4bb85fb117e2fdc47a881517c50bde4bd82f7084e107432382ab0bd22dda17bc4270c72178c18683f083f702642138923053a0a6c0fd81f103ee0aac17c82f712f50be631c82f912ee186418a830906ba22fa293c21117c626a4561435d8bf609da184c21115622f8a17cc33f11e90bde2f483f085eb14e436842b98612294c17c428f953e0fa20bbc39713722992038c28f02ee003c038852711360ae20fec22117ed05de293800f051e01c40bb82f503f90ae617b81fc82ef0a3c00782b902ee21641b042b98a4e0a3c03881fd8c7e0ada0bbc527051e01c40bb863f057105de0078a4b05c20dac1f68071044207f41ae817d02ee13fc068890311ce1aa4621485982b60bda293c00f0012149c1478071002a21640ad8995001e0024293862f002925166c78be290231db44cc89a710262a3a30bc81f0db516763ed85aa87db01c4147800f0012149c1f682b9056e088417b81fd11361ae448b44118d2a3472205cca301b21b921f6ca631c6101c600780090a4e01dc0388944871b27dc3a142b18822102c2f583ec8167066c52582d1013602cc0a641fd86560a3c1b18369033601c400780090a4e0bdc0fe421d8656275c147800f0012149c10e894506c201dc0ad82f716da204210ec21d001e01c452582b103360bda158c28f001e0024293817d10b214f400a421d80e20cac4eb828f001e002429381fd843a2042038c28f001e0024293832b00ee01c400a8a530b3a216435d819b15520e340fe82df0562185a10ec28f001e0024293832b043a2db44a68077002a167442c81fd0336026a545c5550315298e32286330029204615b863f1021275e11089d694232a5c488499585ee0ada477c7f11c7521ee06e81b114e5112e367844b0da11b2e0288b428d530d6c4db8aab0669196e18f83408c2b108c50845d18a5214ec604453781ce2352293c15f0d7a23bc54c44ab89b62652221c0e509310bce07182f288030d1c19f832119a9018e2aa891c8057243403181d3107e110c52989010d66333416f82db05ae0dac0eb8911038a2b140158401122a12ac30c8c1d122e2a2c36244ab8d661b543348665122e17bc2fc85fb122611ec3548077056d110633584410cc910062f485d10cd6381c2008d6c8887018c41f890d038a2b141d0406399d6018c216c30f074d100e10a88d4857b26646ec41478c763022031c83f121a018c4808a530745018e03183a680f70c546fd4063921a20fc3598147119a00ac170830b158a22c41d1819b02fa018c014807b0892113c2218447122e0af41498912857b188c106875c852717bc53a85b6828f00ac0bd814703360e8a0a3c83f121a2b141d3412d8c5a1b52015c83f121a04b40a388e7052614dc0eb84ab158a0c14187802b07450a4e0a388e7025a059c14988b1068e08b414b8dde8527244472886a70526243c0a388e71ca204b4485883d120a0d04341869d15aa17e4489849312110a5e1908ca4852b1b7416586d8852714cc4888e4f028e239c72886c1025a13fc41f890d052a06940e28ccd03a605c456282bd0caa0a4c68b834707420d044fd82d705b61a34341868f06421ffc019822d09620a5c3448616852f130c300883d120a1864317862b12261b2c3548817122a1f444fe84030ae62f7448442959c9e051c473812d052a33ac1d383410d1a1a0c344831f06421a7414b865f0cb6185a015c19b068e05dc015807a852b0bf41d341478c2a0a54728812d09fe243c0a3842d10f621cc2938b3d122121ee533818d122110b66e488b10d8220fc48685d90bf217bc4848913077e312443983a707462b141828d7b070223342618d170c4633820a3c2951ca2243c6e488b10d8204b44868423085a150c531887b0bf217bc4848913189221cc271814716fe053243dc4230d8210b42a1890f1b9222c427f8a6710e6039443d8af112260844552ce5715a121ee53388731b9222c448789091892244c2ca887b07d2194c2e64a6388463944360842d0a8613fc59a8693122a1a9c33f890f06160c1445888cd1662242455284c70bbe17bc5314aa5860a233418588b1122a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e345794dcf835a15ba4f4c555175e27a455d4d9d8fba16c26c7c18d12d5362610883bf1b1135ee4c38d7b115536366bd889c999b15546664d7b8aaa31ea6b6c18d118135a63cc87f102de32e269ec2950f321b62695c827103e1dc43ec8d989a3b28c45614b3b88fe207c41289a30f262cea68bc371062a1acc4ad886712fa261c60b8827134a1dc43ba8b95072e27145618d0b81b203ac0f441cd827a0732681c3970ef633be3be89f706b62ad44e94b098aaa256c433897d130e03f43bd877d0f6a27dc1ad8abb13a6045c5848ab481fb0ba42aa8397073e0dac0e0834d0186045c6e740f181e203f440244f3864a04840ae80cf039a13ca670c3711833306463b4ccd83720ba4104839f14e61dec3be878301ce27dc1ad87d113a615c455a88d508d62f9263dc47f1949030e10482e90ece1dec4e9833b072e030c18b80eb18f5332e10485e1185733c4311867716fd012e02588d496e30ba46154b2581d21a9c5b8867916491cce104873292df1a9c28686c710321dc440689f706660cec061831701d61b94373870b17ca15645b44733958628c457041cd839a25ba0c4c1890e6514ae295853d1791310e2cd8c42998b03ec0878c6c80ab0fec55c8054994b03a45d240c1818207a2646c53b18fb002c00a8c7c88bb00e422e490d885e243259ccb390d8929de0ec81c9013505360a684b1004e37da115c22b14ed31f6009880098a3002c00980150f8d310e12b85d298831314265896283d306b40f44267872e31f41334c23936e1c3a60ec1a911292ff627e8c0897bb003400287e8976f2b8c0994ba38a5a150460441e38a762e620bdc17b02fe064c05781e29733004c0058015002d08ee005823a87b70f6c1eb842f002600541d84b918026005400587e887b314f41ec4b7f90220cca5bec0150f292dde08584b296db13f46144b3d8c5a323259ac9911892261a58fc03f00820d22578c9cf13412a665818a5115312b164c48b0313152ac64c0853911452aae4b58aa9947e235a54fc24506d60d2254cc4d51c392a3629d8bc694d314c444d4a6389fe12d2529ca4b1176176c4634a4b8bc217744b44a49891230a22d9cb7b170e22b215cc5b30d99023e04782b880e3023c0384a45811e2912523c08f14c502ce04780b287db023c1f6421d811e087238bc08f0e2d277e0478df2939f023c6b449b9811e33324d5c08f15190bee04782fa9353023c62849a1811e3102005c08f0015004e0478012932b023c5db4907811e241a4bfc08f163d0056047801492f7023c5be4977811e292a4b9c08f173125be0478a4892c3023c562494d811e26824a3c08f139d24de0478aa89263023c529409b811e026a0e3c08f038d248e4d5833287b3042c1ec84b4921b023c5cb8931001631b247ac53f0bc60a4444748db81ca2bf245fc4ad006212ba44dc4ad095e29a46814881816a02ec13d476b8ed60cca2ccc5990d7638ba42ccae30269215637b826a90a3277c5e148158bd230da3fbc6191b1912ae38784ff09551de6645863911c910d62b784350ae1198e4c388ab0a7a14ac64b4647947e23722f1c53f0a5214ec450454b8d72322c3694537864a0d3a198c22d0661124e1f284ba82c305841b244638aaa2aea230c537067511766ce824c88a703fc54e442789160ed2212c47f0aaa2e9220ec31f16350cc6081834686230efc51e42ab83de283a14dc0d31c6d07ee27f8d2b169507d65c786d8812f156c25d408f811e24dc0fa8973012e2204271829a812f118c22e8097011e24dc33185f912c217a44bd81f512e60f942fd88bf03f625dc334830511b608342c485d900a6133c4868d73184625ba0fac08f126e117404b84630cd20c1446d86630bd225ec2fd88bf0bb207ec4bb82ab03ea25fa155c58903a107d60fa846308ba025c04789370cc617e42b185fb117e2584440890d1446139c34a805309ae07ec4bb8425084e107450f89230d9e1b54344853f094e22841a081b311ea037419841f5812e07d44bf82ab0cfa1b3a155c46308ba025c33185e912f617e44b085fb117e07ec4bb89b50d3e25bc26182be83eb07ec4bb846308ba025c04789370cc617a44bd85890cd20c1446d85fb117e17640e8c6a719e1023e04b845d08c6023c2fd8662811f0e440fd8977012e117423188bf011e25fc33185e90bf225ec4b0890d0d2a0aac34f88f5098607444b981f5110236544b782bf877e11fc2aa83e51a5a12ea0fac1fb12ee0844231845d012e198c2fc89610cd20b842ec81f483a3118c22e80970cc617e44b081fb12ee2934271896f18922202047c90d0d8222fc0fd8977012e251c428845308ba118c34a86a7011e23d410886630cd217642fc82e112c207444b9849312de365444081f580a606fc58641d188c6117404b86630bf225840fd897708c229344b78c491102138c2c1857d03a2152a04cc1170981023e04b845d08c602644b0808f0bd2198a04cc6a70d2a07ec2fc8b31153e0afc57f897312de130c440850d1ba9023e0fd897708ba025c23186690d2a1a7c261808f01320e4418882e1117e25ec2ee831d0bc622040298c1b0f661f840fa8bf7068225bc0ff80d117b10aae04b8099011e1174231866906220aac36745e3917e1a9c34a81fb12ee251c42884531b2a2bac4b7849312e5117e5d18ad087e30c7c6aa43d3846a2d42114c2290052) (ReplayFast.packedGroup 6 0x9ea0acc9f702b1061610f822d0ff505b64fb87b516d206144b541598f6a1f8c25d86710cea1b7454f85c680cf06e42aa83e500ce209c41289a50f261f441cc8d15098212ec0db877680cf06e42aa83e5039a13042a884bb1c1a19c4243837506e62de408f864b0e361c7c396878706ce05642898067086a05b439d87d4839b06e42aa87bf0f6a26943e483991a2a14140db843506e6284c6ab864b16f106161f28e0c81830ed4371404b902a130c02588b5127624fc34a84e509be24cc49c855508fe0f9425d80fd0181012e0c281cd0095114e4f98c0315ad10ce2c483bf1a6a16b20e6c69517ee2a7407981030276073400b41858096205434a843309ca130c0c2855508a606344c9896b11560f940dc850f0dea375a0c2c4e50d2a130c229818500fa1acc1b88555182e20943c98dd71cb606e46e24433863a0d0419f80f30206041c09d8805039b07bc56b4185863a0d0419f813b15ae07bc6b6404b902a130c02588eb126a24bc42288b5127624fc34a84e509be24cc49c855508fe0f942ef84bb0f6e2e34060cad51279012e40a84c30256012c47c898b12e2253c42d88c30d2a139426f8965130211fc1f285df086626343538b25018201f41b883150e660614560870f0876141c0e68b09010107362c7864b0e22185a0c2c80d10321dcc4d281848183130c4618b25114a03040e688de964b146c59241cd864a130c03881cd01e2045c090813b16e6005c3db8075136e313c0c0443389be260423f88c30d2a262c219807d0d660c5456a8989161308442c489e99a5e2b0a323ca3f0c7a1ad435b86d50a822e62219c8c3131613944b285df07ca137c4c084c30d72230c34a80c1147e237a025c8150986012c47e88af0d2a139426f88f111ee155423f83e509762b54134c8f711f603f61df8d2c8097205407e804a81e30c9429b8bff0699030619282e90412191c5d6836b069a0d2c08b824504d22dca025c43309ca130c095869509be23044c2898712da215c4a589630aaa0f942ef8db51a76228c325864f009623744e084ff01e201f460b8827134a1dc43ba80c081e30c940e680f093831a9c2aa870f13fa04bc40b81ad03821f4450984670ad9012e2aa86a705d208242478375009612ec2608679090e047c199871d1332204c2b5404b84121efc3db87710ea626dc4e9826f009615aa134cb2904d110ce24889c109ca27a458484331b1d2c26248807d031a345a4f4c18d132510ce19284c308fe1a5424883e50bbe375c69d87bf0f6e1eec22d864b0c9e26944d1873f0d9606345848d1512b6219c6bd88e50de22e345f389910866125c3bc85ef0d0a358a323c77b0efe1ed43a68b7304d2045c122853681fb205426180fd118e1a5427284df117623042aa847f07ca12ec56a87b713ce23143ec88211606305c30c8abb00f903f640a84c301fa191c27289e90372137c4b688571296258c66688dd0c7a27ac55dc6b90d9d27ae62a807c93d3137c451464789861a542728d8d0922155423f8ca51152177c1f28dd70f6e2b54729454b8a961f2c4f7454b86b6268c59544f3947e223a07ec81501fa152c03e8c17104e26943b8877509be13ca2a5c5550d721a5432382d506d6123a07ec81509ca03f2247c2e91a0503f6261869501fa01f41b8854b091e00dc4f4454b8e6625a44718555182e18f46d18b3a891f0c541b886b3182e11fc413881f0e2226943b88775075e162456a8b95072e271456189751a1503f634a84c30d720b541b580fd006e00ec01c886317e621344f385df1042348c54b40fd8d2a0c946fa86b9154e0b541c3809b013a0dac261854b12ae25e4247855501fa33bc061454b8d2a1ae416a836b0a960ba41cb877b0efa27dc1ad89d30ce62a5a16ac32506c60d2c16a8e2a8a97152c4a1895f13d5152e26185df07ca34ec6eb845b0f6e27ac4d183a9194634b427f854a8c8f137c35c8646891f124419286b9154e130c471869509ca01c439c855508fe37d44b4825d01360d3c08b812102762aec6368b670f6e13fc29685411346123c00584970d220efc2ca898e93d71ae426186950866235c2ef8e5c886711fc2aa83251bea130c0388739126e097404e834b069e27ac1b581170276193c55d8b670f6e1ed44f384ff13461f24410856d0ade125c54b8433035a355a72ec8d707ca375c3db8ad5171a2382728c39707320bbc0e14777890e1ddc5f24c6787560eb42aa84ba830b1acc18a8b9518ce06140e18371014e0e5a0fbc1f71ca1396e45483e51139396601b803b098107de1a981f706c5394e4488899105a227c451889d171a229a728c35306c60b5412e4e4d8466005a720c2e911bd38be2aa8a7d837229f270ec463130d385e174839e9adb0c746fa86b9153a03cc0818c6c938335b446447658a1e03a44e0436d8ee61ff41ab83590b160db43b28288836f06dc70b4df385de2f920d3c1a7036a1bb2230ce3708c1377e10489d30c3e0cec5f8c31706322fc268ac3751a29375e2aa8d5c87cf115c1f34dd593ee1ed41d58e0c97e700dc01d8b7288c311841994295852a284a5eccc17125913ce06088c081e301c407884f3030201d440240c192da252c42b8925062a1acc1b88b95158627141ab8397041e03025c6c3bf0fb2268c1088b8c973f2e7c4e241e983d20e5a5c6c5ad171a2f642c5858d17e52e361df87d91346)) (q (ReplayFast.packedGroup 6 0x1e4c3a0806481db31cc1a1401f803e35ba032c4cb0bbe0f9460f401f8096007c4584035901a1b1a00fc06501fe012c00f8035122e239c4498107133e196c6514035803e019407f8401009600d2059c21d02021a3c34384890916123c1da83d900ea002c14883690166075415986190066298c3614035907a2414485883f122e239c35383f119462844413881f134a26dc5d683971a2a1fc446682ef0ad238ec489401f80ca012c00f883d120a242c48b871f1125007e03280ff09221004025812b02ce0404076836b06e20dd41b98ca3120a245c3538555028a233400f877b0efa1dfc4fb835b136e1d3470480350c3e1b1c3628a650a22140c30c89130f3213742ef8908828b20fc080821d091e12bc2588e4f120e0a441d88361004e25440b88144891f087434786870912122c1da836307b20a44005401f9216241441e88cd003e385c4cc81c1102638ec30f85f081db03fc08080650802012c41e89051216245c35387430aaa209c40f848f134a26dc1cb8d150fe21b1c36282ef09fe14442818e3b095e12d40408913091218041ed401f9216241441e88cd1b5a274c00f80ed0675019602588b101fe100402580650ec601f4651872d11ea3064448810714f20d1c4fd82330fa523d660b8c19104e223c4d28ae08e5b01f45a2868f091235545948827134a2b844658c850e591d8e47381070cb51d5635c868f0912122c0b188f505221b4c32288a082c70d8c0b1836880cb03fc200804b0eaa328c3b188930aaa328c0dc8d8d0efa0d6c35c83711216241441e80d700ca35ea6c6c6b91c2e35ee51f88cc8eab155424788cd1a4601f460c8755112527c619589f0933f06e44cf40ff81fe35be02589029a6b1b3c2968b3c81ff012c07f88b0974b143c0dc8ba4979b03645e6499f87321df40cdc9b71ae903fe07f804b133e243a0b1c19b02c5267e025840113c634d4473899f13f326bc48a499f8a1e1a7c35186830bde17e44898909133e27e269ac1b901d230c45b88d34971b13445c64d1d8da2112c367852d0c5a207268bc8cb147e333668e8bca95ff17ac57f4cb787d23332652cd7d0da21b3c296862d179125be36886cf0a5a1e163168bd088170cb40ae8e21002503fe025890f11261554262804b01fe328c2058ca30ec71ae472146718d720a441568ba30da503fe07f89170a1a2da4611881e81ff19c447380ff068e0d0418f829700fa08cc35987851199102e68b89170a1a1a9c1b983751216241441e86c713fa204c0e087ad17ca1c2c4b78201041e38dc46a840b09062d62338c90b120a20f433842f1810e1d8c17849f98aaa27e25e9c21317a51e163c28bac98ab02942b9440189be10020f1c52903c510060258401122126ae2f789aa8803012c2008902974b11fc48e86b3174a01f4358c0d10cb5100620084c300961ac44498db7122d1ac627284c311261ac4651890f12121ae42aa847f13f232943e588e713460c7c5f9834118aa244a358c1b9120a243c484850f0aaa11fc2b7891d0f921f543e586af0d621ed44fb89a51346375c36f839d092e0f941dd8cb6937b26f4387440189be10026b6c02d07bd100602584011221358e5df898a9aaf10ec2758cb08803012c458804b0802240a666c6930bca3332200c90f0802278e0c689168803243c23f84e51212130c2008ca30d722fcc48989e31a2f0fc447349e3877e178468b440182ce355c07f8bbd0682100418f829700fa08cc60b89e31199355e2aa890f1216241441e88e70ce319c42478d3580fa2334691c6b9147d34762a08c889a2f1b3c368861909fe34d46c3425b8ba617340f7825a9a1708e400b4d0383fe16b2677c6d108961b3c296862d185133362c98ce70ba600240f78aa08157190c55d40a7814e02aa4f1c9e317592f4e1e385ac8c1b18345e94ca386e22402639cdf7006612c2076c317063203b2627c28d1c55109e35689228243085c19d405b8aca0fda025c04b1445016618e80590242313a02cc05b00b200f40838343043e08bc2138df698ab034457a4c4f820e05241a18e23007e087c6fc83b1096104860798121029129ae2fd8a6a980717ec53f4bff912236d447f4b4582022d1258fc03f008202440498b1f0a6e0e2a5f9c6350d9d2f9e45289e98a360a2c40c870e92470c544f4466f8ce619bc4914b9f863a1a544f9834b1717045c1228b66933f267c3e649f9898a27e20acc7b5013205625b3cb2109960f946b74a8d87321dec3be89f706b62ad4199472d82021cb23adcdf518d91d5e2948a8c8eab040429f89490da11c7e6ba846190320a2e4d2877108c101963ab835b0eb60ba4104848f13a60dcc5f2831700ca0a2a00fc20905d2385c0e0870b0eaa007c40c861f0e3d007e00087710ebe007c19d4b2b841229c45d64b29982e23a2584c987161220646ba4b098ee226944b68857129611860d380d788c20c6406b41a78fe2069c1cc8df3073d2b5e21a850514252a7e2c485dd19d11dde08b80f08e5b14fc4a486d28e3f29942f8401f803e0a2a2f8cd150fe21a9c38786c50a22140c0408a130382385a033c4cb00cd13762f884dc815702ac2b8403585d208244e9826f06760c5c18c80351c3d1b8e1708b8a83ef0c940fb4671982e209c4d28771172a1fc468a8b9f1585185e2a98c728a2734745ca41cd890e02fc25f404b9a9e012a0dbc5fb05f6) (ReplayFast.packedGroup 6 0x1be0ff890f0d2a0dc403e836b130e0984584806f0412228c4c188dd0bde18e458585b90d0a0c1c056c03f03ed02864418981065e261c10e890f06e201f4192869506e60dd41b5896d1296215c05688c104a60d3408b80a113321dfc4098b5f1aea2b0438782e11146186427f85110a060a6446e815b0452031c08a42998c3e0a620adc96d10ae0bc404e817b02b625ca050c883130206fc4b6894b10ae364c1998be50cf21ba42aa84bd0f7e1ed437d87c9014204da056c9870d4e25b44a58857161201bc0368767133227dc3bf8813158217c43018b7880db1a9c0df8d9306761c1c5f280e119560bbc026877b0efa1e0450089f7136e1c3c2b585110c3e180c03686d90aca02b2201c999102638ea10ec6a712da252c42b8c9503161dec3be855313ee0d6c4db86db15821c3c301843b0f421e6c6c98403040a085410e86ee8807063c3cd8081040e086410d821d91aa034c68d418f8422082404040a3824e298c072821d12e2253c42d898d031e0dac1b8837506e6244403e8695064a028c0ff85a511860d3408b882311be085c102821513121a842618b570a2e2a0c39181330376100c44a4a83936e187c54148238d2a0c941a6811701ca29ac0228605114a302c28d81310d521c8a302c325172e337c7248b988b4b07fc42e885b129e25c410882091312237c2f786390b721a141838be6814724441b8807d064a1a541b580e515a21dbc5718403037629cc0518c870261100e4cc88130e1e146c4528507158210ec30c876f0f621d9c1b8807d06e60dd41b586a710b6253c4b880e517ca32b430f8d710c0a237c4c480710bde11fc51e87fd077223542db80190d0a343c00b418f8d4e217442d894f12e203944de8b29118617ec5a28c4715a22f0c03e81ff0cee24440c788df060207a44c582c307320e5c0dd81a905e237bc40f8823136e1d045608d9b0c3216941838d6713110b0e353877b0efa27dc4db86a90db62b0428385170c96020410c8a82831f03945a289110d2a2f0c18b8ad10d4e216c4a78971042e100c10a89890d42130c5ab85070a2e1e6c30f880d103227dc4d286fb16d21b6c1cc8397031e0b0c0dd8894968b1a9c3b3899913ee1dfc40986db07320e5c560870f058606ec0d4843b0c06141c6564b29937a217442d894f12e2039459588db11be311c568807d03fe0844488898915ef17bc31c85b90d0a0c1a4dec8a518161c4e28d89bc860f24dc183871291b71a9c3b3899913ee1dfc40986db07321fc46558ac10e1e06a4385843b0c06141c3c3421d824e298c5ae84d3037e30cc03e821d06d6245c34a8325069a045c46d8ab58e421ed470e4a93808e04e2531c17114c52a0e1ad86a9066a141c6414a798e821c9a531c88513d70634445412782e2049c4418981037e27ac4c0854b1146037435c81bf147e23745b8899f918224366a7890e8a971ae468e44f585d20824538839484ff12042418156824f05c4093888509ea237c3238a3f0c7a302c35c86b70d6a1b544938b99188e0dc418a876713321dcc3bf8ab7072a09fc1708b9a89eb26ac442854b181624341b58371122201f419286b90da2112c27a490d81ca262410b833b13321dfc1ca82e90dbf1bf4461454b82ce1b7c4938371062a1acc44280e51312085c19d87670ee60d5c55b82810dfa230c374854a8dfb353c488454b81ca085c19d89990efe1dbc3d88ae310b625c436082e918f20e540d486f10f8a11fc599843709de1482201cbc308062b42093c127037e30cc03e86b909a603946ee854a8bdb1ae472186b9064a09dc1b2815f1afa38f45d844f589ea151213bc6b9133e01c434a8325172e0d940af890c843b06fc07283991a361dec33986fc83d317b412a8276824f05c40f4887306e201f419286b906d60d940938b97043a1ae44cf815f18f9049e439869510de049c4358db903722dc44d6886c824f0dac439837100fa0c9435c8695154e343c093834c83d305c4531887503d22a4c4e241e9905221e443f80eb01b207a44138bae83d30c540f44a6382e2298c10ec21d10d5298e35c89e39afa1b44367852d0c5a31f24cfc5410c8a1b4a4a8c77b13ee2ad2483c07d11eb1ae4368481b81ca2cca314c4d31b050f562fa85bf0b720f54314479984720d1a2cdc0d91a260f620a4c5ed0b36052213ec00904f90cc652183310ec728e400b427d8bee09f20b8c04b02e2244236fc6b90da214b42a08e3d17310af615e89d082e305c436f801e8e5b12246a846df89be2d520b8c1710096243a2b4c569102505c60b8804b13c515a63ed87ad1a9a125a0f4c9a50ee21dd40f445018bb6126a200c5950c6216e21e3c0eb078e2a0c20044dd8ab2373a0f4c6b3172a07a4561440181d634421f8c6b300c50f6606c8af684a32b0c40d8c1683ab116c22c86de82e3007c0258903121e075447381711bc6328c5aa84c3045715545d241d5803e012c0ea88cd16aa243c26184e5121226ac4898217077e2efc48a858907ca176c2d68dfd1bad08762aa84c518f50756025801f03aa2d520a4c2510ba504a66d081290291075648789031216241441e84c309ca24242aa847f03aa244c691807d0d660c5460b881f1676268c388850b0a022bd407580d9196107562fb8bf30d0a08aa0b8c31f14860d0471180f30ffd007e00f804b122105166548bbd1c9a0d1a07fc8251046))) (q (q (ReplayFast.packedGroup 6 0x8b440686c70a360f54435422d8fc62cc456a887d1642221a08ec5db0239087e2c485dd1825075634b8b1482ef05dc113821f045a1e7a0bbc8ad046608843de401183aa0e44248817700222632231cc0b073105de23181d502ee230c1c8849100de23e40b888851bda26f20bbc391092201bc0ea88f908c605c44428011131a1a9c4de816702ee07541c88491002226340b8888508c626f40b3806f11f211d40ea88df0722124403788f904422fdc488417785d22eb40bb877d131226dc36286190bde11d41128aa288eb32a454e8910881705740bd8e15019e01dc343848d0815118e1c8849100de075447c8371124e0c7c488836b17ee1a544f98a9d069600bc06381ef002d0b1e35c8a3f1195087610e88aa85531f44635422b8c7217bc2df8ae5057600b41ee41d58722124400882c700de0aa40ea831d122d07561c8849100220b1c0b8888b03aa08a603e83710a8a32520eac3910922004416381d5119205c403782a9111638d44558229058e0e44248801100de0aa40b8888b09a60dac48b8695069a0d2c08b84631156037c55a8afc83ab0e440b88491002201bc15482c7111608ac03e81d5115611d4472850b0a6d11d623a8bad0a8b1dec4fb8bd88a6f0cfc1a08bbd005e0884401450b977a0c8462c880287db0cfc1a08bbd005e088435f422b87221244008806f05520b1c0b8888b08ea134c0df831f0456143c4558463177a0cfc1a0802f01a2200c1f688e505d22b7c08b89170d2a14da115c391092201bc00882a9058e05c4445847504560e442488011058e05c4314888a88eb0dac1b8892d122e0c7c34a834d0696045c23188ab01be143c57e8cf70c51118e18f8c4d067d0b1e1c8849108c60b1c2868c230f950f4e03883d3139a042407b83b681c7038c5494463802205c44f543d5953a2fdc0f78c7485530aa40b8887106e201f447383250d2a0dac269834d022e0f543e487b508c50f5647f82c78aaa11d2154c8ff0a1a1a9c0b88871037e134c031421d8212200a052c3bf0ad21b0a008c171014a087400882a907aa0b1a26ec69507e326b446142c78dfa0b1a1eac36b06e2244419bc07d063a1ae4527833706c50b1e163891086f3151416ccb9b089a10fc16c89be858f230c06f81b102ce0b1c17483950efe1c945778965068b17e461b42c7863a1a5446f833f14be2a740178113018e27cc1a782db177e0972154c011043a05c448888a50d2a0c7454e8bf7177a0aac65441d58a1e037c1b881d48453143c06f81d5837e134c0ea401d9a6e0052008c0a5037e134c10e822900220dac1b8807d149e053c15480df0a1e0b1c0b582e90e6e1cd439287ad0f9604e400e849e866f2a74064834485530c7c35c8363149e196c064834519aa07c419f4011837e134c00880df0a1e075663b83f103a900460df801118a601f20a3c3370d6e1ad40a383d48023196c06886b909a60cdc34a89ad097a0aa406886b9053e06fc26984bd05d20e743bf81d50e4a13fc09986d3022e0c7c35c869517ee0d3c58f802f03de08fc63686310c82004400941d58f061f440df84d306f2075225eccef11190cde7218892845308740b8822906d60dc403e86b9063e293c1b1833702ce196c064834502262334119833e866f0c7c35c8363149e0cdc0648345119a2e7466a43458d2a2fdc58f802f03e231b219bc31f153a0cdc1a242a9837e0bac1778adc8453029410e8229055211b654a8c94855313fc154442582121ef21f8c77f0f061c943e88c55027108a6114807d037e134c1f8440194860d1c1a0822d044e0c8c3cf43d591262e8c36a43798ab2137448e87cb13462cba114c6b109a618a43e487cb13ee268c5978a9683ab134c2b986170ef61df43bf89f713461c942698c7103aa04e424f8c6f075208a219bc8cd0ce2224a163c39f137605aa154c6d10d722e9a114c3f3045108ae3ea89a5192908a623687a50f461e1c38486af0c99015e6a788e68037006c37f401d803a015a10ec0a500de23e4269821d1122037c212421d80de333465240a582e201bc4388885014a085443586e9045508564f18bab040b150469b41f780a209ba052c36b10e61a5418e89f306960d0419f80c703de00bc40040a18d72003436786d108960ab431985d5002501be0b8806f10ee24ec49c84d301420aa44a040a180de02940504125858e1712050c06f024a01bc05086c102e224ec49c887709a603944228935040a225c0fb8919062a0ddc1bc83370ede2b8c3d887d105d61bc43d3881b09fe142c43b893909a60bac71681a51b6211b4544420581ca143c55241f78d7201bc69a88f482b7395c19b40a180de0284052c125042226ac49e405789a6127c2b98139014a31bc1f9846d00ae1c0c3d341278bee1002050c06f02e221dc49d893915a21d9c3b7877313ee0284092c8b50147353c48140a195c6134c0728845125e0bac05084ff0a1623d448c86b3062a2adc36e86db058a1832050c0e51ca901be0b881270146220c4c08857129625b44c381bf0d4e08741b5837106ea0dcc487807d0d2a0c9405081ff00de23041298b1f069a045c0ad88dd042e081410a89830d42130c0928be5112a1b9c3b780d3176d049634a807d064a0d3404e82ed12e62804092861907aa139a0adc695064a0d3408b8a6b008a056c45180dd1aea1ca4098415b864a2e5c66f8e491039) (ReplayFast.packedGroup 6 0x2d5c27f832f06e21afc03e87b310322ba456083b90c3216dc67c82930b7e1a142ca859708f211c42bb8bdd126e13f411d40d98bde312426a80e504ce014c61786fb04d1030e072898f10be099a035c06b02ed027e353876b0d8e19dc40987db0b5901ae008806b10fa38e4484406b8d4e0044248809f08fe131c03586930bd232dc34d84e303cd01ae353847f098e047c00880d9122601ac48280c2823f115c22d845917d9030e41e84c7164a1a9c00885630a422b0438785170a0e030c04086030db6209c41289a50f26061c2a2891480d717bc2638b250ac60dac6518873122a242c41e89051126138c2ef83e50d3619fc33e806b119a01c44e58d0f046e1ffa035c37506e62c9403581f70efa1e3c70b8ab903850366353821114a60efc6c58d2b0c42186c632822b16d21b6c2af89050d4e08441df8d2b18ca362c30d8621098e11fc6c480d919b61e6c6b4871d07ca047c389422b877e131c23f8373122a20f448283e501fa12fc30b84ba813f004434a8e391766027a0fbccdb06b626dc5ba85171bbd079e43f887910522e4c44385e1077e36246c58cdb01d60364310861b19621e6c2d688d51c49027e43f882910f227a443586a70022158c44485df07ca079c2d0809f0a422b0438785170a0e030c040864b0b1e316c36d40c396562f1430f8bf0813f17bc444887f10f220a434a801106d60dc403e8325013e21bc31c8b971c920b4c2388c7c813f177c1748209013e1efc3da875303ee030a04fc36b07ca177c263847f0a8a12fc36b811706a609145c285c880d70824174837506e61a9c1dc83c1077616dc30c8ac10eba206403589a5013e385a0f3c3e50bbe131c23f887f10f220a43538b93110e10cc1df80fd0a2e362c6958545097e186c6f7861682ef1a9c00881e7115e08ac0f588bb11621a9c40a8c37118e17bc46283bf0c9a16940bb888c84572bac3068b310d06231445d8d55077e169444641e7977e079a105c797104e0fec25c8b6883cf08b4095801103ce07ae27083eb081d079e11681eb17de239c2f781e7122a1324353847f1bd2124444989090bde014c13489a5175a0e5c46682e1046a08aa0f3c4c90d4e11fc6f4837306ea328c48a890b107e20f448289091126177c02983d304d223343a982e90416079a134c7970fda206467a86191581079e4d286fb0ea632ac0f3870b19fa210a0f5c22d03d6239c4898a53121224541df85c500a6132423f86a707ca242c48288cd01fa0fec1348b730f1a1e5c3c7807d13ee26941798cbb1bde1aba134c909077e162438385a507ca01c41fd84250ad21e3a0f5c22d05aa0d8447888fd11f60efc02984d50bba162447988ed0d4e124423f83e504d20fec5b9878d0f2e1e3c3f189f70ffa26941798b211bde07ac357ccab19f90d863578695186e176434f84c30dfe1a5434f84c3186e176435383610e351bfe34a896708be014c47082e9175a0fb637f877e86c30e4434a8b1f186e176418e86a706c225a42c48cf111ae0fb40388a9d0e532ef4669436188fe1a5434f84c307222c7c61b85d9063a1a9c02983bf0b8a1ca41f688e307ca03f41fd836116e51ca618e869502562a745fb80d1181e07bc3bb8ce48e3711fc454889d114e396c38d8053077e0fec1b0c1170c521e3216ac2d511fa23c426a805311f60efc2ee858909220f9413483fb0a8a1e3436b8d4a85ab0dc403e836b0d2a04ac4f980cd064a0d2c16a83610d76313c186471b88fe22a444e8e5b0e2703f425f422d845a17bc0088c370e3508b611688150d2600445758872845b08b44738011166208b4353801110e62bac3418d550e0f244c4848713112508b600886950e0e1a540088aeb063a22241ea8117045a0d3a38dc60d10e51c4e1df85a48e071a54381870795d621c2381c69515d627cc444811707a910de0d48c9c87271efc3d9847f099212ec21b855b0725087645580f704391bfe392874d18211bce3d98819158218646f38a7a8d7f269435f4521901a20644fb89a5030e2da222fcbf7153a08cc1108de4879736bc7238c968727148459942c388be2f0a098c1bb195601343bf87250e9a30fc098426781c6236c5958bc315a20c5c10782c307321fc46558c1c81c71a54353837106e60dd403e83250d52145c283826705de0e4c5f28d850f12163c37f80e50676276c3b78ae30f62132451e80e30795099e35485070a2e0dd41b986a70de606ec5f28d850b1e099c37fc20f040238dc46a8895090634ba133c0e50d4e0cec3b7876d13321dc457186f70efe11fc264871511aa011c5fd82668de70dd41b980e5073e29cc3be877f041e08041ad8725112a132463c46a981ca1a9c36386a910321df435fc77119562f0c63f8ad0884b224c6688cd516a105de5de8177067e0d1c1908424830f1fc41cc81871ca11ac618f86268d5f06c438946a1994e229c47080711c062a72338c66b0cda18b432c45a588fe131c2d2464d94ca188c40987db160517ce2f98635129a16da314c7e30b122f6c59687fc8c2f157c2ad847f0f0e2e3c38d8ab91abe1bcc3c7460d89c60c4a2e2ca650c4608346ce45a58a36330c4ee457394861e522b4c7d91a0515662a7854588fe131c249450b8c6a2534537448d81360b7c3354475869e0b6c122825d023a07bc6bb43d596621a7c56a887d0986221c1f280fd16e508b63538695048a)) (q (ReplayFast.packedGroup 6 0x38e01680e304cf17ec126cc371225038e071802d023b17ec61b891681c7099c08e8011005a08dc07282611a522cc45aa897910c6255c4b484c3077e336c0718a3c823b093411b802d0022098459884c90d4e03644848b570a0e039408e8af500722414071429380fa0c546978c4684ff11fc57a823b0f51099e133802d1a9e00b4134cd291229099e12682670d06239c0168011166224243268d651199099e4d6802c849b353c016423b87ca1ed45b28628846f00440168d490457353c43941878ee20cea0aaca511605030e2638af4805b00b44d580c3002200b446281550256061c45780e504561dbc3d881eb062222ea115cc4715a201f40a985b2830f030c0c381c3944622c20c3c0c3002200b40e1888d02aa04ac0f588bb030e23120e1c53918ba0bd20c3c3bf09aa06c406f8a610f661bec099811711621a5418e8815069e231c0bbc245023905560618011005a21b427188c5135e231c59888bb14a6138c0bb869e82a71ae455d81c30c661b442928c2882a304ac0f5412d8daa1ad411540c380222cc406140d58b120932061c02d135604b4008802d01aa030c11d807d02a208dc008896704222b443b387730d660dc418a835506ae1dc4426895f01ca1b042b184f5050206a40dd86f106ce1f14398827f124616241f3839282a300b406a80c3025a259c1088ad10ece1dcc11d807d0d660dc418a835506ae1db44d3876f0f622b8c426894312be039436081b102a605540a8818714660b9c17786f10e161fcc13389af0986270c06d85190dca0a1c6344267842225a452985890a4e16b430383c4847704b4008802d01861b0435c806b113a06c45558187818603540728b70825b030c008802d01aa039402984d5189212444d5818700fa0c545a581a502561b040d8812d114d061e35c8186825b14e415740d5805a26ac0618011005a035447884910476227429c82f50daa04b435b863b045908ee095816702be242211bc6c11556235c35a86b7038608b6009800b16f9057e34a831d102a2a745fb8c0f005e07bc11f8113101228fa06ac011005a057c47d8011045a01f441c88ed01aa232c51f81c3191103561b886b3077e178402984d50022158c174820d12aa1d243a587510e9a268c3ec87610efe30e42d883ff072a318c06a862503761e94237422d877e178426a86b900d6224406f8cdd0e46268c3ec849f14da369a115c6b717a1057e095815f12261a5418e8815030e2a745fb8809181e00bc0f787c682bf014c09585e1077e057c0a38695063a2a745fb8815181e07fc12281ef04d632fc3a585891c21057e26a815e83cf1ad435b88a0838714d432286d482f30dac65186b9063e293c1b186d10d9e112c27b86131811057e06f8cdd13c22bd2061c011005a057c4d580c309c638e44d78909122a177c4898211077e16242d687e10ee20cec56180e900fa01ac44940c3805a057c4d5887d10fe21e44148011005a12444438b930bc20efc55980c30ece1dbc3b687b1134e361c2d685870cee19d42c488890d2626bc2f484c30b36125c1e38d5707c5030e19d8ac31b72030c03e415f802200b4248815f09c605e42f786350d3625346a04179805a004427189af1c7224540bc8010830f1b3c368844b0c5a149462841799c7224244898aeb0bbe05de23f84c70935057e008802d092221c40af85ef0c6a30dc4a68cb7159616e20afc01110e6221c43e88710d2a2054381831d11120f5408b8474818721ac035c53911e900b6008806b03d6030c016806b1116232448b849112d62fbc59a40c3802200b4035888b119223fc0f5896b122e30dc06185ef1321030e1df85e100a6135434a8815186e0c744c98d07115614dc1f288e507f60ba460d879680d700440168e39122d00b6008817700d6030c45886951a4e22ec26a8b5709fe2c9444680e50022124434a81870bde1a6c1f481c30b261bcc2e685d30ee2195c3298041188e2b440f381c700fa07fc31b8aa10b7630a4018802d02be05e20e1c011030e1a542f7869b117613545ab851709fe2c9444688b710621a9c46381c304562b0430c81e70ece26644fb877f0db61b8c1cb41e78bde311c568807d03fe079c2dc422b901a20643da89f7134a15146f786db0732192c0dd8b8e8387231c00881870d2a17bc34d88bb09aa2d5c27f8b25111a12441b8807d064a070c560861903ce16e42db803307ba07de2118b1683cf1a2c2ca8a7508e215dc5b641c386d60f9426a880d10321ed43f187710a8a2dcc5e186d7022e19dc5a785ca830f22ec26a8b570a0e039445e88b71062231457a80e38f661eb43b8881317862b445608a651ae20c5c18c82190435030e03588b1002238e4436406b80d62cc4008406b82ee01ac5df80c312be250c426896901c608445298589030e2b443b688db134e1aa424a85ac81c7213c4a1884d12be24244f4889d01ca259c07188db1656311c56888d700fa07fc57b418796ae141c28b80e50422294c568876f11b6204457187b106e60dd430d8c7918d1030e19784d51892014c0c380c31226242c2f78915107a09a44d287710d7e0e643f882c3086d030e197818709aa1a9c06c80c2830f014c4ab85df0f55036623f811e818713545928c4901ca004406180d910c622a423f818711b62cac6238ad111c601f40ff807117ba2bda0c3cb251152218c34a85ef0d36) (ReplayFast.packedGroup 6 0x126c46041b98c4213b204fc6a70ed61c3c33c823b1019014600889830422258c2f0801f00a6252c4b688570a1626142f48003013e01440dc409f897208443538ccb11ba252c4b6839100de158c00f809f0c0216643ce807d09de0dc418a8ba0813f0e44037856312da252c10885e1097213b43538ccb11ba027c6c58d2b0c32186c3ce84e909d6207423a86d8813f228c27f894b12da215c2b183b90786027c18b84e910390c5e3ce851f0b1613d43e0409f88e218fc64c40038bc208443b5809f0e1e0c5c18c83c31032000c4d287530e8e1fc465a450b8022258c267801110ae25b44a5896313060e440378563012d13d66c988d51a5d025e10885e10972014c6cb84ed128a186c1f280970f3a13ac25d87bf13ce26943b888211956364c5f28b68812f1784108809f0ed61c3c18b8319101a383c3da809689db19e45bf876b0c3613b43ce44b98bc20ef43108d8a896f0d1c19f83211979128e3118cc081e303c424dc0111219125661b890e84db188c6d240f1802223dc4b189871306243c00f80111182178435380530d2a205434f898509860f4c1f288dd19e6228c0d88bf70466088440280f100fa0dc44ae8adb0ef608ec25b815881e31a5407880c71539035e3408d9e81031a9c1458819104e2b0436387050db610ec301879b01ae26643bf8bad010106d601983b080a317841b983750516142428e88191ae209b43828a1300a206d4586447588e2331a230c31500f90fae36b85c2878b1acc49140678a620faa00fc067078a007a219c695141110961ed84ac87ff19dc19943eb871628221e2c391078a0c4a1eec9f50db507e61b5837106960c94474401f80ce0f742128067003e0e440fc40b38a6228a41ff869e803f019c1ee801f1b2a0e441e289f8803f02cc00f806707ba0fac1c881711b2a10cc464853115da1b42224c92308fa367a219c39102e20f142ee82110b12245c219853100fa367c359847d124510ce48b86b90a62266c6cf863b0c5a122460440b380ce0e440b88d4900ce0f7405984259b2a244a059c06707ba0e441e280b3135e103e6ca891483730844353828b1032209c56087050db618846b88d688167007c03383dd07d6365445885890d4e0f4c2ee821100ce0f741c881711b2a0f1446684251b3e11f4213807d01661a045488908816711f441f883d120a242c10886a7072205c42b1840f037202cc4494425907a241448586a709fe14cc36384611125103e651836b107e20f4482890b042211f424781b9112502ce29080b287ff1a0433e889a87d7365447343dd80ce0044487839107b90f9e00888f6878b138c0b8438b8cfa324a033c01f00ce08ac43641fd8cf20cca0e0c4cb030502b634380ad091d06e62f086a705161f8440c87150b5620bc3828d710c42320a033c87300ce288a0c1c3730bbe0f9469d81830c9614441e241ad81f2042c400418387ca34ec097864b1b0a1b2c583837a80cf21c40768ad500cd03b634a887280cf004444184db10fa1364442826110fe21e44148b9304a221d4076888b177e0c44444806710d503b61308b930022220c26c8885110e094443a855509b621f443f887910520e4438f86a710d621cc665869510de03b41b58b69151a209c40f81c1035a26944db88ee81db0c94724834d172e033463e853d00ee05ec0be81931819016631d8baa803f016400f839102e2137c083860d149a2cc4341868101d9007e008801f121d0166439801f802206e40c1839103fa137c02c801e83fb0e4446081f99a9205c20dcc1831a9e21b20c1c18304c20e4400f4183802207f4441888b178235cc442869510f220a418e839115221a7410a887d15aa1a7c2ec886b110e130c0dc855507ca34ec5cf81590c96193c3c687c90d960ecc0c18341063a043c07d84a3181e20040fc82db13e20e2a0fec261072207f400fce39003d07f65e0839103fa0f7671c817087ab17742c485ad0fba1b1a1e9c5dd1ad507f600888830d2a2a4443e85df153a1a9c08780fb10020f4c4438d6b03f90f4e2f78a7f0952089450b41fd83fa21ba01dc03b0072171a19bc39106d60dc419b43c7834a38b21e2c4cb13810a66172829886cb176c219427d899a0d92118c23104f90f062628764877713146eb43b398d62b5a1cbc5e117190e56266891e8727132c59d412f8a0604ba1b3c21718550d9608d855686c30ebc6584311940e152a179c325154d0b5635c836482931a4c0a441e38a62078a169c69718850b0e2d08778851f0ecc14742978c7a38c2149c6350e790a4619089d6851b11246b640e3863a0a5a016c2b515ca0a34148842f038d00460718a03005a353c48a80e3005a004424885c10526142c31a85f3046225341694293805a00446a48d4f10e6245c1498b3112110a4e161802d01c6353c2648b5709fe11fc3538de9112617042fb83ef05aa161c33f869b05e60a4a16ac0e50bee12440fb82d503fe08c419d83dd13321fdc2db42f3805a00440718d4f0bee1a2c2ca82f314ea186431b8ac11812203427e87b50ab10bce238857717f90b562dc85bb0c320ee45608aad15d10b4e0fb8b3107b90b0e008802d01c6015c134ca2904f1038e0168267005a038c11bcd4f04d1038e00880e3005a08dc1618d4f16aa138448442c38bb6135401689ad08fe126a157c47f077e1a542c4827f047603443eb8d03199d))))) (q (q (q (ReplayFast.packedGroup 6 0xdd425c81c710c6284c131c06d0c3620420e3c5550a16098a098c40300d902b6267885b129e25c404b898a805b00e410886950d4e007c02884910ac61364016884f12be250c0c18a4b12d20d9c2c4894511ae1884056851f113a13b429984271b3e01f43438489026102b64b489450c3618843538a4b06ce235c426894312be0844130801f06d60dc403e81c7113a02b425141c790f60a2c17788190e0a3612016c05100720f4c0c1801f0422147c2f086a7199612e426c85630d2a124426784630a661a6c016807d062a144c2248ac30ed606a40dd8675075e162c2c685890ece047c3ce886309de0db2016c5330922158c26785e10d4e332c1088261065e128c23e86870912047c28e807105e61ce42b0857f0afa071c32e8661000a0904016451d899e1a9c665851c8a3f06c406e8a7107310f4e00f84d90d2a0dc403e818306d617843538ccb0ac60844130849107a6133c23184a308fa02b408f851d91a620d404b88e2894714cc5058d9f117e03e42c487e900e2238a231c4cf105a226444f809711510f4e0298211099e365a0acce3311c900e601c8917007223fc1e988c912d6264420e898d02b238d44554159803e15542678d2913260f942ed8b9f02b20dac3bd8c7687a700e448b8039132223fc20e898d07a625aa22fc2e916190f4e00f81bf0bc2014c1e9836b1a8a045c625816e87a7007c0df831d0d2a178402984cf13e60d2c08b8c4b048a0f4c09b441d8d2a29340284039807223ec489801f00a2107446281f91312259c18e845f1636229a22fc4cf1b6d10764b3801f00a6133c20e8989037e15540c5891306d627cc08b8137169a1c9417487cd11c2275422f441d9ae6244a1eac183131d0c5e03880da852322fc6ed426380a613342aa81bf0d4e17741f28d3b0c96193c109846708d609546c28a1302360e5212ac5510a061bd2109c5710f9e0ff2098c2f30e7224dc2b081c71365036e2998a0b095a22fc07c83b08073036c01c813100a107e626c8b548263007c0fc8213117623c44b284cd0261084e00f84cf1162239c098c01f02620954545821284ab328c20e8892842737b445241f989b22d5445840db80a2036c478831d0d4e007c6b9852112c9036e34a803900a2007c06d8d73099e084c131829111f222bc2aa825503f2062a148c31d1a522c6c446426391fa0d744544213842634a46db88c2842736dc4c540db8d4e007c2ed8d73099e142406d8213107223b447c83e50aaa34ec0df812f13fa05640c5864b0a221dec3e48d85014e2d7a109c4750aaa2e7c1b5818a81b7007c26780db1b6e23e206dc01f099e36dc0b3801f099e176c46183e501b6343446f40db8b12299440688190fc605644d285c30dae118a01cc0db007225a4478890900a20c7400f818312ca13346db851e8073036c00f805100720fa41098257120a098c0ff88e71222224c2aa810d16a2328c0c5426380a6178448a85e9099e098c13086a7121620f44888893037e128c2aa8b0d119a062c4fe82e705de0a441ba85110a0638ec6738a131026161c30d859c84af060c48a4213922a060c267813082ff36dc4a741319b6e244201cc0db00a200e409888ed06ba2262098c01f099e0fa434a85e100a6095c479883b112223f413181ff041a084c10188cb0bd22b1c0c1852b11f206fc2aa818b06d60dc41b9807d064a39245e4863f00ee1d3c572830706be0b840bf8b4d01a204c467e426391e620e426785e100a61a9c0c188f9037e1554586818b13fa0b9c17783750a22140c71d8d851026186c2c5859c84af1a5400f812b063a098c0ff8ccf021e03ec0868c0f0fa6095c4544263863a007c6b98b1b105a227c26785e100a6302c4528b0d02de155417382ef022e062c09b83750e4626dc71d40398d2a1a9c00f8039149a133c717894e8073007c0d881670d2a178402986a7099e0c5c6258b0d00720b9c17784590106104c20a841714fa2934656403983621784029816f022e098c09b803907a72154393431791fa060c47c855517fd060e26c89ae82df1a5418e89f3069e0dac122839902de09aa06dc0510306242400f86a707a6242c48280db11ce20f441f88cd112607040868291122213645058841091608cc1da40db81b61a9c41e852681b7242c482883d01b5060e00f805107aa07fc0c18bf884c706c43538adb169a04dc1778723136e0c5c3624183803e01441ea85dd1ae6133c284826308ea0f942aa818b0a1614740c142638bba142400f86a70362098c6ba885b129e149e1f284cf0406084c0d882630d8a35c438285a70c421e6c67f8d2d0dce046425f4263901a20643f189a504c62c821eac6a71ae60f544788965063a14862aa84cd14fa147e58d889c87ab014c35385dd099e14241ea83e508ea06fc2aa8d3b025e2c340c589fd0c96144428582ef1b0a14761d485199a5a319a285c03700722d9a23ac8f906ba22920e0c1c115150f562ee8509099e1a9c23a83a9129e14541ea450988b634ec4b84475836217742c480db007629e463843179ae21c143108d8481e313ac24284ba81b70f9426780530bba16240d88b0d05ce0bbc07885090a3a0c5c390874901b604dc135824719f90c5e3f189f70b86192c5c78d8516d103c60d884cf00a61a9c1ea870f0786203440c87e3134a1bec59081a7026e091c616405181e200444c380510022) (q (ReplayFast.packedGroup 6 0x1554028836b07120bec64a8a8d0ef607fc0b681e9132501460ea834d06962e2c4c94033800601446b98916803700e4001899112d6007c0288211003626340df851300fa245c4c68555132208440df8a8d00a6264410884d71b2e06fc2f0832f06d60c94455826110d2124458682e911ca01c45cb8e490cc60f2c14b80770065006e26c85e1003e014c1088869099e365c4558533003601d403880db0d02293203ac4d9042201f43598183132601162c484488037178410888e505d225543a5835b0fb20cec19980d10cee2fd425a400380a2000c00d891312ce007c26788c512ea254c42f86a70d2a35cc4c481bf0aaa2a2c4fe836b06e20dd41b985110a0601f419281d5069a263c08b83e509821efc3db87b5134a26dc3e4803796be0a64016c0a705e1006e001803900a2007c00d802d1212025c26782010d4e0dd41b98905107a24440df855513fa144428180370432081c131403782f607d403a402d921200b410b8219040e00dc482890b042e22c441e88cd037201142998892808b13642fd83010d361a0425688bf07be10f431f866c806f13641b58ca31216241441e883f119a00dc44981b101ba095c267858907ca176c0c5804f034d00b6016851f09b222c444981830bf614cc48a869b0b12176c06b402d89b2158c2488ca31162242c482883d099e060c2fd89150d3616242ed802d0d0209b46cb84a31125006e00180390d4e007c0288695083a011445d895f128621344b281bf099a155454589fd06d60dc41ba83730a2201f419281d5069a25a408b8589003626dc6c88e131ae2086410388d519fe1c4200dc1bf0efa1c8c3e58b5f026e04cc053801a808b007c04f81ff042e0864103811f003e133c100869506d60dc403e832504360112100c6a718ca25c441281bf05510116192837306ea0dac3538045040206fc2aa830713fa1444281826384c635c430d8819102e28043b887d1014e2252022c6a70b120f942ed8045037e15540978d3b13fa192c288830704c71e6c6c288d50dce013c0698b4a808b0dac46188df14d618140228c0b114a03740d3409f803e027c08fca8b09b9027e00f86a7099e047c34a836b06e201f4192809f043722dc4a78c670f760d2c0ea8741048a2c844ab411f98ca047c41386791751027e192836b099e027c10081bf0aaa0c1c0bd80748403230c0ea898a82f706ec3538d910aaa11ac52d409f813e216c2aa850a813f0dac19284cf0d2a1244095839103ea230c01687c31b2e027c1a688a509fe0334179817a83eb176c1f286a7037e36442aa8d3b025e1f2c21a85710c96071e2358d848373081c10c8217036203741cc877d06b626dc19a8ac11ae21c1418c821a834f04e45a587210cf21ed43f183eb0975062e1b98cfd17ca23541bf40878306353c463407586e60dd43538be5010e364c3fc8767133227dc4098ac11ae2188432881f4805b176c2c4826d06e60dd43538049009e0bc45f2887b1b2613d40dc8810800700e4028801f005a244c248890900ea000c04bca8b1221000e0298211099e365c48284b91216071c41e89110b8201b40018503034d01d648284cf0ac6242c248883d012e095a016c0390d4e007c0288695005a217c4a9897512ce133c03a8989037e1c7c0e08555031627f41ba83730a22140c0d3806d041e080444a837b08d627fa0d3c5550d4e1d9c4cc89f7102602065bc8d3d0c062b0203ac967003e133c4ba895310be136403a8081114e14cc13183d5099e014c2ef83e5034e0a2e35383e50bbe080410784cf00a60e6456d877b0efa1dfc08d89f706b626dc3c886db0dba37bc44a8ac107fa192c2ad8469031d098e4a9885f12ea0204453853309b2259c1ea84cf00a625d44a9885f0bbe0f9409881a7834a15fc2c2854f08ca2da45eb83fc82631a9c1cc8a8d13da2c343be855f0c9e0bbc1ad8d930dd901d626c801f00a621844ba895310be09841b5837106e601f403a820f0b6600dc45381b101ba04e45a580ad8e4a23543bf81a680eb1364029886112ea254c42f8d97114e00dc47082e900ea176434d4075961a09bc21b874b06b6364a01bc48f062d00b61f480390d4e007c0288211005a00dc4af8943109a25946c885550e3e1df40c58cab0fe23454098403784221a9c00f8053099e098c03a81bf192a062c56d877b0efa116401b8dd51b2101d6131801f00a608442678d970bc212e434a86a7092204ac42d894f12e202b404b84ed000617a4169807500fa0f1456185870b161d9c3ce84eb07c501d645282f310b6253c00184ff0d4e332c46f885d0bc212e41c883250516102c1c48387002e026c03a809d0302069417342f381f2042c00b42e784220e645868a8d0efa0b9c5c789b71ae1098e00f80530422133c6cb85e109721a9c248836b06e20dd41b9807d038e170414581bf161a0bbc2aa89fd0a060bcc1838263010e0eac1d684190ff219445f6430798e2301472c42f388aa115c10942638422098c6c2428b864a17843538ccb04220984197885b129e217446f88a500062e5c03884ff1c922e6403b863f00670bcc1208033051611443438473126d0bce31f8077060e0aec3a7835f05c205f40d28b0c851709040198b76838f014c10884cf1b2e178435380ad037e15544fe85030516071c284897885170eac1d4851912ad071e2f0821100a606fc58682ef06e6) (ReplayFast.packedGroup 6 0x14c1748d97161a17844534097915e23ec2f08053006d00b6095836b053e1a5403a84cf0102021c04b802d1312230c2f08053181600da043c3250d7214fc16a86d306c603343fa830d06a500b603a84cf01020c9434a86b909b214c4035899b0d36176401688a7111a014c01b81a50cba1612016cb7b099e1a540d880dd16e20cec4628767005a021a04bc8af11f623e42f08053006e01ac0d88890810300441c888c111ee215c4b6894b00a600e4037806b114501d619b817880cb085c1364037841a117a019c7090f4611ba016c36b07ca16243da87e31642170c12286d701320d4a001c01f000600b4056898d006608a448b8011130e26342aa83e912d6135c433895b12fa21a409586950bce0c941278993012e23fc01b83e50aaa135c0df836b06960d34122811709821efc3dd87b50df61d043e481370266370c2b8804f01a60fd45f285c70b221b9a019c02d1192007c01680ad131a000c1148011130e26340198993122e164c2f2869314420c940328a7b01020a4a032c3d7094236bc34840338aaa25ac02984d7037e219c4ad897d07ca177c1098d3b122e1194233846b0c92192c2f78695064a00cc01bc16d0ef63252019c1bf06d63614274855105261efc33386fb0ea60b8464d402d8006007c01980ad006e00b403e8c3500e900b661a806d04022444016827911cd00b613084910b422a2c1ba837300ca2424482883d0d2600b448a4065837e0fa42fb826109221a9c2d0837506e62424482883d0aaa36dc4fe889309fe277c01689150b2605242e687ff0ca6122c19680f902ba033c0328df0805b1a9c01640978bee29fc1178ccf0952043c07d83b70b75014608780fb002d00de0568003003e00dc2198a21012e01b4100837506e622c44848905107a244448a8053037e0142040c6bd13c901b626784cd12c900de05680330006007c261803700fa01b403ac371012d01b61b880750d2a0dc41f486a700da17942c985cd0c92036c04082010db6209c4d28771192a1fc41cc89c51586216c4a7829b086d02061b8846d08e901b61b88a8b06e201b44b288f91316177c23a831d00a61a541b881b1160a2b6c4d28117041627cc0b7834f07720b6c0ff8a1704b900de1f484c3006e080404f80e1116201b448880811211027e34985e50b26173412d8ce70b7216ec506832b013d038601b8097098608041f4837506e622c44738909120a20f4488831f00a606fc02889150d2617942c985cd04b62c2c50685bb013f1844032c6910d7a0f6a028c55507ca177c12a82131a76119c2358b12806f0fa426186a70d2a0194100803700ea01b42f285930b9a192436d8827134a1dc464a87f10732216c4a78051086d01d654588c280db2a2c10086a710b6253c4b2898b07ca177c03680750c9e09241ee4075837606a402984370e121e8c028876f13321d8440983fb07fa2b0421c846e80db177c029828b026100de261809f04021a541f484910d4e0dd41b9806d0bca164c2e6864900ea20c445b88c3037e15545bc89fd104e207c41285110a0626944db87d1006d01d634a83e90bca164c2e686530c92130c10086a701c206fc2aa830716f2209c41280750f26319a070c4c304021a9c42d894f114a01d440c882715821c3c36c861909fe153c53d84a109fa0f6a036c37306ea080435385a100da20c445b88bb1186231c016c1bf0aaa0f944fe812f0a22038432586d9104e207c41289a5136e1f445af861f005903863cd8a130f12013c23585710faa1f3437d87911b860f341fc406d813e080435385a101c206fc2aa830713fa14442818081128625a403a8819104e2b045bc864b031e17c4518806c81031a9c0df855513fa140c288830700a602041d583a918ce255c3dd85df177502062aa86a700ea070440c882701010386100885b129e25944c5807500a6177c1f287970f7e1fb440c83fb15821c3c21c80f10f3a180c2c785c2813f08040bf8db710b6259446180530071019634a83e900ca17942c982d30b9a192404f818b01b71a9c0d889ec813f0c9426184910d4e0dac08f809f037e038406d883911e623c445780530aaa2de441388250df61f442e781370ae2034405f811708d62f9438c80ef003228943f740e18986224444686b113e60384447411f82ce05ec08f40e1822e03820bdc6a70aaa2de450d8d7880cb01940bd8167031505ee03284c3181605ea0c5ca8b013d05ee1cc877b0efe1c943a6838d1186259447c80530d6239046714065898608040328167013e06fc06d883911da23c445788fd00a6177c2aa83e51a760954109864b08ce071a06dc325163501961b583250986168406d809f1122223435082e900c9036e1b58db7023d0196605869501b60e7c08b877b13e60d4c3da87e311e223f4122855500c9047e47c88c313e61ac408b88df01c30ba406dcc0b073e2d343be8053136e25946ba889c81af06c406e8c30815b00cc00184d90625027e47c88a5177a2fdc5208d0a806700cc0014077986a243a03ac9a50ee232ac5f280519b2638dc0698d80807306c406e8d97169604e410780ac80672fbc00dc011121d000e00f8039000626444ad886700362324019898d037e014403e83710d660c546188b950a26037406980e10ef6081c373877313ee1cbc1ab86dd0a9a154c0ab40519322245c4b5898d09ae06fc4348695064a))) (q (q (ReplayFast.packedGroup 6 0x58c35e8369029e05ac37c88171ae9058e44b85150c4606cc0b186a50d92205c3e8801a833b1fec0f288b501a2211c27f84a7033a24642ea81630d4a1ae44a086230d92204c3ed821f135e24fa0cec4ff10ee225c49d81b3116a211449a892f033a01a43ab894080d3188c35686c910321cec3af82a700d20a0417182a4833b18540c7c62d1a71062e52681878d2a240a0c2c53102ff1b5436886b7167905ee07d818482f31a0429884ac82df1364298899b0d0e12b20b6c5e119d1057e3118a8e82bb0c743ad415383de07cc1a5415183b629dc0b84149842209ba0a3c529185104e63df87ed1aa504ce3cd86ab0ad504c610b80bc824f042466b411f85b6097a08ccc3717be288a07fc4f90ac103c606f8dbc81df186459340e19312259462488c281b70c5448040d785020b32067c62d179d01de356807680d701ac12e40cd862a2d62059c2170412262461a88c2815b112c71f86ce8157030c4ac854481430d24193825c813f115c6ae40998d6e004a033c6bb00cd016602c83610b5a246c2d440978d763882043cd3f0b7101de18a8d2f138901d635a8c5080b3141c657404580b21b5200fc00d000a200200dc4cd13dd000e001801b09b628ac00f401b808a006a02ec695063a2ef450740458006374400fc003003e00de26d8b6e803f007c01b8045003604ac34a8bf7063a2a74607806b03de205412e402589b617d414783d1081a102405a805d004a008c67d4037806e007a037cc0f180201ae34a831d181e025416d8c0d13e501161c8806f07cd00de0a88002805b33f42ae400380ea00dc0168003003e01ac022809709221ae46a78c93062213fc605806d07321e0c3e889ef122101160358075008a000a035c07700ea00dc0168003003e021c035809780fa353c3598911192a1dec4fb8a1080d712446a7831111ce24440358892810f01d401b8099000501de001803700ea01dc5aa8d4f135a19f4043807d122233846f140878cb6020625386d080ef09a404c4075893600da033c61306d100de00189ab006d015e33e8ad480931a1c35a86b70849011626c8066806f00b4001801f006e01f435980490022015c45d88f112ce258c108825112ca1364298818312d2294c02240578022015c460807508da230a03ac56309b214c404086b50d6e01d461440578092015c03b81bf181623e4323873311bd01de03b8b950ef61df44fb835b010e305c4c4407791f2338404b807680eb11c4699819c80af158c029804900221acc01b805709b214c42678075034a06c42bf854f0dba209c4d2877115c201dc0438c8b0da9021e1088ac280ef345c44840578d8204ac47b898301ae084455883c70a250126024805700ee2594670890906ba227203bcd731211015e02486b300ae01b403b88c5117a20c445b88c3037e155460b891d104e209427f89a50f261f445dc8571086a22b4235839b05ca2efc4638a5307ca34ec2a884c10c961e2a03bc07702ce043454e814680ef014c036807711263384488407798161a5461b85d900ee0ba404388df19c2223a043c6950d3e2ee42538a9c80ef0fb41ce40578092015c6b988b100a6224c0d884cf00eb1acc1cc853109b21dec3bf89f70e4a1b7409c854f01a215f4569872d129211c41ef899b0c5a002a02bc4d905ea1a1c45940498256015c02484e70d6626bc00888c1130226140298555182e0e5407f890f022e09141a840578022258a024c01100920bd429c86b50d6e1b5431d881c809304ac0af890e8073037458e4037807200dc24883110d72012402b8081111a01ae2aa80dd18ee254468d40578d721b3c3688a3f0c5a2e1c28f85e280931ae422586cf0da218b42948bc8806f00e435c812b07220c7c68f8049122622c448489110bc2014c0df80371af5012634a8bf7153a2c7c60781ef198900e60248011118223dc01c8962809304ac1c8801b063e1ae434a8bf7153a2c7c607802f03de31b4050823e805b000c00f837100fa00b402480750d72004402b8077186a2424267806b122206fc2aa83111926224c27f85d101ba15bc09387d503fe061a035c6b90a62324a024c01f00060dc403e802d0d7201d402485ef0c6a324c34e86a3094a19fc2db404980220e4446088f700de01ac05588a311ba06c406e8b70805b00b40248d4f121101261b5802d093604ac0248167010e051a024c02d00ea126c02b86b9013201b46058d4f1af6244c485883d1222085c449855501ba2c7419d80490ede1db457187d1134e04cc21a85050ae204641b083f507e616b204cc4d9016500e64c182110071020646184d90a62266c44d863b0c5a292201cc391118201bc02984cf00d6365c451402d8d720dac03a802d15520b1c04085ed01321ae401c8a3f115900e626b86b9007213ca04cc4cf013e00e404c40878d2a09dc043409f9186054c456403980a600e204cc6b9111e22943aa84d914d100e66cb821110be254c4ba80388103133c040402d80ea1ae401689131162242447382170bc2014c26780371b2e06fc44982f5122100b614f807500220dac0958695005a22ec478896305d22e1c043887b113900b6095836b053e1a5403a84cf0102021c1b98375005a06fc2aa8307012e2dec04c88c5117a22dc44680dd10f6365c19d82ed00921dbc3b68ae30fa2269c09984350ae214141d9811906c20fcc30e85ae8133) (ReplayFast.packedGroup 6 0x373448a41138d9e14b4089411f8bfa0c2c1d083a703362a1c08f827a8337065405884050919028e18585fb0d4637241d0819b032a24c404d82db05be06dc3358405014505c60b889ac8337023404580b11b8e06da0c5c98f0bde061e61b8914830b135c02980388303023404a81e082e71b543208160815b0dac05641618d6e1ad45c84067863e196c517838102e6019c0b0417b8d4e2d0209dc2fd0741044e3168b90818f031c48a40a98f5a02a2063c17b063a0cfc1a0802f0d2a1a7434f813b0302059c08980c7069e09c422941818d2a1a7c09d831d06820cfc4548cbf177a0aaa0bdc31d067e0d04017869513f6041c15587e882771a5418e833f068228e4017813b0fd2290c2294177800624fa0b8c695122905b60d9803882cb11fc2638d8882c713ec0b240a1862a1822037c3a707420764498405b80de1b8433a8bea804f016c01380a0829717bc24a41359b82052a050c90f0d2a2efc05081d90859028605082fd07060e82050ca2702460e14050834c815b2afc3a1402789be26d46ca89af0d461a0433e85ef0bf204d400381051162245444989091226162401389170d4e053448881dd1a020f7c25684ff015a33ac46640ad82c605b2013c89b0a5202b2003cdf70962001c013416f953e058e3118a58829b1d0c0cd881e826b04040e7814c82532c844d880bc80b70a8c18585fb1a92374c02d40a38882381c33583a5171211ea037cc5b0dc1016e1d083a714ee0b7c7034013842e060c19c83bd07861d9c67f8e18801710bc00a800b00260ec41da84ac8063281436a86870d6e1ad425988b900160f7a016cb7f0cde19dc59c4023814601bc0bd8933005a240c0118a9c805b00c42f7893d0d32130c5df893f116a211449a892f11d6084402d8877189224e4481818b127600b40fe821100a603541238249005a36a41f285890bbe09f409485c3026a1f5c3ef87b504761d842a8860b1c1e0fea09ac3e5042216242ef8be3105e16b430186e71c1e1bb42a887b90d9504a63f287eb0fb21d843c9882f0d9633f425f40d58bbe2c845ad826a80b70f9410884c30bbe211449a892f09be138c49c893b08fe0efc07e839706ca12ec3c7805a805b162402983e50bbe1d9c3b7876d0f6a1f8c3b089a717b6170c36583fd017a20bc12382490c06119c01640cb8b1217747028be281531f3400d4023804624cc037c5f9006101a62da80c2804701bc49d80a9127a17bc065817110ee135c3518069127a008c2548a17033a15543fd89410252058a065c06f02e201bc054893d07de17bc67640a980de240c0d389031b2a21dc6a788b500a61784037893b09ae008c0688845126a24bc05488eb0422061c19d81ab036606f43b7876d112e2b8c37b89a701f204d40a4826b0ff60b040f286ed19fa1d1406a882e8153240c6a788b51b2a21dc34a806f1276034461b831d021a17a46078897127e09143958a79164101be0bf80a912061a5440a8d4f17ee0c7403740a9831624e443b816f127a23ac62488b50046045406580d112061a546948c0f02ee24fa019c3e5099e014c10885db0b122c7419d87670ede1db43f18ae30ec21bdc2e1813507f60ff408d83bd015232e4019416f8bde00c661b8902804700bc0188023030a24f2011c0a3004623ac0bf80090352240a011c0230062060449d81b1126605bc0c58938836313840dc416f82de25040c0893b004600bc06881b109c621dc62480c3116a1ebc6948a6b134e24fc4688623160506c65aa88b50422312443b8a670bd2389c49f416f830224ec018802f01a206740d888eb02de240a0dcc5f91a09060e52a833882df1a5471c8d4f1a4e21dc45a89330422312419d89390eda05bc0c189a70c322f8c49f41b1801205fc4818d4f0353205403541a782fe04620cec93d153617bc2df4181806200bc06881811272043c085810511d6225c43b81b3030a24f448181878d2a353c54888b51266084402984d7163906162f785bb0cfe1a720c0c4910ac605fc08c890280c70dac031405d83de0172094c1b31b65009e013812882ff05c4271817b830e1a7a0b5c69315fd055e2aa84c0829f04340c041118a523232052c6230149031618a89d080e30b6c13a406b863a1a540358c0e80d301a4475816b127a00bc0ff80a3047a09046dd814f00e204446ca890280e325040f2829f116a03444228935125e059c080807110ee24645b5876713321dcc4fb881302ae1c3c6b88807087603120abc93b0a6613640c181eb127e294c2c48d9f08fa01da062c6a7062a05ec2a685030dd6106c3d087310eb20a243788359009a06f40ab80c516a505ee1bb8355058a1b6a0a7c18502e2053c088416b814626ac4a0806911d603440ff833b1332204c0b5893302f6137c189417b916a21dc0bd818b127505ee068806911d607fc19d876f15c600bc4228935125e135c6d8872b05d606ac44b80f90ff6088c468899910261d9c4fb86a715821c3c30f843b0a06159c14a416b935625042f784ab07a21a2c2448cf9079e18ac5e3416381f2225a07dc6d501f61b420a7c53f140a1b5407dc6b7148d025e06480cb012d01a60ff817b005e03ec3fd822504420cf40f888d1127a03ec3fd81e5116a043444b810710ee03444228935125e062c49d81b3033a053c48c817f12821454034414f90ee24ec0a7817f1281053e44b81b30a2a)) (q (ReplayFast.packedGroup 6 0x5342d6861903fe085c55d88df05fe2d8436782bb056a1adc35a844d05ae029a04cc8f500fa0c5436a86d10c321ad458180990fc2237c3b88dfa80af015c07dc6d50da21adc35a863b1731015e02b80899a86259202bc98909fe015c46f815f00fa11fc1df84c7092e1ea4050858902b9015e23f82171a86259426383651ac5012649d880b009201f435c8abb089618c45cc84f704862442024c981101624ec0248885101613fc02b86b7146a237c04480b312210226072831502b5015e02b86cf089618c45cc4049930205c423f800f0d660c5427f885b12e201244b284c701f6126419c87a903fe02243fe88df0b0e190c51a85bd0d6e1ad42228b9882e3034407488a515ce14b46908b9881f7131c23f86b3062a1d9c3b787b50ffa1ec42a28497179a156c1b74089801e07fc10480b31186265c2fb8171143101262fa8033986e2442012c98d031e078c07d8049110a07e44cb802512ca324c34286b717320f6c32084470b6e2294019808883f3063c0f1838b01f5012626f89b5101e012415c8b4681f7262436f818f03c623d403e83151ac63114184409981f6265436a86d1002e191404c403381ba2b544c483f110b625c401940eb87b203ac1b0405b8d660ddc327805a809f013c5a141f78f6a1f8c65940b786fa37341d182cf032602dc04d415f800a01bc0e481c0800b00140af41f5800a2bc209dc0050275047e002811e814700140514151800a05420dac005036901be002806e83e3001414840c1800a03020f5c00514ed023e002808e83d3001452241db800a273a0ecc0051371075600289a8838f00144d041c1800a25fa0dec005085106ee002842a837300141da41b7800a107a0d8c00512f506a60028976834f00144b0419d800a24c204dc0050135066e29f8a05191e1b520c5c903031300ac449418781ba34920b5c51b01d205ac19c876f13321ec44098daa82d719cc33c8b2682271704089411f8b82047a051c5c1014501860b5806080d7170403541778b8219c20b9cbb500c105c62e0823082bb2efc030414d8b822b120a4c5c114a5045658c8060818f17040fb40bb935e0182049c5c11011024612c80608113179403040438d260182020c5eb00c100fe2e0825c807b170412f401f8bd20182007ca0300c1001641f86950009003633e8a3e800b010c00f80bb0d66052441d8315107e01040078005007e00346b9801706920dac54b88270ee2010401f834f0d122b5451f886113a220da00fc041107e00fc04480bb001e00340028805069e1a243598043003e20ac01f804106920dac01e800f000a00345118a5709ca005c4278555152e37741c9401f907e00fc0208149107602ec007800d000a20141a4836b069e1a243598043188e1d9c4fb86dd0aaa007c42e4089801e003400280c6803f003c0068005100a38e46938d4f02ba007c42789ab106620ec6248860808702ec4348003108e052441d86ad107e010c020803d001e001401f800d02e21a34347834906d602240488805031a217452b8a23003e130c27080e5109e024c36d86490bae018413f8ad510c1024e4138771188d024641f803f00820d241b580bb062a1ab401e884910a6003c002800d1ae6005c0a68a970aaa1f4c413881f104a2a043ba89b70f26007c1ab86c50d8e1334277843b031213fc26084af09b6213c1f28bbf10c90226423883f007e01041a4836b017620ec3568093012202240078005001a034408a8a271ae6005c54b88270ee2271208ac0d1007a001401f800d09222d0408a8a5710b905c66fa883e829320fc00280e31be902ee41f809301220224020800f000a00fc0068abd064a02ec1a9837d018f000c3fd40bb8d2a20fa053c015053901860638003127e0524053898b03ba21941d383a305a2018404d80bb1c521612030c1dd07460e9c533808b0346067c2c18a571b8209cc20380608293031c05384e31315044e16f8658818f2224053898b018e23f44328113132605244638003127e05dc4548187130a05cc28d892b02e21ecc3b88ad1122a1a541be8c3504a6263c4a38217146e0e920c3c0a703f2262a0bbc149118e000c49f80a7131628a4432808f125605cc4c284d9149a1a8c34085f7125105ce0a488c71112029c4c58a2912d2031c47e80e5188e1dbc3d881730186263a0b9cc35122905c6063881b11f905260a480a7131605c44448969018e23f4624818a822705dc053898b022605c64c28d731229044e053898b022613845118914822722244b484d5018e23f40728171118e31244c789150d2a287c495847f019a13fc0894171922a222406388fd01ca1a5461a8a1f131e24ac0b0c0c3062a21420afc3a707460c0c498411382e61b42053c15f018e23f40c58171118e08440cd892b062a029c45483330ede1ec45718d4715f622242078984814f029c4c9820502c2044c36840a7814e057e4b481498bf2061a053c0c711fa062c0b888c70422066c495831506662664409876d134e000c49f815f11c60c1463080c711fa062c0b888c704220c54199876f0eda266440985e10dee1f443b389f712f2255c431888909ae014c0a4826b0582153471d8555014d057e0c58171118e178406388fd0422057a09dc19d03a626e4498813a833b0e8c1d3830f1261066e0cd8003127e21944b0838105fa0e8c38b819314ba24520cdc003127e) (ReplayFast.packedGroup 6 0x21fc05c81650d46002433083a68073057401c88f3082e10542098085010601fc08c84c300da02cc4af896d00ae027c0cbc8bd04f2328208cc15d007223cc22c84570d3e1a0c33e83410da2034427f817112da132468c40ff800624d408c86d101fe065c0d1411982f204640d1856083f305c4368401380c2004a027c4d7009d01460ca805082a302340a841ef82e22ac20f0c56303c1077e2b1854883bb158c2a141d78ac611ea0e5c5630a8d00262c180088337160400441998afa00220c8c5850011063e0ef80088303072c00441798a4a00220b5c523001105a62bc800882cb0774004415b8af600220a2c479001104662ba800881f711c400440eb8a5e0022070c535001103262998008817b14e400440b989c60022059c4d9001101ee0eb800880c300e402180610d3901b6270800880c3007c01cc039117a01ec0308039117a352400485fb1a86203c4af8c41013e25b201cc0610072116c22b806d12be000c49a80b312ea025c06582110fda188c3b888d91586057c03e40b397de242a047ca67001101b62fc8a2d00c30184004887f0072116422d845708aa023c45e806d12be135c2ef805307fa1e344fb8e0880db00e443f8061001217e40cc896d08b2116c22a84d300d9023e6a7890a80db14343538a1c80c321fc030803908b2115c26184d909c225b44af800301ca151402b89351a321efc45e851b0ee2227c4e2808f00f900e601c806d12be02cc267887e816702cc53380b300da257c01c84c312fa02e4263896c817314c44da86810cfa05e415c889a816701b44af803909960022036c03909862dba01cc97d007225b403688bd016617fc05340b392fa00e44b6806d117a257c04f807b80f625d2053cc371215027e22d845708aa16242ed83bf1ab5025e2c485db006501ee61a890a80db116422d845708aa027c3df87bb0ee21cfc3a0806d12be177c1fe85c9006609941ff406d88b2027c3db89a30f7e1dc423f806d10fe110c27f88f5188e2482036c4e500c3288c485405788b2115c22a80530bbe0ff43c687b50fc612ec33a8032807300e4025c0091ae6242a01cc97d00961f244fb803900961f243da84ff08b2116c22b84551c162872025c97d08b211542b684ff00ae012c18a890680af116422a856d09fe1d9c4fb897d0073319447a80388097116422a856d18d6012c02b819b113d012e27f804a80af05a419a404b91ea24840628bb911b100e635989208067115c22d85c2802f000c0114011842200e2004c15d001217bc01940099222005c0538d95110a259437e88c300a61a544c4800911f208442c485dd002225c442d86a7000601b449d83e501aa30840258247077a0f0c493831515860c243b3861b19fe08ea025c2450822244200bc0170096000c49d88a503ea2442025c04b1302015c44280330dfa17e42f780e080af244407486fd11861a546a18ad512ca05944c440518326064452e4017802e012e00488f8802f005c48888df016636544c080110d2a2b544c486231a862594263816b114a11fc1df897110b61a9c025813b124e0c540288237118617846c389c70fae1f843ef85070a2e02843b887b101d601ea028c5891c4a02f200bc8df1222221400b8c3701661a5400885d90bde17ec00f85f91312230c54f89650c461f5c33783090cf208ea00bc4c30d4617e4036400980a22214004833f068e040c02b400980a2221404c89810662230c51c801103fe025c02b80171aaa0d045208a5f114a03444c488df0a36188c051896500120182051c3bf0bc216c43ef87db0f62204c603849c812f0144442809913020044081823904660d044c488df0d060c7c311807d0d5a1a7434f85d9098613944b283bf1992204c04b40999472041c26f8341068e1a3c19081b50961002602888850022350c4b285df0012260426389110d2a2b544c486a7055d00261908009136a041c26f8681068608946fb40978d8a0042028c097131201444c08a410256004456a86830dd20d04353847f1bd232a204bc003127604ac04c88df14be028c04b8a2f067e0d1c02b802919d60c140c08d60812f0144001893b1ac6026446f823300ae0d0452f80170192028c0958ceb060a06041d08195013602e408c838f012e044c5c1866917320ab435e83688147297c0b38144813302646b18011153e1f6c6ec4099918608dc001893b1186026460180a28133014400180990bfe24ec61b80a2813304ac27340898a36271a028c12b12221a5418e89fb06820cfc50781ef00a1015e1908323002d00460088003127500466b1898d002223e40c7805713120cc446180fb09fe056c044869f136a130c27289810132259423f88df041a0d92044c18f00ae26242c4801111f2263419888c30bba1a0c33e8a1506821b3c4c080d10c322cdc044418f831e288c488418f814e063a0f1c2370bfe30dc08f418f831e139a0d1c1a30745063e07d898d02e3063c0f140fb81f62632017c33f068200bc2cf82ab047d056e4c680fb131a1504296818f17310096012814d8392069a04ccdeb0c7a0c143678abb0d6e0de202bc01111f228e452080170f32004447c81030ec5012632a809a804b07541d0838303d500460128981002200944c68981009224ec02b888501322594053c34512210266072898912760fbc1df84d501c208dc2c485db013213fc24f87af134e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c6a005c00b140a14fc69b8c90801714fc0b3807b03f205ac34386b50d6e034c059800a81a714fc36a8b111172113c0cd80f902c605f2031c68103e1017603d83a680970e8c02583a080a313c40c8404b8302069a01ac5c30b8e0b24125400f840a04ac01a8491001e30f42fc8c57041500e60d18152806b089446e804b006a00dc46b403581a6232c0ae800f040a133401c88e507ca177c466869500a20174467851503661ab403189f31a12045c12281f70069018e0078205099a018a069c00f040a13344698201115a00dc46b805301a6045c466804b186e2fbc2ec801f11c216cc1f280d50b123084122824704920f0c1a480d9013a06c2069c201115a00dc11188d701a6007c61e40d3842208142f080530072239400784cd106a0f942c480d518422334122824707860ef40698411119e1ab418a83091c02186c07b40d3801e081426680530422178401c88e50b120f9461083bd0786234c41a88d1037e2c74069812e80bb232c447820502562fdc02e8126817704345de8b1b096e07cc0da884a8073012c00782050436238401c88cb0176223c08488ad046e290c200815511ba05cc46b85ff03c61a8a0b9ce1b0f5e269c5f48b0303fe1864587415593f6043c3cf4109821217e461e410991ae02ec447821b11c2003c102815d02121b3c36886190f0a14a446e81551c35042613080391196086c102812b0cfa08a205dc0391196086c470800f177a02ec46b817301a2043408488dd0f3e0c8419f81ff02ba2fa43ef87b115e613fc096c12d0da105ce01c88cb06821a244b740bb808219f44b740418bf21a7201cc21b11c2081409588cd187a1a5451182010b6600e446b84db0082287c46e8589119e039423f81b8807300e410088ad043623841028c4911ba281429f812c8073081410088ad043616cc61e800f111e06cc2fc818511ad003e01c800f017602cc46e8039046e22b4102817311ae010c09588e11892232c114c8cd005f0c7401740bb807202ea107c0b30d3d00e610788e504521b3c10788e504521ad435b8039176108a630c820b0166237423f806d11ae08144668c3d0bb208bc470858904522cda117c20f058508a654c80d1153a232a093c8cb111e049c54e4225840222b2107c20f0447238410dc5ef1879083e025820502ba30f42fc88d7119a133c34a8a2302660144059888f119e237435680df04fd0816466820f040a23744378201115a1a5434e801f0d2a1a7c27284c311ae0f941dd8ad501fa2382107c86f0172082e51188cc840b21bc6ca88cc82e305c444d4201935a1a54466417380da05ca0fec63515aa17bc33f80c7010d07be32582850c1e1dd455b40658bb601920f5c3bf030507a62668dbe839f19ac3368611022507362648dca81131354044413196421fac3c987e50fb21fb43b885db07ca162410b8315026220bc19c86250c3a073404b86ef050607b20e2c3bd0c4a1c320dccb6b01421d9a0d7c1bb037a06dc0ef800a8333122c0dc416b8d7207bc36841478c5a051a0a8c62d0221050e0b283a480670c146b082b305ae0e82016c02d0c360d6c3ec89b7066636646ac8032825f08442f0802d0c360f9406a812f048e03fa094cb8903c101460ea8dcd00a2069a047c08f065e067205bc3a1074606040f440af85760ad405780b680e7108c1d0838300e606c205bc19502d5026e0c0818f0135023e0018938807f057448780b7011e009c1b586950252069c17e8123069a0d24193803e8253067405b808f11822fbc4c182110d2a350c4b1802706d60e940d2816502a207ac0e78c410aaa228c6d98987144604f41a683490d12091416e81290c3219a4366843f03ad023e013836b1a860c2c2fd8acd13b20e94351808f0136050c557844103ae19aa05bc90f016e0dac0cc88a307420e8c0e281a6833302dc0cc88c10d2a1a742fc81af12c506661b58198829701ec6e440b7933e02dc2fc8494816f220c0ce839112c6052c4c1890f0d2a02dc49286b303fa06bc45141fd862a014c48781f511ba2b6418487670eda1dcc37b8355054225520d7c883033a36e402985df033a252c1f284cf121e2fbc4c182110b12308419d80d5163a0f0c3b78249048e06bc06c8858833b12542fc819d07420e9c1b58027121e068e0d88a2318ae063a0cec8f7034e06740ea890e833b06a40c989f3121d066618583a0832f1ab44e4416b85ae026a002c0050742063c0ce40b79272104405b8a84826701ec0ea40eb81d605ac6044033806604ca08cc03308b90166019805881ff00cc4ce40f7806633fa06cc03319f9029e0198a12812f00cc3d0409380661bc2042c0330e15020e01986ec80ff1dbc3d883c080c32a7404982f8804b00940ea405781ee0424025800314be1fea025c00311a100ce02b895f009625b4263804b12da00cc4be86a701b1015e2fc80a680970184479804b082e10542098085010601fc22c845b08ae03fc4af80570086132c3f38d3b012e177c0cb40578d3a26d443f804b01fe257c26585fb117a015c00f4107820e137c0038c73199d03fe6bf890a813f03ec07581988073038436a40339356027c01c815d12ea162401987eb0f2603fc4b680a70bf217ec4af88bd0996015c4858d9510fd03fe22c8457098a357204fc15d0bb230dc4d589750bb617744af88bd16aa000c08f8934807303fc00189350072) (ReplayFast.packedGroup 6 0x1861918111067a0302025c47f077e125c3d4823b10e500ce4458d07043900a600b80b500521b040278063011e012c0ae80e702ca0184439818901be00cc06c8908805300a434f8a230cfa245c368844b008605e46044029816601b405c8061121200a4035c341068e04440714063841e02cc0314061802e2a7409f80608097000c01180b500960d0466c8347064604443e3404b81b2012c03580e900c2244a035c0c5025e1a3409b40298006008c014804b00c222c2025c0d7016e04a41d3809b159e01c2021c6b502a100ce04780c30f5e269c5818be90c3207fc08680e7015e012a014c26100c202d4021831f067a038c01480328087023c068812f067e07fc04880430bbe01aa048c33f03fe04bc04780d10d3a17640ae806b92261624034c3bf00d1018605a831d0d2a02740358091181d003e030800e809f013c007400b853e002a039c073001d0016002800e82af07d400741559a46003a019c033001d02be057800e82a7057c007402f853e00ba0a8cb49001d0036006800e827f343400741379396003a098ca3f001d04be313800e82530bfc0074127853e08fa08cc62f001d045e31e800e822b088400741118466003a06bc227001d0246048809a80ab1f8c65c82e30492015406b40d38d5a146c24f87b30f5a1dc440980d316d5042635b8e4481a7034c2d18a3a81a71eb440987a9040e0864356831514761ff430d862101a503a60b280e799d6003a033c0010d3a038436786d101aa28fc10a865f07420e9c0ca80670251038633e80e0808b01140a886ce81c3000443940cb81a203a41a0887080c3191418282d9177100065e089ad0d3e30dc5f785d90bf2221c070887d0b12032c35c8bab10ea18ec223886b00c221c418a8001110636e40f5400181961ae443a8bab0c76111c43589ad0d3e0184438831517de221c21886b50d4a1a2406a8c370b1217e443e85d9098621b4414887902222ee41f28555001e04042428131048a091c1a5800106d618740f74061975618ec2238a9d008a129c03040cb800621dc51f800f01aa26b434f8c3717de221c2c485f910fa1764261886d105221e462b8a1f07ca1554502887510d600bc3598871062a04042428131048e004c000861d0c96032a000c00101ed004e23381c4800300040738012820319ec25d40eb890a03dc123813081c307fc5c98bf710e10256046809503c103660368b6e81ab0354022c0450da1035606a862d01c22eac36740d582f2038463e40c5846a003a05aca5f001d028e31c800e8127245c14f812b1192000c4a086951446083c0518053012e2644049820d115606cc0ae80d5048a061400c831d141e303c2cf8342814700dc4b5409797de245a049c00f09be222c26d896b00a6130c43389910bc2083448b869506ba00640ae813b07ca162406a807d1842091c35980c5062a0f0c1de8767061208ec30e80f6810b19ac220807b83ae220404680b5007b2a1c01e407982fe21da027c4ff19d6024c0478b8100f6072c0278181031e026c0ad816903821a7c1d0868300860b5c19f862706822e6c0ff82270466034409f83e100f20ac415b861910e6021448b891301462422042c8bb118a11fc264836480f7297c03d8bbd02ea0d1c1198084812733ac04981db0055024e4fd8a5f012e043c25380930376288c075409793f6297c1a3834104661a0c0db81bd03be083a049c10f094e06ba042c1b7037a0772027ca2302d2071a00cc15d0032013c47b80b30201013e08c85fb115e036447d8085041a013a042c11501b223ec1df810910e2135408c85fb115e014c2c485db184d013e00188eb001e0c140848871022a135400c80d911f6013c06f800511d21acc473869504fd013e00188eb001e0c1400c805d112100660848871022a135c08c85fb115e014c06c88fb0b12176c00188eb11da20e42aa83e511ce1a5409384930aa2055c33c8487022e046c00c8a85164223a43f687eb00b61d8402783fb012602141e183bd012e1b94143820303d9049e0848115000623ac43881190bf622bc02980d911f61efc3a9812705c20c144aa800e824f000c4758115021221c408c85fb115e239c06c88fb0f761d045908245082223a435986950032014c26b89e710421efc37d8137024b06941d2836b152d042608c85fb115e036447d81150212040426f84c3057e23da08ccc3711cd03665f788e6813b071c0074019822e23b4122824704920d3c1a48329064e06c43f7809d0032036208ac8f1068a239a086c305001d042e29d8b62821302e4080ca2311cd03fe04581c9034204d207cc65f00dd029635384d10a1a083405240358e7e1d0401a40a787ca124c26084850236029a069c483090203fa02ac2cb024900d601a80550e021d1a00ac10d01a5002e08c8101001614fc47a8015140a202c36a807d0cfa186418a869f09b62c8c45d830912cd005608a8015021603e408487948233040408c869f0cfa281208cc4db0061002e0058101807e24e2005c3ef001600c629f8bcb021a0052005c00b07de005629f880b0061002e005853f11ea01f440586d5140a19f435a86b7002a0402084c53f140a1b5435a86b7002b18ec00a41018c320c5400780f90216040406881ad036e1f1c26b821713a226b43b7876d18522b8c37b89a7043e014c2f08db105d609ac4aa8c8103560b0408c40d39096)) (q (ReplayFast.packedGroup 6 0x5c003888700a6098426180b3007e244c06f847f0d2a009450f801900fa0c540fd80cc8017002c01389ab001e005e13388c4801f002c00b80271356000c0118031114e001c443803f04c200a44b3800f022e007400c80251225003e003888700a6098401888a709a62aec36786b50d6e31440078913004a0064104816c8063042406786cf088e01d2014c5f90499009e0058026802f002c00b8027812e264200bc00b002e1a8c51185ef1225005e00580170daa2f540674017801614ec29484a5019e005c56a8d3918a100761048768802f19fc34a86990b6e244a005c00b002e00740018023007e009c014853b18bd00a601486b5193d00a636881470d9d009e001802302ba001c2fd8b5506162c8c6a784db140a042c03d8033012a05da00ec00b0039005e0058017003b047446440178922000c011800702ba005c5aa8d4f0039005e0058017004e00642d080251161009e0018023004e0554098804316461adc0078c28804f009c248800718ae2d540e1402782ba000c01185f916de30dc5808027023e12f2013c0e500fe048200bc00b0006008c003888b10da05745aa8d4f002e124400ec11f18ad005e003801c8017001c005888b02ba005c43e806b003b220c0708044802f05742ee8589000e03844f1886b026217e45b7869d0986136c341888308fe032c28780270931004e0018023113a001c00c818917ee2a740ea80390e51002e00b80190422000c011815d0b12002c2fc8b6f186e136c01f8ad108fe1d9c3b780a10f6201f41e0813b1125002e001802302ba005c00c8013000e25ac014801d113a002c248818b18ae288a014c1550262010c35b800f0459007606e84cd109a17742c4821102421d9c3b7876d02da242457187b10dee269c023804d0d2a287c0c383c117c616b403e811b0c4a0f2402a87890105005e00982610b42001c0068017005217e400e890880531a7435186830cfa136c4b580810681005e00b800300460cbc00982610b42067406f850f004a05742ee8589001a245c48485f916662c04013c7af0d9e269c60a4025801a001c00e40178006008c0098007002e062461b8be11445005e006826100061244049800b006e2272009c2610b42001c1f780130032003400b8025004e00c400e8892804f000c01183ef000e315c5118188804b245c4558a2306ba315a00bc0130032003413085a1000e005c00ec695005d005e00180230026057400c800d04c2168448b8173007e005c344867d0d6a1adc1a0833f0d3e043c253801d024d005e36786d10c5a1742009c0030046001c1088c49007e057400980250ed2005a012c003004600860ab802a802f000c011810d1156224c0aa8131022e01cc0f340138b12312410885e100a6135c130809300161da4449882d113215541f2801318420f0c00b8695143e01f200bc3e50b120c543598309020218740754007802e001c2f78d43101e05745f781fd122e001c2f786a30172203c004c18d007d001e00380b91a86005c5aa86a30bb2007c010814306d6009c00481b1006a244c48488b1003201240144009800e02e46a1801702ca2d543518021028600940a28051001100d60d889131212013c45840258116067c09a402182ca069c33080ff0011001e0ae812b000e018c03e80171a860094489890911621acc2c485db16aa130c26f803f077e11fc2aa83e500821514055810100421eec18d803480c7005c00380251c9601ba003c00700fa000c011806300ce2aec07c869c80cf000c011806300ce001c03e81531a8601b41be807080db01b44894071950a048c0d383a5027a288a036c909014a245a031c0030046001c03e8d430d2a244c484806b004e0dac1d1814d00dd001e1308d4300c61a0434a86b31226242441e858902920f94265855500d6243c26f8107000e0064068810501ea0c54108818306721ffc08083bd07861dc40f280f70c9604e2035c4cb057d018e031801700cf26d401f406380ce0f9426880030776008c07e806280cf350c4848003004a008a031c025122501863da80a6807716242ee803b07ca2c842e182470c0603da02bc5ef0bf62312027c21100810126106804197d21f7c3b087d70f6a0efc1f28e27098e11fc2a280b907ee15941b2403d807a09ea019c1cf07490036035800d01e602d408180330282288c3ff403381ce015a006c03300d602d40068c75009e023c068802910d601244008323067e07fc020887d15f21ebc4d38be91781010600680ed008101260358057001a013c04780d10052044419f868300ce0182019c00d009e00a401986830d3e1a7402488870bea315a024c05700661a0c34f806b0282039a019c00d016a01ac19f812f0222221c07987c6801b015c006812b0052057408680e70bf200cc1d08c3702320654089866b08ee00ac0f04033801a015c0ae810d01ce17e41d0866d0cca065423b804902250036014812b009e01b4027808f005204ac02b80b500d6034462b86a3001a039c01981a50a1a018a036cc570d3d015e027808f000600a403c806b00ae225c0d9850f01a2018e0548b3280c305ec445404f809e0034098812d0d3e1a242538340809f00a40368111022a018c00b804f013227ec03081f102b206f40db81bb10022c6c26186a7114206cc28a8555123a0dac08683a080db0cfc1a3810f01c5018e08881150331) (ReplayFast.packedGroup 5 0x17bc00b80c909fe17645aa869502ba00042c4801f001a04340078019000a01f401286211162224c10880dd16d6060c03b876707861f8c01d40258612065c06e888c803f1a9c0b788b0802f1a045a388bf07be108407d809f1a620642009c0010d4e002c00180230026005c00f8c3702ba176c0448188803f002c00b8003004600340868019000a03940b0807c802f005c0018023002630dc0c440178026000434e867f186e057400584d509221a9c1f78913018e021c30c8dfe8027002c26a80010d4e000c01185ef0026244c099847f1bd2229a009c01f0bf6176400584d50002000c01183bf002e312407288b7106200940868013000a2234069807c804b03942c483bf042e188c0c186791531005e00583bf003e17ec2ec84d500021a9c0018023003200343118b030fbe1d840448017111a04cc015401780a63092005c0030046002c5b784db007e03640c680008017005c000800b000e21f4001802303d2227409d807d004a006418a82bd02ae2422012c001000e21f400581e9113a00345de815d14ca204c3ed8a9f117637842b9401792ce17bc61d400b8006008c00581670266062a009c0030046043402e400b913a0004353800710fa000c011815d0016130c059803f08fe037c28d801312ce17bc56a867f018e03bc0434013800203c43d4847f0b121ff40e6800f8006008c006810d000a118400c400b94462422000c00100160364484800f00160364000896b02ba162400385a10006008c34a8d4f041e22ec01f8a1f08fe01f40098025003208440dc40138006008c0058695041e00fc00080d9000e21f406f80e50025000600080171446245a00bc00300460004351801f001e168400580d9000e035434f86810cfa05c401f84d5004d0006007800b0006008c00384c3016600fc00b80010052245c06a80df116205741df8b23135a04c4341802f17d21f7c3d88ddd093d00be0ff8217067e0062014c00100521a5400b80030046002c059803f0986003c00380d502ba287c06f807d0d6609fa000c0030046002c059803f001e001c017869500620004445403184c216846248025003100be00785e1002e000c011800b016600fc003891701aa057462480df0b120064006820d00d1005e0018023001602cc01f80170006008c005800f031209842d080070d2a00c406a8c49003200bc0064031826622aa00bc01702b900a66a788c8802f000c011800b002e00a444680bd18bd00a60058003004602cc01f84c3001e26b4013c47f0a01005e455814b1191003e00580d902ba003c2f78bef0d4602cc0fe8916801f003c5118912801f002c06c89670006008c4c88031114e))) (q (q (ReplayFast.packedGroup 4 0x176c2d086a707de005467880170616223200ac14f051a0052009c0010012003431180030046003c01f815d000a1a9c3618813102e1f6c3e88a9f002606940d98017061622341ae802a802f02b41d2401380360012007c15d0002002400286a7001614340078019001a188c17b400f8a1a039459f8af280130574005800f0026177c029800300462fbc4a9885f000200142aa8d3b0c9e192c00b88a70276055c03e801d06ba002200ec5df1a76192c32783e50aaa135c00c8209062a274c3b587670ede14443da8761003d005e1f284d7036635e400b821280272fbc6a788c4801f003c02b8001000a244c00e86a3000a002c1f7800718ae22c400180230d3a19fc063800b07de001c1858ac9010a01ec01981d903a6017c557400f8016177c000800509ae0fbc0018023000e244c2f78ad50d461a0c62b800f0026144428a889302762c6c03e8019062a0824199883d120a1d9c3b7855507ca34ec3da876100b6192c00fc6cb014d004e007800500160fbc0038003004617bc3518c5715aa1a0c000801300322c6c00ec1e91125005e233846b00c21f22009c01d0412224c3b5813b01b5003e00180230bde002c2ef8005021a028c33286491a7500160018023002600fc10780b30d2a1a8c2f789130006008c009803f00160fbc10780b30d46) (ReplayFast.packedGroup 3 0x1624002800d0032019408685db09ae1a9c1d383a1034a0dac00980530422004441688990aaa1d0c48e881f0a2200b2009c00f000a00040098d4f03d22232009c8b10006008c0ae800b000200242c48005001a0064032810d074e001c00783a1032a0784058808d0bf600f2007c00300460574005800100121624006801900ca0082006c0030046003c01f801309fe02ec000800500261454005800902ba176c35383ef1a76192400a800d111a17ec6a78084801b00342c485db19e1005600a8001000a004c28a80030046069c0d4819313e6224a00ac001000a004c28a84ff001a000c011800f007e00240ae85890016)) (q (ReplayFast.packedGroup 2 0x16240e8810d02ae21ac6ba8db3101a27dc092400d800a001c006888301da083a006c005000e002443680010d4e002c0ae800d110e2fbc439400d8bbe0f9423f84c710f220a41df858901fa21cc5b9869504fe08ec02580bf0f521f5c28b8bd300b1002600280070455001600780030046057400580010012) (ReplayFast.packedGroup 1 0x16001c002800d09961554000800910da1a9c001802302ba177c4398bef110e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717802 : (runProg 6 (evenMask 217) (s1717802,get4 s1717802 0) p1717802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h27 h28 h30 h43 h56 h58 h60 h63 h64 h92 h94 h120 h122 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1717802 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,Z866,Z1849,Z2700⟩,⟨⟨(R u7 Z312 7),Z3950,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1025,(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨⟨Z479,(R Z4034 u27 27),Z479,Z479⟩,(R u120 Z1221 120),Z2330,Z3357⟩,⟨⟨(R Z704 u94 94),Z4133,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1582,(R Z2485 u128 128),Z3617⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,(R u101 Z1891 101),Z2770⟩,⟨⟨(R u7 Z339 7),Z3970,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1080,Z2145,(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨Z522,Z4054,Z522,Z522⟩,(R u121 Z1270 121),Z2353,Z3432⟩,⟨(R u71 Z749 71),(R (R (R Z1654 u92 92) u94 94) u128 128),Z2541,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3907,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z914,(R u101 Z1934 101),Z2796⟩,⟨⟨(R u1 Z392 1),Z3990,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1135 7),(R (R u43 Z2195 43) u59 59),Z3158⟩,⟨⟨Z585,Z4077,Z585,Z585⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2375,Z3486⟩,⟨Z778,Z1727,Z2594,Z3745⟩⟩,⟨⟨⟨Z190,Z3928,Z190,Z190⟩,Z970,(R u101 (R u71 Z1999 71) 101),(R u120 Z2904 120)⟩,⟨⟨Z454,Z4011,Z454,Z454⟩,Z1182,(R u124 Z2266 124),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z644,Z4104,Z644,Z644⟩,(R Z1494 u94 94),(R (R Z2434 u107 107) u127 127),Z3536⟩,⟨Z806,Z1763,Z2663,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,Z875,Z1865,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z319 71),Z3955,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1046 u5 5),(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨⟨Z483,(R Z4038 u27 27),Z483,Z483⟩,Z1225,Z2339,Z3382⟩,⟨⟨(R u7 Z716 7),Z4147,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1591,(R u57 Z2490 57),Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,(R u65 Z66 65),(R u65 Z66 65)⟩,Z902,(R u101 Z1898 101),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z343 7),Z3975,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1103,Z2158,(R u57 Z3110 57)⟩,⟨⟨(R Z545 u107 107),Z4059,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u121 Z1277 121),Z2361,Z3437⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),(R Z2562 u58 58),Z3707⟩⟩,⟨⟨⟨Z156,Z3913,Z156,Z156⟩,Z924,(R u101 Z1938 101),Z2806⟩,⟨⟨(R u65 Z418 65),Z3997,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1148 7),(R u43 Z2227 43),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z596 u92 92),Z4084,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1388 u92 92),Z2379,Z3508⟩,⟨Z790,Z1734,(R Z2619 u59 59),Z3758⟩⟩,⟨⟨⟨Z264,Z3936,Z264,Z264⟩,(R Z992 u28 28),Z2024,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z459,Z4018,Z459,Z459⟩,Z1193,Z2276,Z3322⟩,⟨⟨Z665,Z4109,Z665,Z665⟩,(R Z1498 u94 94),Z2444,Z3564⟩,⟨(R u1 Z817 1),(R Z1813 u107 107),(R u124 (R u120 Z2678 120) 124),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,Z879,Z1870,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z327 71),Z3962,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1058,Z2117,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z487,(R Z4043 u27 27),Z487,Z487⟩,Z1229,Z2343,Z3388⟩,⟨⟨(R u71 Z733 71),Z4156,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1606,(R u57 Z2503 57),Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3899,(R u65 Z70 65),(R u65 Z70 65)⟩,Z906,Z1905,Z2784⟩,⟨⟨(R u71 Z365 71),(R Z3982 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1121,(R Z2167 u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z567 u28 28),Z4066,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1309 u28 28) u30 30),Z2367,Z3446⟩,⟨Z770,(R u101 (R u65 Z1692 65) 101),(R Z2567 u58 58),Z3713⟩⟩,⟨⟨⟨Z160,Z3918,Z160,Z160⟩,Z947,Z1957,(R Z2829 u56 56)⟩,⟨⟨Z440,Z4002,Z440,Z440⟩,(R u71 Z1163 71),Z2234,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z602,Z4090,Z602,Z602⟩,(R Z1392 u92 92),(R u43 Z2383 43),Z3514⟩,⟨Z797,Z1752,Z2643,Z3762⟩⟩,⟨⟨⟨Z287,Z3942,Z287,Z287⟩,Z1000,(R u120 Z2051 120),(R u57 Z2924 57)⟩,⟨⟨Z467,Z4022,Z467,Z467⟩,(R Z1205 u56 56),(R u101 Z2304 101),Z3328⟩,⟨⟨Z682,Z4118,Z682,Z682⟩,(R u63 Z1557 63),(R Z2460 u64 64),Z3570⟩,⟨(R u65 Z843 65),Z1819,(R u120 Z2685 120),Z3816⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z35,Z35⟩,Z884,(R u37 Z1883 37),Z2753⟩,⟨⟨(R u71 Z332 71),Z3966,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1072 u69 69),(R Z2140 u58 58),(R u124 Z3086 124)⟩,⟨⟨(R u43 Z497 43),Z4050,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u57 Z1245 57),Z2347,Z3415⟩,⟨(R u71 Z742 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2525 121),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3903,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z910,(R u37 Z1911 37),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z369 71),Z3986,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1127 u94 94),(R u43 Z2188 43),(R u121 Z3138 121)⟩,⟨⟨(R Z572 u28 28),Z4070,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1313 u30 30) u58 58),Z2371,Z3456⟩,⟨Z774,Z1712,(R Z2589 u122 122),Z3719⟩⟩,⟨⟨⟨Z181,Z3922,Z181,Z181⟩,Z961,(R u37 (R u7 Z1973 7) 37),(R Z2858 u127 127)⟩,⟨⟨Z450,Z4006,Z450,Z450⟩,(R u71 Z1171 71),(R u124 Z2261 124),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R Z625 u5 5),Z4094,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1472 u30 30),(R u63 Z2392 63),Z3524⟩,⟨Z801,Z1756,Z2647,Z3776⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3946,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1020 u92 92),(R u120 Z2057 120),(R u57 Z2928 57)⟩,⟨⟨Z473,Z4027,Z473,Z473⟩,Z1213,(R u101 Z2316 101),Z3337⟩,⟨⟨Z700,Z4122,Z700,Z700⟩,(R u63 Z1569 63),Z2474,Z3613⟩,⟨(R u65 Z853 65),Z1840,(R u124 (R u120 Z2690 120) 124),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3841,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z868,Z1852,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z315 7),Z3951,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1028,(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨⟨Z480,(R Z4035 u27 27),Z480,Z480⟩,Z1222,Z2332,Z3359⟩,⟨⟨Z705,Z4134,Z705,Z705⟩,Z1584,(R Z2486 u128 128),Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,Z897,(R u101 Z1892 101),Z2771⟩,⟨⟨(R u7 Z340 7),Z3971,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1097 u30 30),Z2147,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z525,Z4055,Z525,Z525⟩,(R u121 Z1271 121),Z2356,Z3433⟩,⟨(R u71 Z751 71),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2548,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3908,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z916,(R u101 Z1935 101),Z2797⟩,⟨⟨(R u1 Z395 1),Z3992,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1139 7),Z2223,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z590,Z4079,Z590,Z590⟩,(R (R Z1338 u92 92) u122 122),Z2376,Z3488⟩,⟨Z780,Z1728,(R Z2615 u59 59),Z3746⟩⟩,⟨⟨⟨Z247,Z3929,Z247,Z247⟩,Z971,(R u101 (R u71 Z2000 71) 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z455,Z4012,Z455,Z455⟩,Z1183,(R u124 Z2268 124),Z3317⟩,⟨⟨(R Z647 u69 69),Z4105,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1495 u94 94),Z2435,Z3550⟩,⟨Z809,Z1765,(R u120 Z2674 120),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,Z876,Z1866,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z320 71),Z3958,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1049 u5 5),(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨⟨Z484,(R Z4039 u27 27),Z484,Z484⟩,(R u120 Z1226 120),Z2340,Z3384⟩,⟨⟨(R u7 Z719 7),Z4148,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1603 u127 127),(R u57 Z2493 57),Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3896,(R u65 Z67 65),(R u65 Z67 65)⟩,Z903,(R u101 Z1899 101),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z344 7),Z3978,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1106,Z2161,(R u57 Z3111 57)⟩,⟨⟨Z546,Z4060,Z546,Z546⟩,(R u121 Z1279 121),Z2362,Z3439⟩,⟨Z765,(R u37 (R u1 Z1672 1) 37),(R Z2563 u58 58),Z3708⟩⟩,⟨⟨⟨Z157,Z3914,Z157,Z157⟩,(R Z938 u27 27),(R u101 Z1939 101),(R u63 Z2817 63)⟩,⟨⟨(R u65 Z421 65),Z3999,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1149 7),(R u43 Z2228 43),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z597 u92 92),Z4085,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1389 u92 92),Z2380,Z3509⟩,⟨Z794,Z1735,(R Z2620 u59 59),Z3759⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3939,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z994 u28 28),Z2029,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z460,Z4019,Z460,Z460⟩,Z1194,(R u37 Z2278 37),Z3324⟩,⟨⟨(R Z675 u30 30),Z4112,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1553,Z2450,Z3566⟩,⟨(R u1 Z825 1),Z1814,(R u124 Z2681 124),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,Z880,(R u37 Z1873 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z328 71),(R Z3963 u27 27),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1064,Z2126,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z488,(R Z4044 u27 27),Z488,Z488⟩,Z1235,Z2344,Z3390⟩,⟨⟨(R u71 Z736 71),Z4160,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1614,(R u121 Z2516 121),Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3900,(R u65 Z71 65),(R u65 Z71 65)⟩,Z907,(R u37 Z1906 37),Z2788⟩,⟨⟨(R u71 Z366 71),Z3983,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1123 u94 94),(R Z2168 u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z569 u28 28),Z4067,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2368,Z3449⟩,⟨Z771,(R u101 (R u65 Z1698 65) 101),Z2579,Z3715⟩⟩,⟨⟨⟨Z161,Z3919,Z161,Z161⟩,Z948,Z1958,(R u120 Z2833 120)⟩,⟨⟨Z443,Z4003,Z443,Z443⟩,(R u71 Z1165 71),Z2236,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z605,Z4091,Z605,Z605⟩,Z1393,(R u63 Z2385 63),Z3515⟩,⟨Z798,Z1753,Z2644,Z3763⟩⟩,⟨⟨⟨Z289,(R Z3943 u27 27),Z289,Z289⟩,Z1015,(R u120 Z2053 120),(R u57 Z2925 57)⟩,⟨⟨Z469,Z4023,Z469,Z469⟩,(R Z1206 u56 56),(R u101 Z2307 101),Z3331⟩,⟨⟨Z685,Z4119,Z685,Z685⟩,(R u63 Z1562 63),(R Z2461 u64 64),Z3589⟩,⟨(R u65 Z845 65),Z1831,(R u120 Z2686 120),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,Z887,(R u37 (R Z1888 u5 5) 37),Z2758⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3967,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1073 u69 69),(R Z2141 u58 58),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨(R u43 Z500 43),Z4051,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u57 Z1253 57),Z2348,Z3424⟩,⟨(R u71 Z745 71),(R (R Z1630 u30 30) u64 64),(R u121 Z2529 121),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3904,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z911,(R u37 Z1913 37),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z370 71),Z3987,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1128 u94 94),(R (R u43 Z2191 43) u59 59),(R u121 Z3149 121)⟩,⟨⟨Z576,Z4072,Z576,Z576⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2372,Z3458⟩,⟨Z775,Z1723,(R Z2591 u122 122),Z3721⟩⟩,⟨⟨⟨Z187,Z3925,Z187,Z187⟩,Z964,(R u37 (R u7 Z1974 7) 37),(R u120 Z2892 120)⟩,⟨⟨Z451,Z4007,Z451,Z451⟩,(R u71 Z1172 71),(R u124 Z2263 124),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z628,Z4099,Z628,Z628⟩,Z1487,(R u63 (R u43 Z2394 43) 63),Z3528⟩,⟨Z802,Z1758,Z2650,Z3778⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3947,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1021 u92 92),Z2059,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z476,Z4028,Z476,Z476⟩,(R u120 Z1215 120),(R u101 Z2317 101),Z3339⟩,⟨⟨(R Z701 u94 94),Z4123,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1574 u27 27),Z2476,Z3614⟩,⟨(R u65 Z854 65),Z1842,(R u124 (R u120 Z2691 120) 124),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,Z869,Z1862,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z316 7),Z3953,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1032,(R u57 (R u43 Z2076 43) 57),(R u121 Z2939 121)⟩,⟨⟨Z481,(R Z4036 u27 27),Z481,Z481⟩,(R u120 Z1223 120),Z2333,Z3372⟩,⟨⟨(R u7 Z707 7),Z4135,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1585,(R Z2487 u128 128),Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,Z899,(R u101 Z1895 101),Z2772⟩,⟨⟨(R u7 Z341 7),Z3973,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1098 u30 30),Z2154,Z3105⟩,⟨⟨Z531,Z4056,Z531,Z531⟩,(R u121 Z1274 121),Z2358,Z3434⟩,⟨Z758,(R (R Z1657 u92 92) u128 128),Z2554,Z3690⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,Z917,(R u101 Z1936 101),Z2799⟩,⟨⟨(R u1 Z398 1),Z3993,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),(R u43 Z2224 43),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z594,Z4080,Z594,Z594⟩,(R (R Z1339 u94 94) u122 122),Z2377,Z3501⟩,⟨Z787,Z1729,(R Z2616 u59 59),Z3749⟩⟩,⟨⟨⟨Z261,Z3930,Z261,Z261⟩,Z973,Z2011,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z456,Z4015,Z456,Z456⟩,Z1184,(R u124 Z2269 124),Z3319⟩,⟨⟨(R Z651 u69 69),Z4107,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1496 u94 94),Z2437,Z3551⟩,⟨Z811,(R u43 Z1773 43),(R u124 Z2675 124),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,Z877,Z1868,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z321 71),Z3960,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1051,(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨⟨Z485,(R Z4040 u27 27),Z485,Z485⟩,(R u120 Z1227 120),Z2341,Z3385⟩,⟨⟨(R u7 Z722 7),Z4151,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1604 u127 127),(R u57 Z2497 57),Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3897,(R u65 Z68 65),(R u65 Z68 65)⟩,Z904,(R u101 Z1901 101),(R u120 Z2781 120)⟩,⟨⟨Z360,Z3980,Z360,Z360⟩,Z1109,(R Z2164 u122 122),(R u57 Z3112 57)⟩,⟨⟨Z547,Z4063,Z547,Z547⟩,(R u121 Z1280 121),Z2365,Z3443⟩,⟨Z768,(R u37 (R u1 Z1677 1) 37),(R Z2565 u58 58),Z3710⟩⟩,⟨⟨⟨Z158,Z3915,Z158,Z158⟩,(R Z943 u27 27),(R u101 Z1940 101),(R u63 Z2821 63)⟩,⟨⟨(R u65 Z424 65),(R Z4000 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1151,(R u43 Z2230 43),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z598 u92 92),Z4086,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1390 u92 92),Z2381,Z3510⟩,⟨Z795,Z1737,Z2641,Z3760⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3940,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z995 u28 28),(R Z2034 u56 56),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z462,Z4020,Z462,Z462⟩,Z1196,(R u37 Z2281 37),Z3325⟩,⟨⟨(R Z676 u30 30),Z4114,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1555,(R Z2456 u64 64),Z3568⟩,⟨Z833,(R Z1817 u107 107),(R u124 Z2682 124),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,Z881,(R u37 Z1879 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z330 71),Z3964,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1067,Z2128,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z490,(R Z4045 u27 27),Z490,Z490⟩,(R u57 Z1242 57),Z2345,Z3395⟩,⟨(R u71 Z739 71),(R (R Z1627 u28 28) u30 30),(R u121 Z2519 121),Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z908,(R u37 Z1907 37),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z367 71),Z3984,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1124 u94 94),(R Z2169 u122 122),(R u121 Z3136 121)⟩,⟨⟨(R Z570 u28 28),Z4068,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2369,Z3452⟩,⟨Z772,(R u101 (R u65 Z1703 65) 101),Z2580,Z3716⟩⟩,⟨⟨⟨Z162,Z3920,Z162,Z162⟩,Z952,(R u37 (R u7 Z1962 7) 37),(R u120 Z2836 120)⟩,⟨⟨Z444,Z4004,Z444,Z444⟩,(R u71 Z1167 71),Z2238,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z609,Z4092,Z609,Z609⟩,(R Z1469 u30 30),(R u63 (R u43 Z2388 43) 63),Z3519⟩,⟨Z799,Z1754,Z2645,Z3764⟩⟩,⟨⟨⟨Z290,Z3944,Z290,Z290⟩,(R Z1017 u92 92),(R u120 Z2054 120),(R u57 Z2926 57)⟩,⟨⟨Z470,Z4024,Z470,Z470⟩,Z1210,(R u101 Z2310 101),Z3333⟩,⟨⟨Z691,Z4120,Z691,Z691⟩,(R u63 Z1563 63),Z2465,Z3596⟩,⟨(R u65 Z847 65),Z1837,(R u124 Z2687 124),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,Z891,(R u101 Z1889 101),Z2760⟩,⟨⟨Z334,Z3968,Z334,Z334⟩,(R Z1075 u69 69),(R Z2142 u58 58),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R u43 Z506 43),Z4052,(R u43 Z506 43),(R u43 Z506 43)⟩,(R u121 Z1265 121),Z2349,Z3425⟩,⟨(R u71 Z746 71),(R (R Z1631 u28 28) u64 64),(R u121 Z2532 121),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3905 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z912,(R u101 Z1932 101),(R u120 Z2794 120)⟩,⟨⟨Z386,Z3988,Z386,Z386⟩,Z1129,(R (R u43 Z2193 43) u59 59),(R u121 Z3150 121)⟩,⟨⟨Z579,Z4073,Z579,Z579⟩,Z1322,Z2373,Z3469⟩,⟨Z776,Z1724,(R Z2592 u122 122),Z3722⟩⟩,⟨⟨⟨Z188,Z3926,Z188,Z188⟩,Z966,(R u101 (R u71 Z1988 71) 101),(R u120 Z2897 120)⟩,⟨⟨Z452,Z4008,Z452,Z452⟩,(R u71 Z1174 71),Z2264,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z631,Z4100,Z631,Z631⟩,Z1489,(R u43 Z2395 43),Z3531⟩,⟨Z803,Z1760,Z2651,Z3780⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3948,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1022 u92 92),Z2064,(R u121 Z2935 121)⟩,⟨⟨Z477,Z4029,Z477,Z477⟩,(R u120 Z1217 120),Z2325,Z3341⟩,⟨⟨(R Z702 u94 94),Z4128,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1580,(R Z2482 u128 128),Z3615⟩,⟨Z859,Z1843,(R u120 Z2692 120),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,Z873,Z1863,(R u37 Z2710 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3954,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1041,(R u57 (R u43 Z2080 43) 57),(R u121 Z2940 121)⟩,⟨⟨Z482,(R Z4037 u27 27),Z482,Z482⟩,(R u120 Z1224 120),Z2335,Z3375⟩,⟨⟨(R u7 Z714 7),Z4138,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1590,Z2488,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,Z901,(R u101 Z1896 101),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z342 7),Z3974,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1102 u30 30),Z2156,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z541 u107 107),Z4058,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u121 Z1276 121),Z2359,Z3436⟩,⟨Z761,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2560,Z3696⟩⟩,⟨⟨⟨Z155,Z3910,Z155,Z155⟩,Z921,(R u101 Z1937 101),Z2804⟩,⟨⟨(R u65 Z415 65),Z3994,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),(R u43 Z2225 43),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z595 u92 92),Z4082,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2378,Z3505⟩,⟨Z788,Z1732,(R Z2618 u59 59),Z3756⟩⟩,⟨⟨⟨Z262,Z3935,Z262,Z262⟩,(R Z991 u28 28),Z2022,(R u120 Z2908 120)⟩,⟨⟨Z457,(R Z4017 u27 27),Z457,Z457⟩,Z1187,(R Z2271 u107 107),Z3321⟩,⟨⟨Z652,Z4108,Z652,Z652⟩,(R Z1497 u94 94),Z2439,Z3563⟩,⟨(R u1 Z814 1),Z1788,Z2677,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,Z878,Z1869,Z2722⟩,⟨⟨(R u71 Z322 71),Z3961,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1054,(R Z2112 u107 107),(R u121 Z2944 121)⟩,⟨⟨Z486,(R Z4041 u27 27),Z486,Z486⟩,(R u120 Z1228 120),Z2342,Z3386⟩,⟨⟨(R u7 Z723 7),Z4153,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1605 u127 127),(R u57 Z2499 57),Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3898,(R u65 Z69 65),(R u65 Z69 65)⟩,Z905,(R u101 (R Z1904 u69 69) 101),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z362 71),Z3981,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1115,(R Z2166 u122 122),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z548,Z4065,Z548,Z548⟩,Z1288,Z2366,Z3445⟩,⟨Z769,(R u37 (R u1 Z1678 1) 37),(R Z2566 u58 58),Z3712⟩⟩,⟨⟨⟨Z159,Z3916,Z159,Z159⟩,Z945,(R u101 Z1941 101),(R u63 Z2824 63)⟩,⟨⟨Z436,Z4001,Z436,Z436⟩,(R u71 Z1161 71),(R u43 Z2232 43),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z599,Z4089,Z599,Z599⟩,(R Z1391 u92 92),Z2382,Z3512⟩,⟨Z796,Z1750,Z2642,Z3761⟩⟩,⟨⟨⟨Z285,Z3941,Z285,Z285⟩,(R Z996 u28 28),(R Z2035 u56 56),(R u57 Z2923 57)⟩,⟨⟨Z465,Z4021,Z465,Z465⟩,Z1199,(R u37 Z2285 37),Z3327⟩,⟨⟨(R Z678 u30 30),Z4115,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1556,(R Z2458 u64 64),Z3569⟩,⟨(R u65 Z840 65),Z1818,(R u124 (R u120 Z2684 120) 124),Z3809⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z882,(R u37 Z1880 37),Z2748⟩,⟨⟨(R u71 Z331 71),Z3965,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1070 u69 69),(R Z2138 u58 58),(R u121 Z3040 121)⟩,⟨⟨Z493,(R Z4048 u27 27),Z493,Z493⟩,(R u57 Z1244 57),Z2346,Z3412⟩,⟨(R u71 Z740 71),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2523 121),Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3902,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z909,(R u37 Z1910 37),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z368 71),Z3985,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1126 u94 94),(R u43 Z2183 43),(R u121 Z3137 121)⟩,⟨⟨(R Z571 u28 28),Z4069,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1312 u28 28) u58 58),Z2370,Z3454⟩,⟨Z773,(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122),Z3718⟩⟩,⟨⟨⟨Z164,Z3921,Z164,Z164⟩,Z958,(R u37 (R u7 Z1971 7) 37),(R u120 Z2839 120)⟩,⟨⟨Z446,Z4005,Z446,Z446⟩,(R u71 Z1169 71),Z2241,(R u63 Z3231 63)⟩,⟨⟨(R Z621 u5 5),Z4093,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1470 u30 30),(R u43 Z2389 43),Z3521⟩,⟨Z800,Z1755,Z2646,Z3775⟩⟩,⟨⟨⟨Z293,Z3945,Z293,Z293⟩,(R Z1018 u92 92),(R u120 Z2056 120),(R u57 Z2927 57)⟩,⟨⟨Z472,Z4025,Z472,Z472⟩,(R u120 Z1212 120),(R u101 Z2311 101),Z3335⟩,⟨⟨(R Z699 u94 94),Z4121,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u63 Z1568 63),Z2466,Z3610⟩,⟨(R u65 Z849 65),Z1839,(R u124 Z2688 124),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,Z892,(R u101 Z1890 101),Z2762⟩,⟨⟨(R u7 Z336 7),Z3969,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1076,(R Z2143 u58 58),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R Z514 u27 27),Z4053,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u121 Z1268 121),Z2351,Z3427⟩,⟨(R u71 Z748 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2537,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3906 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z913,(R u101 Z1933 101),(R u120 Z2795 120)⟩,⟨⟨(R u1 Z389 1),Z3989,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1132 7),(R (R u43 Z2194 43) u59 59),(R Z3155 u127 127)⟩,⟨⟨Z583,Z4074,Z583,Z583⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2374,Z3481⟩,⟨Z777,Z1726,(R Z2593 u122 122),Z3724⟩⟩,⟨⟨⟨Z189,Z3927,Z189,Z189⟩,Z969,(R u101 (R u71 Z1997 71) 101),(R u120 Z2898 120)⟩,⟨⟨Z453,Z4010,Z453,Z453⟩,(R u71 Z1175 71),(R u124 Z2265 124),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z635,Z4103,Z635,Z635⟩,Z1493,(R u63 (R u43 Z2401 43) 63),Z3534⟩,⟨Z804,Z1761,Z2657,Z3782⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3949,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1023,(R u57 (R u43 Z2067 43) 57),(R u121 Z2936 121)⟩,⟨⟨Z478,Z4032,Z478,Z478⟩,Z1219,Z2329,Z3351⟩,⟨⟨(R Z703 u94 94),Z4129,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1581,(R Z2484 u128 128),Z3616⟩,⟨Z864,Z1844,(R u124 Z2693 124),Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717802 ok1717802)
