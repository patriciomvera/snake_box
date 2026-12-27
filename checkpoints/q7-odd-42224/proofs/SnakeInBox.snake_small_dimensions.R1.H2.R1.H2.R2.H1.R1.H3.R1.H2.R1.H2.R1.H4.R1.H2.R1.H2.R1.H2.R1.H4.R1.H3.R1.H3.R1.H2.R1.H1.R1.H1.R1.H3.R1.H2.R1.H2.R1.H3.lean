import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2486501 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13892943916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4362477609) (lf 14967087323) (lf 140204511707358)) (node (node (lf 12013756563) (lf 15436636262) (lf 12013756563) (lf 12013756563)) (lf 11585104751532957909034) (lf 6913024035) (lf 3490077)) (node (lf 6375596055) (lf 1859779) (lf 136904835915945) (lf 3408225)) (node (lf 56628540203047) (lf 663569) (lf 2056437) (lf 15301927012))) (node (node (node (lf 1237127) (lf 15033172020) (lf 1237127) (lf 1237127)) (lf 3959840787) (lf 53332555702301) (lf 8389599329)) (node (node (lf 100615582834835) (lf 16644694136) (lf 100615582834835) (lf 100615582834835)) (lf 16979959965) (lf 15906676963) (lf 3375413)) (node (lf 18143888220177) (lf 1630279) (lf 68726792478821) (lf 3285391)) (node (lf 1333122667058085896) (lf 12544200349672429731908) (lf 16443547861) (lf 13087473688))) (node (node (node (lf 42333143932933) (lf 136351656640566) (lf 42333143932933) (lf 42333143932933)) (lf 65425170161687) (lf 123709890863261) (lf 3416479)) (node (node (lf 12416393367) (lf 126459138850916) (lf 12416393367) (lf 12416393367)) (lf 96114251527134608856825886) (lf 131407277777095) (lf 3440961)) (node (lf 123705863938201) (lf 1925325) (lf 1067481769849749676) (lf 3506553)) (node (lf 837765199746654370) (lf 14967005383) (lf 136905574121656) (lf 10469531676))) (node (node (node (lf 2214731785) (lf 13087801408) (lf 2214731785) (lf 2214731785)) (lf 106115288719529) (lf 17114587295) (lf 3457297)) (node (lf 981871590655615122) (lf 9371806279240076607646) (lf 7047274537) (lf 3293515)) (node (lf 11476983971) (lf 15906480325) (lf 893033) (lf 11543830572)) (node (lf 12819226795) (lf 66526963769369) (lf 17114816731) (lf 13087604776)))) (node (node (node (node (lf 1597587) (lf 126455380754476) (lf 1597587) (lf 1597587)) (lf 106114751766697) (lf 14698569883) (lf 1148555359906676926)) (node (node (lf 14295474329) (lf 16913031292) (lf 14295474329) (lf 14295474329)) (lf 12819325099) (lf 15772475619) (lf 3211559)) (node (lf 14966595743) (lf 5167947781) (lf 136355080093864) (lf 3539297)) (node (lf 127004935774371) (lf 1728595) (lf 2056419) (lf 16644104312))) (node (node (node (lf 1140924421) (lf 16912449588) (lf 1140924421) (lf 1140924421)) (lf 12550824099) (lf 68725718556701) (lf 8389402689)) (node (node (lf 12282175639) (lf 17047347326) (lf 12282175639) (lf 12282175639)) (lf 138551351410844) (lf 9003074085041039229124) (lf 3506485)) (node (lf 53330676293661) (lf 5973270537) (lf 7315693613) (lf 3457393)) (node (lf 12416524455) (lf 1531274456747122756) (lf 8523800679) (lf 123155503644696))) (node (node (node (lf 9961593105864873607174) (lf 12482797626) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11437512784544503578646) (lf 139103053652125) (lf 3490053)) (node (node (lf 14563942553) (lf 136354877866086) (lf 14563942553) (lf 14563942553)) (lf 106115691372719) (lf 131407143297191) (lf 3260743)) (node (lf 106113677861009) (lf 1053962173398220994) (lf 8523735143) (lf 3416479)) (node (lf 1351106279510458380) (lf 118761350283414) (lf 1121530463204868280) (lf 123155772080156))) (node (node (node (lf 14027071633) (lf 123158187999296) (lf 14027071633) (lf 14027071633)) (lf 136901614297257) (lf 106389051217826615441096736) (lf 3227927)) (node (lf 51129505521677) (lf 12953575609) (lf 8121032805) (lf 3375445)) (node (lf 15369347235) (lf 663631) (lf 13577299093589848621104) (lf 12214919222)) (node (lf 8781505959783715651750) (lf 14564368537) (lf 1711436586065690716) (lf 123156577386536)))) (node (node (node (node (lf 4630585349) (lf 12214255668) (lf 4630585349) (lf 4630585349)) (lf 797232803100295312) (lf 53332555817045) (lf 8523849793)) (node (node (lf 14228357272) (lf 14228774996) (lf 14228357272) (lf 14228357272)) (lf 12953542813) (lf 1876069) (lf 3457321)) (node (lf 14966579351) (lf 55531042086981) (lf 16040960235) (lf 3457381)) (node (lf 127005875298467) (lf 14698586323) (lf 1859763) (lf 17046757502))) (node (node (node (lf 22541666230281) (lf 12214362166) (lf 22541666230281) (lf 22541666230281)) (lf 20669964338) (lf 139103322218715) (lf 794689)) (node (node (lf 6715326495144419672198) (lf 136353669906516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738356244511) (lf 65427854647335) (lf 3424567)) (node (lf 87046200935750735069642768) (lf 12101532535098593296452) (lf 68726792429645) (lf 3539315)) (node (lf 8560118009301034123400) (lf 14832804037) (lf 2039929) (lf 138548666662936))) (node (node (node (lf 1302663) (lf 116560715481146) (lf 1302663) (lf 1302663)) (lf 105015777091735) (lf 12913153249393756454942) (lf 3178765)) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (lf 140200686117023) (lf 1071983720075411622) (lf 3424585)) (node (lf 7084274890716363292816) (lf 6241755205) (lf 110621361574202983892762670) (lf 3383707)) (node (lf 1417357) (lf 6510288981) (lf 8523833403) (lf 138548935098396))) (node (node (node (lf 1812127763) (lf 138551351017536) (lf 1812127763) (lf 1812127763)) (lf 136902151184537) (lf 1013431976714698912) (lf 3408153)) (node (lf 1319069) (lf 869299194036617376) (lf 66527500738601) (lf 3490133)) (node (lf 15302230178) (lf 1712335) (lf 974899) (lf 12886007872)) (node (lf 3288719401) (lf 136904298930389) (lf 16980549853) (lf 138549740404776)))) (node (node (node (node (lf 188423) (lf 1597492) (lf 188423) (lf 188423)) (lf 3557187603) (lf 68725718605853) (lf 1040481)) (node (node (lf 30238650343447) (lf 15302516836) (lf 30238650343447) (lf 30238650343447)) (lf 16980074653) (lf 1603340847750594628) (lf 3309867)) (node (lf 35736342749213) (lf 125908377247941) (lf 1941613) (lf 3408231)) (node (lf 1384489) (lf 14698569875) (lf 16712114405) (lf 10200973336))) (node (node (node (lf 92919001391241) (lf 116560447045686) (lf 92919001391241) (lf 92919001391241)) (lf 2523189) (lf 123709890928845) (lf 3252619)) (node (node (lf 1261056275853262856) (lf 126458870415456) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 69823350956087) (lf 108203214782563847118569510) (lf 3440955)) (node (lf 106113677910169) (lf 12101532535098593280008) (lf 139104127639725) (lf 3375481)) (node (lf 58827831877675) (lf 14564352151) (lf 136905641238713) (lf 10469408796))) (node (node (node (lf 927837191354318982) (lf 136351925076026) (lf 927837191354318982) (lf 927837191354318982)) (lf 855785096552530070) (lf 17114603743) (lf 3244303)) (node (lf 10404368998033204142098) (lf 140200551833775) (lf 7047274597) (lf 3162443)) (node (lf 1368227) (lf 14027432133) (lf 1076488969238724782) (lf 10201653272)) (node (lf 3154468903) (lf 5973385241) (lf 16980599019) (lf 100066832859176))) (node (node (node (lf 1466515) (lf 15033983072) (lf 1466515) (lf 1466515)) (lf 1116998273120665752) (lf 6913040483) (lf 3522841)) (node (lf 4228128799) (lf 811075) (lf 860201) (lf 3277149)) (node (lf 30239321546787) (lf 1712209) (lf 811091) (lf 14228185172)) (node (lf 3288703017) (lf 1794139) (lf 8523800639) (lf 102266124582956))))) (node (node (node (node (node (lf 1204359) (lf 116559775957036) (lf 1204359) (lf 1204359)) (lf 3288670225) (lf 14832853203) (lf 140204511707326)) (node (node (lf 10537345171) (lf 16643981379) (lf 10537345171) (lf 10537345171)) (lf 11585104751532957909018) (lf 15504023779) (lf 3178785)) (node (lf 6375858207) (lf 1613893) (lf 136904835899561) (lf 3440993)) (node (lf 88859811084653856798556166) (lf 123709085556881) (lf 2007267) (lf 15435874311))) (node (node (node (lf 1368199) (lf 15301640244) (lf 1368199) (lf 1368199)) (lf 12550856883) (lf 68725987057693) (lf 8389599297)) (node (node (lf 10268893331) (lf 16912449615) (lf 10268893331) (lf 10268893331)) (lf 105565599924380) (lf 130307766132933) (lf 3391797)) (node (lf 35736342732825) (lf 12027736546106338197510) (lf 59930565189677) (lf 3342703)) (node (lf 10920940892388331929608) (lf 1531274456747122770) (lf 8523817079) (lf 10201194520))) (node (node (node (lf 42334217805837) (lf 138550679928886) (lf 42334217805837) (lf 42334217805837)) (lf 65424633159703) (lf 139103322218653) (lf 3449251)) (node (node (lf 14563877015) (lf 136354743648356) (lf 14563877015) (lf 14563877015)) (lf 96114251522628260181950494) (lf 131407277777063) (lf 3473729)) (node (lf 106113677893777) (lf 1794243) (lf 1135037413930401964) (lf 3539321)) (node (lf 1053937981860438178) (lf 14966907031) (lf 136905573990584) (lf 13087506460))) (node (node (node (lf 82209907429036952849055752) (lf 12885549120) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106115288719513) (lf 9371954918371161129118) (lf 3358995)) (node (lf 1286173) (lf 1581121) (lf 8121032807) (lf 3342667)) (node (lf 12013887651) (lf 15906611405) (lf 892977) (lf 425991)) (node (lf 12819226791) (lf 8120901657) (lf 17114816699) (lf 11274936360)))) (node (node (node (node (lf 1597603) (lf 136350985551916) (lf 1597603) (lf 1597603)) (lf 106114751766673) (lf 16846119067) (lf 8523849849)) (node (node (lf 10470228114) (lf 17046683715) (lf 10470228114) (lf 10470228114)) (lf 12819325083) (lf 15504007331) (lf 3227943)) (node (lf 10671579287) (lf 6778691653) (lf 136355080077480) (lf 3375461)) (node (lf 100617059377319) (lf 6107603027) (lf 2056403) (lf 16912449543))) (node (node (node (lf 22541666164741) (lf 17046683700) (lf 22541666164741) (lf 22541666164741)) (lf 12550824083) (lf 68725718491165) (lf 991329)) (node (node (lf 100615985488019) (lf 123159530176596) (lf 100615985488019) (lf 100615985488019)) (lf 1564735) (lf 1892455) (lf 3522869)) (node (lf 35736342700049) (lf 7047012361) (lf 8389501005) (lf 3482023)) (node (lf 11342766217) (lf 14564368595) (lf 8523800631) (lf 125354526933016))) (node (node (node (lf 1187975) (lf 13087752250) (lf 1187975) (lf 1187975)) (lf 11437512780695877238806) (lf 8265136760400524181660) (lf 3514795)) (node (node (lf 14563877001) (lf 138553901154406) (lf 14563877001) (lf 14563877001)) (lf 106115691372703) (lf 1071984270166999238) (lf 3342663)) (node (lf 123705863905425) (lf 1679437) (lf 7449927727) (lf 3441021)) (node (lf 1351139265060642858) (lf 122060287819926) (lf 2056315) (lf 125354795368476))) (node (node (node (lf 14027202705) (lf 125357211287616) (lf 14027202705) (lf 14027202705)) (lf 136901614297241) (lf 123710025212121) (lf 3277079)) (node (lf 1279072873855819802) (lf 12953575585) (lf 860261) (lf 3391829)) (node (lf 15369347241) (lf 647239) (lf 1007735) (lf 12482723847)) (node (lf 1450033) (lf 16711950553) (lf 16980599021) (lf 125355600674856)))) (node (node (node (node (lf 4630618117) (lf 12482723892) (lf 4630618117) (lf 4630618117)) (lf 864788446778294416) (lf 53332555816989) (lf 1040505)) (node (node (lf 1237015) (lf 15033172047) (lf 1237015) (lf 1237015)) (lf 16980123835) (lf 13134568226422340206660) (lf 3506473)) (node (lf 14966841503) (lf 46734412128261) (lf 16846282987) (lf 3506533)) (node (lf 127005875364007) (lf 14295916691) (lf 1728691) (lf 85772107743256))) (node (node (node (lf 1677860873) (lf 13087719478) (lf 1677860873) (lf 1677860873)) (lf 20669964338) (lf 123709890977949) (lf 3187075)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 69823350956091) (lf 108203214782563847118798918) (lf 3473719)) (node (lf 87046201075363972919820304) (lf 12101532530699875680264) (lf 68726792429613) (lf 3228023)) (node (lf 1400875) (lf 9003002018649834406084) (lf 8121147497) (lf 139648178307096))) (node (node (node (lf 1433735) (lf 123157785346106) (lf 1433735) (lf 1433735)) (lf 105015642841255) (lf 12913288357382577569822) (lf 3244301)) (node (node (lf 32437673631771) (lf 139654889193596) (lf 32437673631771) (lf 32437673631771)) (lf 140200551866551) (lf 1908841) (lf 3457353)) (node (lf 1335331) (lf 5167947789) (lf 140203773485287) (lf 3408255)) (node (lf 1941677) (lf 66526963769429) (lf 8255266875) (lf 139648446742556))) (node (node (node (lf 10109185075051814371347) (lf 139650862661696) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 136901614182553) (lf 1013431976446263456) (lf 3424537)) (node (lf 1810589) (lf 565315) (lf 7047258153) (lf 3539285)) (node (lf 15302230184) (lf 1695943) (lf 1007715) (lf 1597575)) (node (lf 4362477615) (lf 123709622493337) (lf 16980484317) (lf 139649252048936)))) (node (node (node (node (lf 319495) (lf 647220) (lf 319495) (lf 319495)) (lf 3959873587) (lf 53332555767885) (lf 1040449)) (node (node (lf 30238650327059) (lf 15435874383) (lf 30238650327059) (lf 30238650327059)) (lf 12953428125) (lf 1603340847951945796) (lf 3391789)) (node (lf 53328528793629) (lf 116561924366530) (lf 7315742821) (lf 3457383)) (node (lf 57727649128487) (lf 1744981) (lf 16712114389) (lf 100065759117336))) (node (node (node (lf 92368641532038) (lf 123157516910646) (lf 92368641532038) (lf 92368641532038)) (lf 1499191) (lf 139103322218709) (lf 3285391)) (node (node (lf 1261056276323049480) (lf 136354475212896) (lf 1261056276323049480) (lf 1261056276323049480)) (lf 34638576148527) (lf 108203214782563297027211302) (lf 3277119)) (node (lf 123705863954585) (lf 12175328519692063703106) (lf 139104127590605) (lf 3408249)) (node (lf 58827831894059) (lf 14967054535) (lf 136905641107641) (lf 100066027552796))) (node (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 828762948696850582) (lf 15101321375) (lf 3260687)) (node (lf 120407194837147) (lf 140200551833759) (lf 57731273498665) (lf 3195211)) (node (lf 1400995) (lf 14832771277) (lf 1144045712696787118) (lf 10470088732)) (node (lf 4228243499) (lf 66526426865689) (lf 16980599003) (lf 102265856147496))) (node (node (node (lf 1728659) (lf 15301640259) (lf 1728659) (lf 1728659)) (lf 1531963) (lf 7181475939) (lf 3195163)) (node (lf 2080595991) (lf 1614019) (lf 8121032745) (lf 3244383)) (node (lf 30239724216359) (lf 6510223437) (lf 811059) (lf 15033171975)) (node (lf 4362477613) (lf 6376104027) (lf 115457101795695841518534718) (lf 105564659515436))))) (node (node (node (node (node (lf 1335431) (lf 123156845821996) (lf 1335431) (lf 1335431)) (lf 106114751783085) (lf 16846135515) (lf 140204511576254)) (node (node (lf 14295441555) (lf 16644595832) (lf 14295441555) (lf 14295441555)) (lf 11585104749883086422042) (lf 15772459235) (lf 3359011)) (node (lf 10805829783) (lf 5704884293) (lf 136355080093924) (lf 3490145)) (node (lf 88859811120685952352403462) (lf 123159329751244) (lf 2007251) (lf 15436144742))) (node (node (node (lf 1630343) (lf 15435874356) (lf 1630343) (lf 1630343)) (lf 12282388643) (lf 68725718556749) (lf 1024097)) (node (node (lf 100615985504407) (lf 16913129596) (lf 100615985504407) (lf 100615985504407)) (lf 138551351525532) (lf 15906709733) (lf 3424565)) (node (lf 53328528777241) (lf 1035941177349128326) (lf 8389501029) (lf 3408241)) (node (lf 1333122667527872520) (lf 1531272257522516036) (lf 8121147495) (lf 13892780056))) (node (node (node (lf 9887797112474236461060) (lf 139650191573046) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11437260579116744491030) (lf 139103053717709) (lf 3457285)) (node (node (lf 101715631349911) (lf 138553766936676) (lf 101715631349911) (lf 101715631349911)) (lf 106115691405495) (lf 128108608413863) (lf 3506497)) (node (lf 123705863938193) (lf 1925315) (lf 1957999) (lf 3187075)) (node (lf 1417261) (lf 122060287918278) (lf 1121530463204868280) (lf 13892812828))) (node (node (node (lf 11879456905) (lf 13893107776) (lf 11879456905) (lf 11879456905)) (lf 136902151184567) (lf 1843297) (lf 3490067)) (node (lf 18143888236557) (lf 4362592289) (lf 66527500754985) (lf 3457357)) (node (lf 11611218083) (lf 14832738445) (lf 860209) (lf 1105972)) (node (lf 16040452263) (lf 15101272277) (lf 16846119099) (lf 13892911144)))) (node (node (node (node (lf 106663500726406) (lf 138550008840236) (lf 106663500726406) (lf 106663500726406)) (lf 106114751733905) (lf 9224371956933029675162) (lf 1040509)) (node (node (lf 116558702772370) (lf 17047249022) (lf 116558702772370) (lf 116558702772370)) (lf 9224227823600260169882) (lf 15772442787) (lf 3375401)) (node (lf 12819095707) (lf 5704818693) (lf 1925227) (lf 3391845)) (node (lf 127005338443943) (lf 5704933395) (lf 2056371) (lf 16912539772))) (node (node (node (lf 1677795333) (lf 102266795671606) (lf 1677795333) (lf 1677795333)) (lf 837769598262853778) (lf 105181121531399715726917660) (lf 991297)) (node (node (lf 12282159251) (lf 125358553464916) (lf 12282159251) (lf 12282159251)) (lf 35738356244535) (lf 65428391780423) (lf 3359031)) (node (lf 53328528744465) (lf 5973254153) (lf 8389500973) (lf 3539313)) (node (lf 15637749927) (lf 14832804051) (lf 7986798647) (lf 126454038577176))) (node (node (node (lf 1302673) (lf 12482895930) (lf 1302673) (lf 1302673)) (lf 11437512784544503480342) (lf 9298154428528259072156) (lf 3547567)) (node (node (lf 14564139161) (lf 139653412798566) (lf 14564139161) (lf 14564139161)) (lf 140200686117047) (lf 1071984270166999206) (lf 3375433)) (node (lf 123708011454617) (lf 5436448837) (lf 69826438324327) (lf 3473789)) (node (lf 1351139265060642828) (lf 122059885166742) (lf 8523849851) (lf 126454307012636))) (node (node (node (lf 7674638256168252833928) (lf 126456722931776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115288604825) (lf 1013431976714764496) (lf 3326231)) (node (lf 1279072873855819788) (lf 106115691389089) (lf 7047258153) (lf 3424597)) (node (lf 11544101026) (lf 778319) (lf 974947) (lf 12483354682)) (node (lf 35737416622125) (lf 15101272217) (lf 16980599005) (lf 126455112319016)))) (node (node (node (node (lf 1170973287317045253) (lf 12885426228) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 3691421747) (lf 68725718605909) (lf 8523817057)) (node (node (lf 17044108140563) (lf 15034081376) (lf 17044108140563) (lf 17044108140563)) (lf 12550774941) (lf 1603340847951945826) (lf 3522857)) (node (lf 1318945) (lf 55530505150469) (lf 16040943787) (lf 3539301)) (node (lf 6715398561535624495238) (lf 1794259) (lf 1126034062429536434) (lf 92369177608216))) (node (node (node (lf 2751602697) (lf 12214460470) (lf 2751602697) (lf 2751602697)) (lf 20669964338) (lf 139103053766869) (lf 3195139)) (node (node (lf 1261025489527685128) (lf 139652204838996) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738356211759) (lf 108203214782563847118798886) (lf 3522871)) (node (lf 106113677910173) (lf 12101532535097922191368) (lf 59930162339885) (lf 3252619)) (node (lf 32438747504683) (lf 14967054547) (lf 8121147481) (lf 92369446043676))) (node (node (node (lf 1433759) (lf 125356808634426) (lf 1433759) (lf 1433759)) (lf 7010591510958326464662) (lf 15101321435) (lf 3162383)) (node (lf 32437539397651) (lf 140200551866543) (lf 7047274597) (lf 3490121)) (node (lf 2886000675) (lf 7315628109) (lf 140203773485231) (lf 3441023)) (node (lf 1433647) (lf 53332287332377) (lf 8255135803) (lf 94569274638376))) (node (node (node (lf 1237139) (lf 14228676692) (lf 1237139) (lf 1237139)) (lf 864792845495894168) (lf 1013430876934635680) (lf 3473689)) (node (lf 1302559) (lf 581699) (lf 991337) (lf 3359067)) (node (lf 1368103) (lf 1827023) (lf 1007699) (lf 1695751)) (node (lf 35737416605737) (lf 136903762026649) (lf 1139548161054703836) (lf 11543150636)))) (node (node (node (node (lf 581639) (lf 1695796) (lf 581639) (lf 581639)) (lf 3691405331) (lf 68725987057749) (lf 8523620417)) (node (node (lf 10256524826167014998022) (lf 15436734566) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 16980123821) (lf 130307766132963) (lf 3440941)) (node (lf 35736342749209) (lf 125358017388738) (lf 8389501035) (lf 3539303)) (node (lf 1333122667527872550) (lf 48933972369477) (lf 16980549861) (lf 102264782405656))) (node (node (node (lf 24740957921293) (lf 125356540198966) (lf 24740957921293) (lf 24740957921293)) (lf 34638307581975) (lf 123709890928797) (lf 3293443)) (node (node (lf 10805780631) (lf 138553498501216) (lf 10805780631) (lf 10805780631)) (lf 34638576148511) (lf 131407277777123) (lf 3350935)) (node (lf 123708011454623) (lf 1679555) (lf 139104127590573) (lf 3449251)) (node (lf 10994736874783114616866) (lf 14967054487) (lf 136904835801273) (lf 102265050841116))) (node (node (node (lf 1140957193) (lf 139650460008506) (lf 1140957193) (lf 1140957193)) (lf 855785096552431766) (lf 140202833862815) (lf 3326223)) (node (lf 120407060603027) (lf 7084410014100092207262) (lf 8121032807) (lf 3244363)) (node (lf 1466531) (lf 15906513101) (lf 7449976881) (lf 11274616839)) (node (lf 16040468655) (lf 8120967257) (lf 16980598971) (lf 105564391079976))) (node (node (node (lf 10403111059) (lf 15302418532) (lf 10403111059) (lf 10403111059)) (lf 34638576050203) (lf 6778806307) (lf 3277083)) (node (lf 4228112411) (lf 1630403) (lf 136904835916005) (lf 3277151)) (node (lf 56628540153895) (lf 663629) (lf 679987) (lf 15033491552)) (node (lf 3288702993) (lf 6241869851) (lf 140204578824383) (lf 13087637548))))) (node (node (node (node (node (lf 1335443) (lf 125355869110316) (lf 1335443) (lf 1335443)) (lf 106114751783081) (lf 16846151899) (lf 140203706269886)) (node (node (lf 14295474323) (lf 16912449603) (lf 14295474323) (lf 14295474323)) (lf 12819325107) (lf 15369789603) (lf 3457315)) (node (lf 12819112095) (lf 6778626117) (lf 128108541542568) (lf 3514795)) (node (lf 100616656707747) (lf 114912791199888) (lf 2007219) (lf 16643981319))) (node (node (node (lf 1122313) (lf 16643981364) (lf 1122313) (lf 1122313)) (lf 12282388627) (lf 51132995575837) (lf 1024065)) (node (node (lf 10671562903) (lf 17046683727) (lf 10671562903) (lf 10671562903)) (lf 138550948757660) (lf 15638241477) (lf 3473717)) (node (lf 35736342732817) (lf 4765294601) (lf 7315693645) (lf 3441009)) (node (lf 11879653543) (lf 1531274456545771588) (lf 8121147447) (lf 116558433779736))) (node (node (node (lf 112161730035853) (lf 105565599039546) (lf 112161730035853) (lf 112161730035853)) (lf 11437512784544503578662) (lf 139103053717661) (lf 3482023)) (node (node (lf 12416458905) (lf 139653278580836) (lf 12416458905) (lf 12416458905)) (lf 140200686117051) (lf 131407143526599) (lf 3547567)) (node (lf 123708011454621) (lf 1925339) (lf 7449960551) (lf 3219847)) (node (lf 59926672416811) (lf 122060287918230) (lf 136904768684216) (lf 116558702215196))) (node (node (node (lf 14026940553) (lf 116561118134336) (lf 14026940553) (lf 14026940553)) (lf 101717107875993) (lf 6510321697) (lf 3211543)) (node (lf 51129505521691) (lf 1441187619047604256) (lf 7047274537) (lf 3539277)) (node (lf 15369314467) (lf 8707854109071898083468) (lf 663601) (lf 12214255623)) (node (lf 16040583343) (lf 16711885013) (lf 2072701) (lf 116559507521576)))) (node (node (node (node (lf 872488965) (lf 139649520484396) (lf 872488965) (lf 872488965)) (lf 864788446912544936) (lf 1810525) (lf 8523849825)) (node (node (lf 14228357266) (lf 14227767375) (lf 14228357266) (lf 14228357266)) (lf 12953542829) (lf 8634112179769926238370) (lf 3408169)) (node (lf 12819095703) (lf 6778560517) (lf 109412288176133265261609002) (lf 3424613)) (node (lf 127005875314855) (lf 1745107) (lf 1859795) (lf 17046683655))) (node (node (node (lf 2751537157) (lf 105565330604086) (lf 2751537157) (lf 2751537157)) (lf 20669964338) (lf 123709890978005) (lf 8120967233)) (node (node (lf 12282224791) (lf 126458065109076) (lf 12282224791) (lf 12282224791)) (lf 35738356244527) (lf 61029808136231) (lf 3408183)) (node (lf 53330676293657) (lf 7046995977) (lf 7315497005) (lf 3359091)) (node (lf 15637881001) (lf 14564368581) (lf 13798732086666477748278) (lf 136349643374616))) (node (node (node (lf 1433745) (lf 13893058618) (lf 1433745) (lf 1433745)) (lf 101717107957911) (lf 1826911) (lf 3383707)) (node (node (lf 7969822190145161576584) (lf 138555109113976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 140200686117039) (lf 1044962122311188646) (lf 3408201)) (node (lf 123708011454609) (lf 7315529805) (lf 69826438291503) (lf 3359103)) (node (lf 1417387) (lf 1777753) (lf 8389615675) (lf 136349911810076))) (node (node (node (lf 1204243) (lf 136352327729216) (lf 1204243) (lf 1204243)) (lf 136902151184553) (lf 1013431976714764448) (lf 3375385)) (node (lf 1286299) (lf 12953526433) (lf 8121032805) (lf 3473749)) (node (lf 15302197410) (lf 909391) (lf 974931) (lf 12885426183)) (node (lf 3288719405) (lf 16711884953) (lf 16980549869) (lf 136350717116456)))) (node (node (node (node (lf 73735) (lf 548916) (lf 73735) (lf 73735)) (lf 3959857203) (lf 51133398294557) (lf 8523817025)) (node (node (lf 30238247673875) (lf 15301640271) (lf 30238247673875) (lf 30238247673875)) (lf 16980074669) (lf 1603338648727339076) (lf 3195179)) (node (lf 18144022470681) (lf 55531042021381) (lf 9224444023324234498218) (lf 3359079)) (node (lf 8486285992611741450374) (lf 1728659) (lf 16980582645) (lf 94568200896536))) (node (node (node (lf 2751668233) (lf 13893025846) (lf 2751668233) (lf 2751668233)) (lf 20669964338) (lf 139103053766813) (lf 3227907)) (node (node (lf 1261056276323049494) (lf 125359358771296) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 35738356211743) (lf 108203214755541699262988326) (lf 3359035)) (node (lf 123705863954589) (lf 12101532535098593296392) (lf 139104127639781) (lf 3277175)) (node (lf 32438613270563) (lf 14564352199) (lf 1693419988264484952) (lf 94568469331996))) (node (node (node (lf 1695903) (lf 126456320278586) (lf 1695903) (lf 1695903)) (lf 855785096552530086) (lf 140202833862875) (lf 3211535)) (node (lf 50031738724379) (lf 140200551866527) (lf 66527500755045) (lf 3539273)) (node (lf 10699552943005631823907) (lf 100344827939109294114897932) (lf 140203773452463) (lf 3539327)) (node (lf 3288719399) (lf 8120901717) (lf 17114833147) (lf 11274715176))) (node (node (node (lf 1269907) (lf 15033172035) (lf 1269907) (lf 1269907)) (lf 1116994424628641944) (lf 1859683) (lf 3490073)) (node (lf 2214846487) (lf 680003) (lf 8121032745) (lf 3244381)) (node (lf 25841275035683) (lf 1958095) (lf 1007667) (lf 1695879)) (node (lf 26941055115281) (lf 136904298930329) (lf 2089087) (lf 100067101294636)))) (node (node (node (node (lf 1122439) (lf 14227767348) (lf 1122439) (lf 1122439)) (lf 3959840803) (lf 53332555767837) (lf 1024121)) (node (node (lf 10256632915856606773254) (lf 16643981391) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16980123805) (lf 128108474425541) (lf 3457325)) (node (lf 53328528793625) (lf 125358554259650) (lf 7315742765) (lf 3441003)) (node (lf 10920940892388331929608) (lf 51132995625029) (lf 16980549845) (lf 105563317338136))) (node (node (node (lf 24740957888517) (lf 126456051843126) (lf 24740957888517) (lf 24740957888517)) (lf 65425170161703) (lf 139103322218701) (lf 3350935)) (node (node (lf 10268893321) (lf 139653010145376) (lf 10268893321) (lf 10268893321)) (lf 69823216705591) (lf 128108608643271) (lf 3408193)) (node (lf 106113677893785) (lf 1794253) (lf 139104127393965) (lf 3473785)) (node (lf 10994736881380318601250) (lf 14564253847) (lf 136905574121688) (lf 105563585773596))) (node (node (node (lf 5435957261) (lf 12885450816) (lf 5435957261) (lf 5435957261)) (lf 855784546461073558) (lf 17114587355) (lf 3440913)) (node (lf 837756402579759250) (lf 9371810785588751483038) (lf 860263) (lf 3260747)) (node (lf 1859747) (lf 14832738501) (lf 909361) (lf 11275395112)) (node (lf 11745452199) (lf 6510288921) (lf 17114816747) (lf 11274838056))) (node (node (node (lf 12013723795) (lf 15435874371) (lf 12013723795) (lf 12013723795)) (lf 11584834533905444192282) (lf 7181492323) (lf 3326235)) (node (lf 4228112407) (lf 1728707) (lf 128108608659625) (lf 3318163)) (node (lf 56628540137507) (lf 794705) (lf 13651140118577370775602) (lf 15301640199)) (node (lf 35737416572945) (lf 104576584825608357357961242) (lf 140204578693311) (lf 11543371820))))))
set_option maxRecDepth 524288 in
private def p2486501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1afc51287f30a0209a4466884508f225e42b18492944b0c2c26984970af20e941ec87b304d608044bc88449447107c507c3d1141d28662eb89ed11a2177442e882b140e231c14f87d3042e08cc35487070de228643d986a70c8e1c4435186410ce20a7450b826f0fe6287445f8a2187aa284250fc44f08d128764078581140a16fc185852913ad28162de8a04942f16042e18a1714370fac45f4a17879e285a50cc58104e2170c1e783f7117e285e20f8a0f86160ea2504c0a904b1281e2eb8a09117e281c3e9829f141718c443949ff8d46190433883d107de1ecc09789fe9413175c50387d31056177442e8217046227b44688a0913ed281e2eb882b0bba217410b82310d46190434789ed11a2283c4398a0b117e0a744078a0509a613f428188cd0fe607e45034a0b8d52192c37886a30c8219c42c0841f1416140c3f983d114221ecc50ac27114270fbc2e14a11824a27fa505c5890b02282a507c5d71056177442e8217046227b44688a09141b18c445f4a0b8b7e12a41e783030751282635186410d1e281426984fd0a0623343f98201140f06940ce803702fa1ecc4fe8844940b1604501c3eb0b7d28061ec89ff806e02ea4fec58113f709ac1fb85c293f3169446649f7853e21ca4f1c5890b020c0c18589e293eb258439d49f38c5a21ca4f8c96b11e927b62eb882b0bba217410b888d115226942c685890b0208cc35186a90c82192c347873b0de227b446683d709ea16dc2b785a7074a2114181830b118e14ec25484ff0fe618b4439829d101e07e40ce81a502ea00dc3d980a904c6096a4f7c529053a203a4f6c5d71056177442e8217046627ae35186410e7627a62d283d713cf138c2db49e593220e924f1c4a9118d1b7e0c382568c770cec31d86de8d4b05ec15d82468cef1c1c33b46438d4a1a9c32186470e961c442f48573092927862cc83ef1281247e09d891e93bf13e41bf833693bb02a412d49db8b5a05f412349d98b4e0f742db49d789a6126a4eac4db02fa0672085c595051a0e4408580e093a705f427381a093a30524106826d05e10b0e02482c30d77196c39086ba939f162c1d985d90bb60c641a449c389ea270a4e6c5d70906154c29b84cd0c06145c0c4818d058e05ac0e049cb88aa0e541e249c9814a01624e3c391076527160c784ce9387270c31587c8938727144e186130fa5270e2db89c307ba1f224e1c3cf0f8a1d6c22c862d0c3e1efc3e885d70c0218140f382d100b2053c237843b1385271630987d30b4e1eec22c862d0c3e1efc3e889b1859a26c24e1c3d70f8d1b662ba83a28c6718cc36c833a9383043406f49bf87b226f6119857d074926ee2e88280937315cc2bb896c936f1d2c376c73d0dd926d62d582bf04911b6e36d833a9367086c15682828d03192c34049b18bae18124d7c2d505ae01624d6c217132126ae22c8604935317742f188d2934f0b4c12c49a58bb2176c1a449a3853e20a24d0c2cf05a201624cfc479092d26760ac81b093370b1412c49998b2e16fa4cbc6f10c961aa411c499581121f3a4c9c519039926464908236929b25343ea498f892e263638886470d4e08e24c5c483095126264a58238930f146420785f482a311b423a810902a1261616d825886bf0d841af85f49307085447b49818bae17d24bfc59d0be925f62cc85c48d931c84364497b8c8e1cfa4bcc2ad05cd25de2f1828c920f241c24b474d8e561d324bac187044a096a4b9c47909ae125a4b8c14d07ee033a4afc95f0e2125be166860292db08d44b5c8ff092d17262cb85c892d31c4439586ee92cf062c4b2c2c904b909560c3822504a9258e3808961842e23da4afc23712bb191c353469f8e561a7a46dc8db0e19256e103805892b31d243864957836205640b849558c5a209a4a9c459078d254621485e88cf7175c47046678cce1d1c33d469b8e921a6a4a7c6a50e7a1a724a6c29d0fe1252e46b86be8d2f1d1c34b487590ea00324a4c27304da21ba4a3c77911220162387c73d0e1d212e425876d0019251645b88c708b2250e2eb8600928313f42df493f920a1a3249ec3e70b851ab635687510cdd24ee024833b0cae1d1c36d493989fa1702382c7070e0924de1fa85c4926b0e3c1e446b58c9a1ad23aac0d105051d3e3a8874e80fb042c03e80b08d631d5439e86b092670e442ca493186f215a2497c233125b1934355492b871e0f12494c0b9124f1a8c492c7490ce1248e166860492432444354491f8296016248ec21511f1245e10a89168e5f1cbc2bf46cb8b5a12d42bd824a8cbb1b2c31fc0490c7e197248dc13d029e016248cc231079e1aac2db864d0e85245e2d6817d048e2456356864f0d4208c2489c2170bd208cc46f874a9223192c378490f84d624361fa890b8b36170a484c3990b29241e38587178ea21c5a482c7510d59240e07680eb007e035406986398002012431a87470cad18de00086390c6d240624a88ff8d4e23f6395871091f716dc47cc73b11ef1904351823091eb085c11848f3872a0f32478c215046523be21a8445069123b6049824891d70b3416982a291d31d2437548e7809a013c16e48e588f2125246ec8dd0b6d238e000833b0c6e1cd436e48e1887617d246fc6430d49237639d86410e1a125246dc7490e75236639d88d78e921a8a46ac145026e01621a2c3450019152e0c0854b0969) (ReplayFast.packedGroup 6 0x85441642c183e2080c16086bb0091196e390865a9457168c5154a91842a276a226c0e308992a3e049824a951b05f4545c2350d220672544c69104692a1e05183c6950b23c4417436580da0d940234a8394b62a062db87498e761a8e3a486a294ff08cc10a879a94fb062c12b4a7b880610041e249f98b4627e253cc0f3011d29de16582c900b11aae36386ab11e129d6299864c94e7190c1184a718b4e08541eb88fa94c329843a14a6f88b20f142c5860094db169c10a8a6b87ae13ec47d495b841a256a534c3c70b26096a533c2d905b60162532c35b070f0dc41c34a6389ea23ea036c03900d9298636386ab0471297e1eb85b68c9b190c326418d831a155c266464d8c9a08da52ec5710461296e2b8856f13d929663b68058938b160c4e24a578c4a21a252ac09701711c3639d87490e1a126a529c48b0b29259e130896694a30f241e5839508c5293e46685ad108929361f583c694971c5c34646e38dc60cea524c233124e02d2521c3d5045d28e627681a49423249c11945c984de1722503c215049527de21a840c8c9b15dc2bd85e90c9a12524e7c30b074a25a424944b789be0c344db84b7096605fc2a388e2936f11fc24088e2934b10741d1495d8132025c31c48ef82ea096a375c30b140d1a8e35186eb046a15f41d1474d84721a464ae86908e2317a44db83a28cf30fac2e146738416081402c464d8e9a1c42323c3f10b8519061ef8a1082531cf433941098bae22a42ec888d01ce22d44778581025222fc08488c707ca273a084c5d7111a22a407388b50b0204a445f8a390bb223bc4d287910bba16342c5864d076628dc1ac80f1011611b403a810907920c9432088d10b8616fc1778501098a054413a8a2904bd19062eb80e7116a1934454888d0b1628e42c085d911de0ecc181882b0bba217410b87b307c613d411986a30d4e1904323873b0e2227da326c5d7025222fc07383e511690ebe32686788253175c31588d102521fcc07388b5148616041d785c3148f09bc5054a438bae223445480e7116a160431588d10bb223bc2c583e70765195e32b8048947f257c24a41298bae28e43d981290bba21741ef80371056085c117c22f124e02ea51dc3e70b7d28e62eb88a90bb2223407388b511de269451c88c7063228fa51cc5d7111a22a44d280e7116a28ec4398a3d11a217644778a39117e0f7427a85dd10ba20ac10b8a42948b11e42594a3f8b16160451f4a438b16160411886a70c8e1c4447d856d092e0c0c51fc3e9076528e60a68a38947b09c44864a3b8bba175c42e882b0252039c45a8a3b0fe618b447a88d10d4624341358641108a1afc10089789477175c07388b504f228d631688d084f309cc48641298bae20ac2eb80e7116a04a413c87b3121a234427a85dd10ba27d42eb888d1152269407388b50bb223bc08a82790f6628e445f8129121a23441ee85810bba217410b858b07d20ecc51a89cf118d28d64af830313ef125c2b685b684f3175c07388b5111a22a44d285d911de045413c8a3c825304542eb88a90bb2223407388b511de269409487f313ee2344139826f0f6621cc09788bf07e228da4fbc5d7111a22a44d280e7116a28d409487f30bb2177442e8319118e13bc44688a906b2045447783af13ee11d435188bf0c8209e439d87b313b2099c4224a358bae22a42ec888d01ce22d4477858b0b020ecc51d87b304f20f9445f49f791ea20aa13cc125025e27dc3e94129822a175c45485d9111a039c45a88ef134a04a44228a350f6628fc13c4a41853e1f4a51fc5d7022a22a42ec888d01ce22d447789a5053e1f4c0928a3d917e0f9451b42798bae223445489a501ce22d42ec88ef022a04a44228a350f660664439812f117e28dc1f88278946f162c2c08a36946b098c1358a3910e6234431788be8253066408a85d71152176444680e7116a23bc4d285dd10ba08ec51a87b3147222fc51d8319118e13cc51e87d3025221cc138882b11a227d44ec4a3d8bae039c04488b49477162c2c080cd076528e62c5858107e628da51ac1150bae22a42ec888d01ce22d447789a50b1616040598a350fa6049445f827707e228de23a8359076528d614f827492f725ec3484a338c8e1a42518c18f04ad28be2c085c0944f289c320873b0b6e15b42b7849712d20e92516c0ad04b528ae2d388448dbb1b7419d4a29809e0b7a513c6eb0e1a2812512c12f143b080401b81a501761a443958674924b24943754a1992b21a3a503c479092527fe18589e493db26441d149e381520f22378c30b09d6126a073c5eb01cd192e1ea812f016d039e2eb8a1910e6177442e882b13da234450388c701ce1f4c150864a8c9f14a424a464b8b02203c32785bf09a6170c10b82330d52192c37886a70c8e1c441858a0507a2287445f464f842e08cc354864b0de21a9c32387110d46190435f86a10c9e1adc2e58581079e0fac45f8a250b82278c4ff83a50fe615e4139826909321ecc422812f055a25e40e38280944b0f3c2698a178616281624b85790749039e2eb85dd10ba20ac4f688d1042e08cc354864b0de2286450388c7142e21cc10b82330d52192c3788a23117e1a9c32387110d42193c35b85cb0b0228142df84d30616289409187b304d621141568497050615e407383a6944b0c2c269821704661aa432586f10d4e191c38886a30c82)) (q (ReplayFast.packedGroup 6 0x2d9e0bc819c96cb091c442824896c711642384b61857a09225afc8a50016002438f4b5d853a200a398c8910e6107de0fb81a491df068404988ee96b700c409080ba96b305d425a4b578b4e20425aac1f904021fea5a9c92d0472204a5a8c031025602ea5a7cb49168d20c65a0821b10612d3617f83010b292d2e01581a496930e8c1a883a4968f18ec37c842c87f70e2c06b841707f60ffa5a2c2f705e60e925a1c2a10fe90fee1c583fb074504ce341813296830bdc17c872e967f1f9400580090da52cf64ff87ea96770a7c3da4b398d16061228dc51b166f11ec24a4b35871610441d14477892a067423b81750999156e0f3855a96672a245714b31892e1c54389892d137b24444de4b2f81aa0a1204ac2390d4e1a7c3548adb039a072c021803f012918ce0e681cb008a06e43198650965b235c11c4095842e06dc0da81b90dba1b8c31b863f071a035404a8654965709942e04ad190ca2b4244ec4d111392bae1ec8aea965308e44938a00964f244447e8a04964b006400b80b896471a9c590c8fd0de12c7e01b84f904722c7634881a496072c0c1e44b1b8cca1a9a58cc3eb10412c5e23c84db09292c3e20f8b0f14412c564ac86ce96271bbc588c8fd092d2c3e33888e9141d2c3647e8494961714ec29b8ad3903a2b4a584c09301712c1e2888558960b04bc09187c88dff20dc00580090dfd2c0e057846307892c061ea841f07452bfe26584cf03ca156a57ec4cb03ca06560ac819495f714a457cc95f0de12bde23c896c95eb07742ac4af38616125a578c41108361b8a4b0c9610d7d2bbe1bc847095db05d40d0411f846a1a9c519803713a608d435486a70cee1a1c51983d5025a00dc27c8a010342277c08f817b0cb92bae2798a1695d316744614ae7853e1f3a572c29d101504b6018812d01752b8e01b84f903492b860db848102ad2b7e01581a095bb0e3404b807295b707dc01e81cc95b30c3400a4ad7871a0e8a56ac29f0f712b4e00580090dcd2b4600580090de92b3e34a86d6959b0ba43014acb8a521bc2564c6630ce92b1e1e583c7004a0e541cb800b05fd0cd62798334958b113c19083ca8003000434c81bc9587002400586bc9583276c49f819c957f0afc2d5821b136a22141234abd8016002442549f7806e277a4e6c00b00121b824bbc03707be277a398c00b0e6122160bd8884922b1bf4228481985762062446c00b00121c1a444c1b50c7122160bc895c9103165c414487d861a0ea232ec36b0cba0bd243cc519092921d61cb870690c3013410848338b56091a40cc21b02f606d4123856b05011ff62a984ca8fc321dc449877b0c711f0e2a984890a2d1e863d983e1117d1de610a89150e691dde46b86ae8ee70f8c3d9475b87ba0f8c3d447518b4212142ca474784460b4c4bb4745845608a41a1473d88f61cba39bc5250fd51cd610a82488e670854123473180121ca225bc5ad096d1cae27f89cc801b1df4006471f8f1a1c7a38dc7590e351c1e3c487068dff1da437f46f58ee21bd2373c7650dcd1ca63bc88748dcb1e1437246e18eb61b8236dc7810db51b563c886d48da71d7c36946bd8ec21af21a4c5db13ed0c963bb834885fb009417e432386e60c9217ac36b05ea0c8a1a4c7730691002e0058348801300241a4400d90f2003238fc88900191c6e3d0800c8e0f221400646ff9066003237ac86100191b9e40c800c8dcb220400646e18f86003236dc87d00191b56446800c8da71f8400646bd8ffa00321a1c34300190bf617e800c85ff0bfc006433d867a003217dc2fb00190c06180800c8cff1af433f466d8d7a19b219dc6ff0675000637f80008b5f1cd42d7468b8e6a1a2a334c7350cd11b1e3a386da8c6b1d1c31a40498e8a012234ac6c70d291b4639e86d08cab1c1c32a463d8e0e18f2343c7070da9197e395865e8cb31cac32c46498e56192200ac72b00291a1639587288ccb1cac38d46638e561b4a1ffc75107fd055e3a8815680e71d4403945af8e6616ba330c7370b5d15fe398857e8a1f1c7c28743ff8dea0ffa1abc6e706ad197e372835686771b8419d41578d0a055a32cc68702ad01ce33180728cab199403940638cbe018a324c66100c5012632a80488c8b196402440158c8a005231ec6490029000631e8000896f0c1425b42c184020b02512c4f91449257600c895c943b13e450e49b785f226da51bc439146d152e2d6854a93ef0e444fb4abb89ae23924dac21b136925c61388970830b006c0c241838036060a2a8c36f0aa1114e1b6845288a30db42284323803a0c8a04fc019013d027600c809c928316644a043858b3624f218dc2fb063500ee00f803a86e30dc41c240b1804202c20cbc023032d15661bb8558832b008c0ca446386ea118a18ec2fb06390c7e17d831e8ab70ddc2ad448f8602123a192c2fd064924e62cc893880fb008403e4ab988f212d255bc2cd05e12ad622c846e8cb7196c02446358c6a000219ac30b06692ace0be81a095630a0c35086b78ea21ada557c0ad04b12ab624a8aab8af608d2397c7510e5d2aa61f68474954f23d44234aa583ce0162551c0af04b12a8627d85b6880b10142008604953f0084011825e953b163412b4a9b935a0e8a54cc0a9079529664278a58952f13bc2db4683809219543a28682952b154c3014a9386ea0dc423947218006023a35dc23311ea) (ReplayFast.packedGroup 6 0x2da4ebc5010b8104a64eb8853025218c44234bdf8472249e493864097b70b3c2ac4b5384e2248e2cb85c28253165c0948a150f3904a609487db04de0e1449188509627107c11a8921141d248e5ed850310aa0c2c280885708f2134c4eb8853053e1ef420f8b13141d04a62cb8bdf105a045c1f3885116a6165c08b83cf13ae214c0928641083e04a4381837f08d21864227885d01ce248a5efc81313ae214c5ed8bdf10ae2f8610a8b9d846a00dc5ce4bdf89a6212442684fd10aa23c41bf803707be1aa435386770d0e28cc05c812d06720684187888497b7275c4298597165620b440982150b7e1704138826f0f3a1f6c1f38851046a2f6c3544bdd8172260c3384bdb8cee28845a94bd984961ab405c4bd784de17025a9c29f0f79275e2cb867916a621444eb859704e209bc132879d0fb6204c416821504721aa4353891111fa00dc5758b9f10aa215c27e8a0296a70fc42cb89d7053a1fe44098b5304de1f6c08b882d147a1e745eac21517a708c43538a3317a307e45714bcf87e216fa5e5c4f317952f360fd8b1e97970c2c58749d793ae2f262cb8a02978b079c2ac49d78b2e275c33c4bbf8d222b8a5a9c5970c8d275e2698bbf108e275c29e84fd0a061fe442b87db03f6204c11c86a714660674571817d1789275e5e4885110aa2efc28c89d716a61c525e2cbc50f39275e18589d6979316f45df8bc906c20c725e4c43b0b2e2f061c783b2977f165c4278bc1177e21441f8843b0bea176c2ec85bf0b862af451b80c701e2022c00381af02dd2c3e1ec8b0e978b09ac4164bbf8b2e211c5df8597178221542078679102608e435486a7122223f45e2879d07ee16fc2698bc786160e9c2bc8496978b204c11c86a711fa1aa44888a03035e2bac3ed4bc18b2e2f144288bc10fb6140c5014bc58b2e0fc421d85f50b160ecc25385be9787165c2e04bc1908e2f043ce881304020fdc4a0885709c2165c2e1826b105a2a3610a8a8c9783211c2cb89a90f7a110c5dfc5f50c36039a5dec22504ad2eee270817d0a92092c5d684b49773175c2ca4bb7824a02da5dac20115c52ece0b483449763120c2674baf87aa0854598c991134928760978a42940b0f9c49541e383c60794301493388b219e43a9c58507891ba618584f3141e25a424d41c383be070a362c22f0022279215cc59b1265070e0b081c2822f09942e1408d89a602cc3c6808d0d8a1fc4280850311960c8c46283d908f20c2c1f58a1d14de234c2d486e9089e116c59883c901260ae433c858711022e54438811711d225645024117812616a405988a3110e1e2c38c86710ea612d40ba8baf108602c42a5817f00de02dc05c8061022e00b431c4baf84ae0aac16285fb0ba2216a5cac3d9024602dc4db8670857309bc134882910e2210c15c87789663161433c826f0c3621c2374c3eb078a0f2c2c28389012619e41d2826f04d21ba441488711086241410a82b9049129be1f58459078a0f2c2c2858b072e19e44d58269021e02c250ec5450a9229bc46949b791ae23a44df49a982460f6450e46c5811a134c3c68b31118a13f42cc88cb06461b1433b891110522e54438803707b2228c3c580b901260fac5c883cb0792210c22c83890b5a05f410a809711a60e941d18b490a920c3420b89b704662c6c25a46c59662231427e88cb0b32023436286930d5220a44d48baf10e1266e111899a975f00dc5c889d3108526a6091820111ea0b9c42d861b055626a44d588d29663134c1ec830b10522c3e598857b0af22792289c4ab0a0d02362898843011a22f42698baf118a2c3c3f8850117612c3e5d788c5161e22f25d8c8cb08f204941ea86310c3221c44698265059a170c2c3858104b2095c4b7809302ea151405b866f0ce21c5c47484b50ade2c025d7c5131086023445e85990c62170c13288708a2722f42698513118a13f428188cb175e1fc2289c8bd024a107c0468513161e1fc2289c3d50f1a1404191837f141e1bcc37683af0e0602dc2348093089e0f2a046c8bd011a210c5d887f10a06144c4624bb189a6144c46284fd11962ebe2d6817d006e190433786710cea1c5c4748a330346157c25a85791601144e20f8baf141d023605987b1117a049420f808d0fe22ec42de83d506fe144a5d8c709075e2802289c469089e18c430c887111a60b3430286070b1a144c12b84c303ca1562046c5bd117a107c3d8812507aa0e6c28188c5141e1bcc04683af016e024c318861904b221c416688d2975f1bcc1d786ef11fa134c320830b0fe214044cf88ca811b038c03c808c975b19943594bab863a0eca59bc42f08ae11ba4e4c26314ee095c12c81931391148e2918b369753089411382fa974f0fcc5d2c45912552e8e4c88b84974304a43814b9f84622e763538b9b9466274a5ccc3d107522cd4182893a972f00dc4e94925924a02e25cac1231401065627e819497270fac55a41958906133c265855703292e461328678971f20145c6c29b0f912e2e33c88b89713198c3774b878e1e126a5c2c3d513492e0e15e82bb0c892e061c683a496ff03dc05c46a584361a925b0c21b01322d825bec5df0c012dee36e847d0c6d2de634b8656862f0c5c5024b778fea0a6c3dc4b758436276a5b9c78f111624ea5b8c2cd04b12dbe23e8494968b2c945a2893a96db0b344d54b6b872a16525b4c0330175))) (q (q (ReplayFast.packedGroup 6 0x1aa438b8687096e335a619cc330d9d336615687788b93140c2e44cd786fe137c1984cd382fa08e43538a3319a533560fc8a8a99a7139c0ce4cd1885e10e40054ccf8a7a17d2666c8a90016002436a4ccb871e22c2664c259015a1c1a663c0870f9d32f6464818f04ae1b7c65e4cc5858a330e11182569983089465e4cbf945a096c1128706997b089c3834cbb95ca233a65cca2d02ca1c1a658c529196220a25d8c4ff1761273627f89cc996f127c5d482b8996b2cec3f84a1789d6285a659c8cb053e1f32384c92d0e112bfe24184cb15fe0d04288831a954729dc5518058860301d41804cb1853a1fd2657c593078932b629488e49957149424a4ca9853e1eea0c4c48b031213320f6c1ed1905329e1cb80ad07991dae2cd876a994b0c1c18788e29947178c1698602971318942a3c62710d1143e2a381b90a1d1c0e3818468941f0c2c1bf8b89141d328615087fa991b0d046464c9f842e325e2948c96993b02344594c9b8982180264cc4330819325e4af88e4983b166460e4c958042008c12d4c9383160b6412b46df844a1b7a648c2931085323e14887c8991b0d1c2254c8b844e1bd2644c225044e1c7a09ac2cd04ae0bc40c58134990f149447240ab844e29dc02c80ab04b132162cd881e85ef0bdc17983a69907196c33e893b01b2174c1414c69825e31a236ec02d017506ee36e81bb0c89320622b85e10c0931fe112819104b531f64558c7b8fd231e65e588b698ef22fc30688bc94af295c4384c75800e05ba639c9d70b0e14040c789c50b8e0efe1df825a945b089c51649cd8906059c17e84ce8f8b1f144e64c71881e27b2637c62b18db184c45f4bab871e0f942cf843b175531ae45085370a762232634c03707be02ea5b5c5e116d5319e192800900160bfc17e8459079a0f141f680b0845b002c1164c65873201dc2064c638012022a116c009064a08b45a64c618bae317e1bb83750c0131761d28c5b8af2124a46ec5710af623723b6c12910b21db4315885296f711ec5bd4c5984da08341038a7700b23156052825c961f02a41f4893490a31494326476d9836211c5878c5514c204a442c8c590b6e1db442b847910a20f3c1c7898e8edb315409488590b6e1db409488590c2604a442c810911c221461eb88508edb315409488590b6e184c42e8109189a17cc3b6884f12360f3c55a4c59825213bc42c4b0f961e216a62bca610b6d315609488590b4e168c416885d02122db2629c263141131460ce8c4f92f616da513c4f106160f5c5134c4d8aae0b3c301498f8b3e10ec1d98303131d312e345864491c3167c4704c4988b20f1260dc1290c5a216260cc483028716742544135828604d402c4bdb880210145ed8600961f04a430f8858954b169c486c21511f51dae1f385c482531dac3ed890d01662c3c094885b109e1db460c884718360fac308885d08b231142c085850c0a18041e388e7021e2a92622c3eb14de16fc2808322983304a442d8c190ed61f6c48680b30252216c3b68c450a020c8c3068a6f10b9191e2cd8646988b1dac3ed83eb17dd30462cd83e70b8a14041918c3c97df09bc2e3466f8cde02e231cc17b02f218e23b5c90d161e20b43b5859b0b3221444098855182223c25cec11101611dae6228813173a215c486812910b61dac26985bd09fa21545e5852510a20e3c587882d0252216c47886a70c8623f42078c4317dd311e21e8147076611d41ac831c8ed71dac50188528ed728ec3b54be786422fc44ef476b90a224344098be7161e20b43b5811e988b19e460d4c4386060eca497c4b9125e1c725cecb0f105a204c10a8b0f105a2e744864be7961e2f9c4164c4188b20f141e5858b072e02c40878604987f0e3c5fd4c3d871e0f9c5fd493f834624fc1264c3b88b20fac1e54c398b3624da61bc493162b2c541984c35842a26424bec50312f930861398a12921b1e744868271184130ce47483a097df04a4618885a921b1e741f7812910b624342e385c310a2134c2cc885506162fbc38a8c318a4a126a5f7cb0f17de20b2617c525185b1bc4615c6ab0e292f8e27e8be2985313f44be4c278b32170a587cb0f10253096166896f0986095a604c12f1811308e2928a390d1e235c4ac8aac961f2c3c610c8470252189c42d4b0f961e21442cd811707e2306a587c12910b62c3c1f58c18983f16641348c1d8a06170260dc12910b630663128852933f0c2c26c899e982f1a8411c4c15859a304e30283bd04b12c3e587826b0f3a09944238269180a1f6a608c6a90d4e244447e8aea961f04a442d86270b8616042c385c7108e304442e82cd12de095c2618b0e982304a4306885a961f170c2cc88550b0a171c269876d06460c2c4f18b0f0f392d662a28b58981f2444606c30b07492c8659086ee91cb13544724c0b89da0672604c037180f02ec596867097132e2419c4c058e9a2ed2601c52511c9291626a85a90a922912600c9830d1d2ffe112819104bd2fee1e48bfb07892ff61c783c9140a2fee0888bf980ea02c2528c3cb079229442c98113154519462418597068214dc18dc31b09510126024865100892fde100819c97eb0cc425987170d992fce04980ce97e324bc36b4bef925a23c44094bed81260f2a5f5c25b17d3089c11282fc97cf08544094be58d5219dc05b4be389062bf657e84ce92d725ac4784a119422) (ReplayFast.packedGroup 6 0xf644e74d2f8b5218444364b3d9a5e05442038b3c9a6715bc1ec83a29a0315bc2b687e70fe21fac1ec8d010e6e273a59ec7e707b215bc2b88941167934be1348d2b8a02171a203c5a90b5605442cd8d2f0b520544695859b02a2101c6998cef1a6b186c3ee4d338b36101c698c1510c321fa2697c83f0fb234b628085be9a571fb4694c2690709312e28084fd0fd517163f688c104d225f2203c5010b8905462d1840702a2230c69085a302a2312a693cd2714522b92693c57112bd348e1f3838f0b36263e2b6857107660c0c4b648a19a4220f20a8c60d02a117e6690886a82a3186c2fc8407016618642fb85ab0b52348c0cc81511a0215b41c783e71a4e20f4421898f107505462cd882f10e221a41c783e708760ecc0a888a09a4f166c08b4d23907e21b4663c2650709101e306840697a7331c38344078b46101c46785a3080e2f4a65bc5d90bb62232581c1f910c92bfe2b88d22880f186c2d4840710da23bc2fc476b82ea1a9c51981a0880f17e42d085f715fe33bc1328d27071e0f9c3b58323126a28145818021080e100465b83b29a4f13f43b54aff8b5216ac2fc883f11df0f9c4a045f98b5616a42fc8aff11de20fc4578265179623042cc86191715349614f88ca91df2bfc2fc85ab11de20e430c88ab1722165c30688b291df18642fc88ef09fa166450185ab0bf22bfc47784fd19ae20ea477c61911dd34862b6857109da149451f48ef979613e457f85f90b5620f445b8265172200dc1ec858711dd2bfe2fc861b0b5217dc436886715fe32865e5886a97cf21c465087be95ff166427e8aff140621a257fc4fd10ce15c41ea8aff006e2f9a68ec0931335344e20e8a5a98c300dc27988ef8ae208d435486a70cee28cc47780b898bf183c41d45f98b4617e44584a298ada28a22fcc5a30bf2312e4678bd38c3621bc5728a938ae22f4a514c529126f13b424a466794b6107c57345f98b56168c30d886f0ad615c411986a10d521adc33b85f9006e0f6450080b914b603dc20a84290f9e199c14187748ccf01c406c8667013d24962b882350d222ed2454c03704022192452c2010b7e134c01b886491432eac44ec35f146e0c7e078808a82a30e5c05683c9078e089c2cb845b1406250426284bf063e0c7412f859506b217740438a2902a1225646783eb117921962b88a890349213e2078571109e22ac2238b051491213e2b783d9124a0e8a41bc175151500ae2b8802b045d20764648269183e0e144608c0d115d0dce1ed85b680af015c4508373114a184c63047e58a0209cc49b45c584d2171202bc7e500ae186c43240578fca015c1378d2518bd20061378c1c8fcb0dcc63088a486e7200402b862710ca09bc1b9860d11521894109889480af015c3f248018c3e22823d2c6390495015e02b88a10c3e015c4508a93106e1e9443288a509ee0a4c14e881d109e20040fc88f50d4e28cc0ce8613113a344a549c7a510ca015c45086131a41226662581849123086c12347a580ae18b44504775852221621bbc159032d0dd614c885880af20741bb8d2910ca015c3d28a9318bd015e02b889906ea0fac44a4375906e1dd41b98375140a047c448489986ee34a443288991722317e30c889480af015c1b983750789015e0598d2910ca161408b837300ae0dd4693489986e60dd450288910b322f2c44c4983852621621bbcd2910ca0dd41bb88a90c0e347462f82ab106e162c2eb889d114a189444a89830d5e09140498a4c930722a469488651a3a260c41b4d298c3622a462f85d70c4e2292693c3cb072e02c2549c3f7152534961b983750cf20fac3a94d23824a08ba44ec58906e60ddc0ba817d113920ce10d88329a433474454470d87ae0c2c38685b69a3f024c1e64d1d86ea0ddc68e4a93829a2a4a68ec2cd0c0d318663088a899ef33dc3534d1b88f2136410b8a3e9a3307d40e54d17962e23fe47f88f49a2b257c58b4d1386ee0dd430088a89a23085464b424d81fe02da122c24d0ae20912687c8e912b2317263bc5e70c4a31da686c6270c1a21ca685c2651989342613589dc9a0f230c29288ce9a0b08043eb4d0384021fa2634c7f318d21eca680c4f909d61faa67fc86919fb18644394cfb8fd2183c3f84833857e20ca67cc59d0bea14f41514b3b8fd21fc420f8b3a99ef23f455d4cf586160f5c62e4cf3883a14cc489c5cf122533c600f845908e6019c4d04a87872e2a1a335c65b0cd6027a677c59b07e2045a676c26304b11a0e22c83ed08dd04c634181308d5b1ab41244ceb947214a450cca190de133a62c685930c0213041e24ce785560ab430285e310b133963f88ce3916633865e588c499bf00dc34a89d299bb23c44214cd78b322caa65fc1090b3e308e21a85f4826b098409a4bdb89da308a507c3d1141d24ce2f08bda84270fac499420f841e013c1094b9987a2335a17bc2f7173112de17984b6823f085408f4aff8b322bfa5cfc215173d32961308cbe98230bcc6524a0f89d6283a5edc34717b5300e1378c108c73006c31c4bbb8b562eea1fdc5d507f502ae00180aa96e713846014ae1914e2dca56ec21f15c1087610e8adc8dd713643754c7384d231ca5dcc5971771197600e865c8f87177c3e147fd89121ff2561c80115852af64278abc911b22844464323804a0c8a42cc12910b1336e0b0819697ef13845fb4cd78d42)) (q (ReplayFast.packedGroup 6 0x14dc29d829304592e7641c85ad115d22962088265114a219c3ee8ca10ae21044132886704661aa44888677047600ac4a0832315262804699846711512296208802b0ade15c445287e704661aa44888b9d17de1faa606c6270fe12fbe1ec8c0c973b25041918a93161b18c43f44a9388b20f1450ec3cb0b1609444d546d1881e34ca25fc8050bae333a24fc25107951046059849f07ce104425f86d10fba1fb413289018b5a1f62477c32317f521e6421829d0fed1c0e46085ad10791b4625f838f005602cc1918935078a00dc049845917f6104411d88a907be21e433880b8897f16fc208802b01661b4431287030fba1fa41328c4108b212fc2608ce90c0e18045b582ed0bbe28dc59f4703816600ac20885bf0c4a1c0c2698709806e2872381c4fd10d622dc132838f1882116425f84c1149a33a43038601021e2dac17685df12011b462df84fd082200ac05985710da21f743f882650bae0e3c61f84070982103c223843b0c021ed43f4844f024a0dfc1ef82330e1211a2368c5bf09fa134c208802b016600dc50e88c510d6175c132838f187e101c19084c1081e111c30087cb089e23bc1bf83df12ee1b440928702943b15b42b8823110ca1a9c2b18b0c920302c451b800891ef22f414e880491df231445b85d70876101a454c86904ca20ea208c627082121e62b888f6882302cc208849f84d223ba208c631093e29743538a330821127e31885bf09a6127c45487f0909f11644d582511499127e24f8a5d0d4e23f4519802b0b7e134c2eb856d176a1fa443c87ea893f0b8c0598275005616fc4a08323071e0f1449a84590126093c3f48bb9006e127c4278bc090f321e447048ef87ce090220dcc41107510461f88bb50fd109062df850103db0c8c61f412d973a0f12015c151005622fc0f6812d0fe507b613488450b5a23342808a02825b05446238a93101d00ae0a8802b11a6240442282650c5221ca015c151188e203c453888b0f1e16c42b78571005609a4137884510e616b409788cd0a0216fc1e783e7116a08cc4f68a1d0d421aa446f841b083e104401986b70cee1b043e9864b0532090404c809710b207b4173402b82a20424623880f114e222c2d8856f0ae21fcc11886a90d4e19dc488869f11de22d41ea89ed16922cd4580812d081e1f4c2fa829f05321464439885903ea04bc015863291df15c40a887f304621a9c47e81090ada23bc46384f310f217d42238bdf0fa523be0a88bef10e6099442285ad11de23325f7c57102a208c4354867717dd311e0a8856f0ae2311c13488450b5a233428085bf079e0f9c45a82330d5205ac4888c0d118d311e0a88c4704ca211414e890182a216b4466856d11a631dc50184d309fa231c4788525120131de0a88c7711a531a668688d280af015c678495b80ae256a633c05719a1316602b8c5898c7015c6314c5f80ae319a116c057045902ae02b80aa9547015c551413580ae04d2528c05714a1272602b89c88013015c004467380ae19ca563c057158d002e02b800a94ef015c53b4a6780ae299a4d7c057135d268602b89a0923f015c48f491b80ae246a02cc05700b1235602b88d4988f054443989250fe52fbe0598c6895cf20bc2d6886c938b1eec2d687cc914322843ec43bf90862d7c2d68553119505462d183bf02a2227630688ce82a3168c1df81510ade15c42cf859d11620ace30788c282a316ac2d183bf108216a446481510fde063c2b78571113a28b44e688c30566183e1ec89fe8567168c1df85ab108216a446481510fde063c44e80b30c1e28b44e688b119960f94159886f188e022a159c5a3077e0acc30888ce913b168c1df82b3119e05443f785ab10820984308886e8c1f168c1df82b3119e183c45d42b38b56168c1df88410b5223240a887ef031e15bc2b8889d07b22b9c44e83bf0b4605443f785a9119216ac42089c507b215bc2b5857104c221bc5f7885911ea0acc35086a914b61adc488840f05060e9460680d10606230c27f8c1918d611541ca85db08192fbe2d183bf02a21fbc2d58841113a16a446483d90ade15c411185dd04661aa448883a5181a0c0c46184ff090630642ca839518d5271644e85ab0b460efc42085a9119205443f7818f0ade15c445d83d5138a2b9e51689cd13fe230a44ec5ab0b460efc42085a9119205443f7818f016622c46658ae707ca10ec1d98bef145a1c1c112848b0b2a17642ed889d11192fbe2d183bf02a21fbc2d5884104c22cf630d886e95cf168c1df88bb0c3a21bc2d588410b5205443f7857104661aa433b8b3d024a2b9a59ec3df1192063c05b8093194927162d183bf1176168c1df81510fde16ac4e28840939f0a7c04549c584c21874437481d880e171621a84451119101e1d9835f06390efe2d583bf080e210c2cb85c4880f16ac1df840707d6317a2e2c3bf0b5616a441f81510fb2275c2d583bf080e0fac41d81510fb209bc30e882e877f16a41df840702a21fb41e785a30ade15c44c8881c877f101c1f58407139e09a4280818f0b8a161c1df89c4939f273c0a88cfa939f165c2e2cd3104d2275a203c1510b5616a4203883f0fb214042e28bef105e2f2430888428b8b16ac203883b0b8a183c42145c58b56101c2d4883f02a21f642808998880f101c0a885a90ade15b459e87ed115e17141348923119614946978bef09a6) (ReplayFast.packedGroup 6 0x1c2623382f50b7600ac2cd85990b2e15bc2b885c709a633946808037134a1c2445049a58b02161c61244678b76119c52e85c707d6269252ec5bb08ce0bd40158581134a213e1098459193516ee01585970b32166c2dd884f04ca33940a8811f0ade15c44508d0109f233c2384c70917960f645d7822f14b6334445b4a1b9796201a427c02b0b3616642c2858102a202cc13a811f109e119c318841a88cf00ac2cc859708ce1f724d2c02b0b2e249631887038c4e22f220dc02b0b36166463e42f58056166c2cc8151023d00ae0a8802b0b86106c17a870314360f9c33c8869117216b441d8377183a12fa381c2f50056170428089390cf20e1463e45f9916e2f2c45544678bf221c217ac46705ea106c01585c3079e15bc2b883850e0626944e28377183a34f452d8233083a1aa449288c486ef0b344f7858d04b2095c1de860703ca0dda4e2cc771a262e724d2c8711a26219a381c15111a6344c45a46c980422692233c2f508ca00ac2e181510ade04243648467183a27141c28a5d0d52244414f8b3b0e062e7259dc2cd12de18141de845f12ce15641a08511089626024e2c4670056307420d856f10d60e14433893d9a6e2972233c4670d92054408482f50056170c1e7893d053e27bc5ce89c5083e296a4f7c2cd0c0a0ef412c825d044a078c0cb4467883600ac2e183cf0ae21f741c2846710cd1b260a882f5083600ac2e183cf10e60e1459d8199183a1b244f788c69677054445a85710fe6119e01b8a5b08ce290a4fbc62510e12696011825c8d9300ac0a8856f0fe6307446688c7116a1986375896917dd0bd601585c3079e1704269856f0ae2140449c893d05ea340432589ed083a338217ac5e70056170c2e0893d0a0224e4255841b079e134c2d8856f14ba1aa4343891105ea312c5f787e685eb05444fb82f50d92198411d8ca5194124f6015893c91e718943f848a5853a00dc581880e8c9722b445985250ada15c451f88ac823f1fcc08f88c6897f15bc2b88991097d106e2d8802b0b8618c420d85478c4e225220dc6310056170c2b783e7083630742a3441b8056170c31883e70ade106c2a3ca5d0d5224441f584bf91562fbc45b441b8056170c31883e702a2286c1e785c109a60fac2b7857111561fa44f68037081e34bc25f44119156110c3e341a9881e229208fcbcb116900ae2b78571023e09a420d82330d522444479811f083615bc2b882330d5224440158b8504de280c2a3402b8ae2106c11986a91222047c134856f11e6047c134864b0ae2106c11986a91222104401585b10ade16fc1e789ed081e280c44a883b130216b45f788b9116e120c32881a9139a2ec41cb83bb1349192e2b8841b04661aa4488811f04d215bc32588f38a061404381cbef0e05192e08f8269005609bc2b8841b0ade0f544f6840f16760c8c63b898115ce15bc2b882330d52244458089c50532175c33b864b01262fbc38185370a7608b422f88f29677104408f802b04de15c420d82330ade1aa44888b0107aa27b4207863110e21efc2eb898117de21ac328853b15a206a44e6845f072a037420649a58bae14ec5dc800909630204206441b8822047c137886704d22e742808a03032b18c4455411f882202cc2b7857108360f3c2de84b104ea047c3f38a0313da1fa420e8b3a823f106c1e7856f0ae234c411986a9122206544d2811e832b34c40ca841b0b7a31e208fcd3108360f3c2b882330d5219dc59289110ade065405984b104ea2c04670829f023e1eea698c1950962106c1e78411107222b447886a90d4e19dc519803709e6333a0cac0b3096209d420d85bd079e1044015856f0ae206545ce89ed1406103c1218c77083a311e45c85ad1075090e2eb8d3b08be311a0cac4b108360f3c2b785711a7e08cc4f686a90d4e19dc5198195083a0fac41d80370172090c6984195883615bc69f83cf0ae227b405984b104ea00ac2d88195077634ec44a8467165134fe05984b104ea106c2de84110056280c4558195077634ec69ec625116534ee2eb8d3985d21812650cca110cd31e65018c78914b14644c044b1896210442b78571114a1f9c30787ea9a6f1aa4492c91117dd22962588265114a249465044b184ca106c2de84b10fba280c5864d2f83ea2192258cd2f04ca106c2de83cf082215bc2b884b11a6e219c4f68a03083a21a269bc41b04ca34bc31384b18b7a0f3c208802b0ade15c4602886710e221b411989ed1406138435486a7081e21a43438a33130225dc01b853d09622d540d14d2f883634bc13287dd0c620fac3f44d2f84ca106c1e7856f0ae2229411986a9122234bc4d2862707d621a2698c4f9034134be24185bd0ade0f3c2b882330d5224441d2830309521a9c5198265124a21c429e8cfb96aa2b8a59ccb390ca522962088265124a219a20dc4110ade15c42df88a508361f9c3ec82330b5a1aa43f6891117de312a20dc8a5016609d420d85bf09a61044015856f0ae232944508cf18e1208cc5d78d210d5222dc33b8911140234cc668c115081e2ad2384c709115932962b88037194a08cc1ec8bcb0d521a9c41e86771466333e05c824303413296459886503f22d7220dc411005602cc2b7857112820c8c6208037173a08cc1ec86a913da19dc488840f0172024c1e4858b072a311c63b8b85083616b445c4c77919616b44214c479302)))) (q (q (q (ReplayFast.packedGroup 6 0x54407480af0fde1fcc2d387d9059a262c4d585d715ff187c3f8498b805602bc3f788a18c561fa208fc43907ca319c00482fd125502be08f861f015e047c0158d211185119e21c843d18c50a2e1f28c7d178102be08f861f01d2119c145802b0ade15c44c5878915fe177c2f0888d015e17fc16789a112360e0c2388473081e0f3c4f640af81d2119c1458aff0bc6216447a86a90cee162c057845911420f3c191803716132c241e640af81d2119c145898b15fe178c42c88f50d4e28cc35486770bbe00ac2f0888d0b0216343c4856f0ae211643038557123602bc207835b13da0f3c23940af8f121164303855712362ad45b183cf015e00dc27c8ccf10812bfe0158789131615ac2b889ab05560b3416382cf1342210442c891b0b5a23d446486a10d52116435b89110c020a0c2a980d10da2263e22c8b63070622341ca840c931700ac05988b10b42332c1f2807f0bbe17844468c7d08722f0203fc3e508b20f1c5d785a113560b3416882c7059e02c448d807f156a2cdc3a8843904590a2e0a8802b11a2187c08fc46701d20a2c08f898b0b4a169c4c7884311961e3416684591356320430385df0aae2d7c48d8ce507ca28da4c7c5a70166175c18f89ab059a20f45e5883893170a2c01588cf118600ac693411f81d2119c145802b02a2234446988c709e2047c452c43b0b3e0e3c1f2898e851702cc2b78571051616942d388a515fe0f6c5d4858d0b02175c2ef85e11086232c3c68b5f059a11643038557123602bc6388b62815f0e0c1ae835900b2262c05784c304bd2ea62d38ba919e3169c2d2859d053e312422c89ab0c020b3416882c7107e120c2a986ff08620e545b5840d1897020406f4c498b3a10fc6254aff95fe16042c585d70bbe17844598b5f18fa0f9421c83b295ff169c57f8ba996da210a57fc5a7063e26ac1668838914b0a2c0a888d309f62292576c43b071e0f942ca8ba917810a2e015815111a2233c14588b1053e1f3c1ec802b02a223442ce87871106227c52d840f082e260428c853d0526202c42c87a183f20252233c56f0ae2312423383db15fe1e8431087c911ef10a44f647a181d215c43d08aed11ed1e863d08c4908ce0f6c2d385a501d22bb445c883b117a0b342eb859d12de18142a9845f195614ec4c08cd1881e296a655c0090016003257fcc490c3e03a4576829f11792bb63158c4892530a7c469446798921e8423385d7125222ac31088b292531e8423389290bc6175c2c68c490b4e03a40598aff0c4220ec42982cd11ea1aa4353867714661d6c27d80370172024c576825e95ff22f43e883e115fd24a63d084670bae31242d28929194332844654ca5801605b2494c7a108ce178c2eb8c490b4e03a430f892897ff103c4894929917a210c42d83e1059a021c01b871f17fe024c49488f488cf3124233862b1155328631088b888cf119c30f8c4898fb0c64192800900160bea233c467189203a42b8862b11ef22dc11a86a711fa28a447b4c798012002c37244679892169c2d2862b0b4222e441d848308cd2bfe01b8afe98c316842228c4b8a76260246dc8db092d1e860a88c49117e03a43d0862111a529062b68caa8f43054405987a1117e00dc57f8a409663199c59888ce989300ac45d80e9006e0f7c09a802b053e2bfc3e74b518c4a22ea09ac625119d03a607481350b6b18b43ee413581d216d4074864b026a2d446248c24934f088c4d34c499892219c22c85710bae18042a284f7006e2f2c435859d0466296c11786a7081e045434285f508e2146429e837916aa15a2624c0b3063e309630f8870863f11641c783e508760f1c2378075063d2d4631680e8956301d404540e9805621bc07489c58c4e233a1bac8b10646332c22c83e5078903a601587ef0c9604d42eb80e911860dd45e588b08c6710fc218888c86eb15b42b888e10462146435388fd126d03a63258135005621bc3f7828b11620f642b8802b051622c411988df0d821a9c34f86a9122219dc2ce8883113e15bc52d840f13022d441d28b490a3231ac29e820107f2320440582ab039a0b9c00980e90f9e18cc1ba428b8bae15ac2b888e118d6320422b834905560344145823115622162325c64b138a2e8e3168868938b18ac325c02b10de17e631888ba88cf0e3c2ca841b844a089c00642f58c5e1fa209ac15110e6054451a802b85ea02cc233841b064629bc325841b04de119c17a802b0b36165c2fc8135079e29744e241358bf20bd4191864b083609bc015858507920f145d785c70222256c20d864b08ce0bd401585970b0e15bc2b88ba307aa2cc463b808d026a1f425d1c02b0b77166c2cb8d3c8837119c17a802b0b0a0c8c60a85bb0835240648087ec8b7716ec2b78571174600ac32582f50b3616642c387e7173a22b413283df18c1304e2c08587182530561f58c48975f008401283c8970b0fac22c88a186460f1217ac2f50c9609bc28085c707d60f3c2dd88a11a2617e2450c02b0b360bd4325826f0a02171c1f585bb0e131894455464b805616642cd856f0ae2192c433860f10d5192e31385ba8bf300ac2cd8599097d16ee015859b0b32165c2b78571118a183c45944678056166c2cc81510ade15c4463860f11690bd601585bb08ce0bd438483eb14ba00ac2cb85990b3633942b78d01114213e42fc8baf0c9529762c085871829) (ReplayFast.packedGroup 6 0x186c55b4b1192be12fa579cab714062942527ca4f0b5216ac41f4ab790e616ac4174a51941a16ac30e883a94232a24605498f8f6616ac3cd46118b0a18424c5c6270f6124f62e385fd8a020c8a159c2b30bfa21ba327c0830e0d17f630d88d0897f15b425f44c9883a22c42118994897f13cc57942b3856617f425f84c907ee171c2e185850b0e193a3a8c62711a5193e1fb860f0c230c8c4f1460f9a1213144f144c9805613222fec4bf005609ac264c7b30f3e18443d844bf8566165c33c82b3005615b42b8826b01d22f2426984fd0f56229411887a70d4e0c2c58842b3856612fc26483ef01520c8c52844c987de13242c385c289930fbc0548d090b8e131452842b3805609ac15944bf80560ace3d9879f0c3a1ea20a8c56d0ae222cc462830b09e625b2074c7b30b521eb2057c45f0c0901fe6608cc8805702bc25f80e9005616942d3807f02a220fc22c82cd04c2181436f858d14220aca0a8c02b0b4e02bc074807f097e11641458aed016602bc25f80e90056169c03f8459051615bc2b885d7063e33c441c860f107901fe015815100fe0dd630f88d280ff054403f88b5005628ac4fc8109131501fe0a880af01d200ac51589f900fe24f4463407f84c2063c51689cc805703a425f80af00560544468878900fe232422c85ad10820b3413086050b1a0ace6498aa31236083455b407f805615bc2b8807f11620acc015807f116212fc0a888d101d202bc22c83d90f1215bc2b5857109fe120c0c6891b04661a8435486b7122234cc1d2840f06062d8c1ba855309920aac16389a10bfa21643aa898e899318146408581111a0d7425443758f12180430385df0bc226841c1888c80ff03a425f81510056234405780b30ae20c7c22c838f00fe0a2c11988cf1a0e11641f2838f078e15ac46f874b0bd2103c55a8075027a02c2145c18f059a098454e860480ff01fc2d085df0bc20a2a074c56f0ae203a41ba85a509922304327860f115d193e07484bf02a200ac327845907ca1b46191892a899303a41ba85a510da132431188ca899303a41ba85a50b4e20fc25f81510056193c22c80b30bae0c7c2ce8943135622bc16c83db14b6103c2ac85370be90dd601584c9118615bc2b886d1005603a425f815106ea193a368c60f11610dd61cd8374899300ac2d7802b01d223242d68841097e05443278459016615c42eb831f0b3a250c4d588b105b208cc35489110ab214dc368898081d3132407485a70c5a20ba264c75102a200ac074864b097e02bc2b8886f108222c411986a908b2244459888c309fe120c26484cd0aa634cc2078627119e175c624859d111a27341ca840d01022daa598c56f17dd13260ba857104661a8448284bf00562cc42a984c9138a11646248ce7111a09141ca8d1e966312fc22c802b128627123a8c151005603a432580b3097e1d442d3831f15db187c4214751805603a425f81510c9602cc18f85af919e119e313886e860301d438340e981d20c043168c24823f10bc08f430181d200ac437802b13890a2e233828a81d302bc2b785710602175c2d7875115da08cc35489110c5a2fbc435859d031e120c4e68c7101d12bb631688668ea312fc37bc0b3063d16be25f83010bae179c11d84ab08ca00ac0a880b30ade15ac2b8889f11061e1c3c4831f135616bc45882ab05a6299c37b823310b2016c1ec86a10d52296c35b891105020a0c5a483fd0376034c21644d18aa61224268455b89d61252180c1510212054401588d1015e063c2b785710602262c45a83db0466296c354840f12221d442fa8bef118e13fc24185370ab613324c5c4bf015e10ec2cf83e5071e349c203430182a200ac46888730f2202bc0c784bf0ade15c44c58301116a0f6c1198a5b0d52103c48887510bea2fbc463853b0a6e33344e68455072a103406e8cf88603167c57685910602097a4c5c151005623443c880af031e15c4111825f01260c0445a83db04661aa433b80b70246262a3a8c59d17de231a180c59f071e0c042ca464f93f22342325ca2b11a112fe32787510b4a192c25f88af11720f6c52d841d083e32ca508c0030dc912fe32587510b4e193c0578a111076063c1308a2d139a12fa508c64b0ea2169c32783e1142220e452d841d083e32a44214a11815e063c5d4864b059a098412b858d04ba0084049875107c215c4302811112b60bc408a8a108ea300ac45d864f0ea222c2562c093158924f62b7893c8ea300ac1ea856f0ae218c4598886e8c9f1d4432785a511720f8432585a7107e2ea465080af04c20b3436f8571053e1f3409282330d5219dc05b809304b2089c3724751805622ec5d4864b0c9e1d4409a4d31810e1c1a3a8c02b119216b442082cd0ae2175c14e86051016117c11986a711fa1d4465688c28ea3175c46485ad10820e3c630888d19821d42327c64b175202bc32785a71a6e20ec0c78261145a2734698861f117934de315864e9a63098416686df053a05c2327c64b175200ac45d802b026a02bc01585711896230c11986a711fa15b4275829d0c9e202a625c5d70b3e0a7c1c7872b090631842ca888d0526117c1a48605021a312a697c2611982095a693c48318e21652680c44519550c062458300999f0b4c111825e98e3063c5f48bb098cf1a9c47e8498975305440158c6f11a1262e14c87d281d30e5c2ca40af8056)) (q (ReplayFast.packedGroup 6 0x96c11b81750d421a9c27986b7146623f424a89bb038e067a308c789029229dc0d444bf802203a401587af11a216ac42084bf07da186445d44bf8b3a120c05482630f1206a406782cb14ee3304033825b032221d42ca83c70bb617b4554846286ef0b340d480a105673304383819104ad090e04282fc8353098c66082588273052409c805881d3004401581a901d2090c1388c710022090c1f7824304e200ac0d480e91246170c2c382b3188e189463b42b3859a314a121c02b035203a448082cd04ca090c33c85811355090e01581a9120209941c280e90f52090c52e83770c4a1ec42eb829f1675090e01581a912020994491898e81d30acc0748a4f07de18442e141a992d206a413883ef0b86171c2c0884f048625a40d4827107de171c25f87090616134c4d2856d0a4a124c38a892d0c4a23c441d4709897e06a451e8708848712fc0d48a3d048622dc45683d11a2512fe0d4827107de171c2698969134a248c51e82430ada22cc4628843077f0c2c4b541a9848600ac3d581a9070a1e9c1df850115e61e521dfcbc30b8e1ec41f58a10835300ac12187ab04ca1e6c0d487b1097e134c1df44bf805606a43d8824304de1e543d584bf0b362bcc3d344bf8b7e280c1f387a90f4e107449e84be835300ac121826f0f2a1eac4b484f3035229045d487a6948316f41328c3f09820ba459841a989e6165c015857113320f3c1f387a7061606a41194a118c4a1ea24d2c2650b8626942e3424392d200ac2cc84fd1272250413883cf14060f9c3d48243131f18943d8424384e200ac3d38cd70b3233441214969805625a41f787b307d618643d4496980560acc49c85c30b8e161c2c285970a0225a4307802b0566170c2cb898f0c1a231c69087f2931f234c2d5884292d300ac3d9860d0f6124f64b48a50924b02a44cd42b384e209944c7401180220acc01587af124a21042d688c9127a22ec2d789e588b21e244a185530aae247c3198682932b178422f8600927b004440ec63110dd0b5e2eb838f1039084e0b3870682a326544584011924a0acc015801105ae2b9c480827307de248c63b832304260542480c79b0b5a1eb216bc0110056140416b879f1292324a16bc0110a020b5c48082731925240601587ab131600ac2808999079e0f9c3d380c5861603123a8c0090e350b5e00889e1005614042cc8a030ea103162b7857113c9004649282b3127a004457380c50c4e31da0a8c629188d03161f7899909a6248c19189010ade15c41008631188e11645d383cb173a0314341840f0466296c35486a7122228cc1d3832d034900461598925002224f43ee882f02a221c427c82d710d60efe6158a4085af278449e415187de15b416b89e109f221ac4788b630d4e0c2c47e8867092a0e3c69184450a322ebc568808509121f0c1a28163177100461598925002230341598925002224f44f08631124a13e4159862702a222f44628d23087210bc22c83bf16fa2d7a452c00900161b6a25ec1630f85004649e83ef05ae266449180110c621fa422c89430aa6130459f83cb087e03145c942d79332175c22f839519d2180425e8bb8802324f41f7899909a6278449185970ada15c4100863105ae04a44528b63142208c443282f30022006c35086a70d6e23f424a8a290a32149c4c089451076224c40282ad02f20a8401a81bb0f9125162eb8459128610c421f8553045922962eb85f7128a22dc2ab84c108b226ac1e580a705b90b5e269857105ae2d8c11886a711fa28a414b88050616229440142d78bae17dc4a288b70aa6130422c89ab13960f2c16b80c50d0610fc62f4a118ae208045084af389f22ea249ec02b0f3e1e6c13a85ad0f5a24f41f583e70f521e9c579802b178624e42698ba90f552cc62eb8602927b00ac3cf8923166117fe2c6858b04b217fc1e341bb8ad615c4141828101aa035c069863703752496492886f056624f464d4b1181522c42549c4591525326e01587af015218c445d8b1188b20fb4549c323079524f601589250f5e02a44378789056624f44678629117611641f683c70b160e544d5860105b2299c2a9891f111a27f61c18472927b00ac3d780a90f12175c31888bb08b20fb44d58943078e0b642a98395123e223421f8682924b249413489fd07de24f465449fd84d20e1460f802b0f3e1eac3d389fd09a62ea24fec02b1786171c3d883eb162106a62b7856d0d521a9c48888fd074206a42494925856624944fe8a9318e30c8c1094a9387d60c8c549494b92960b9a4fec02b18e227f4598879e93fb0fac22c826b195227f464d85c698e30fac22c8bc91246250c2608a9294af0fdc49149258056249452b8cb30f3d295e52b8c7119670c8c654c3ef04d6278c2c285c294af165c52b8ca184d6284a649c3ef0b8d31c601587b100562c4631487a8924b249427e8c710fba21ac015879f0ae2243c588886698e3249427e84d314ae243c31888b711562ea61858b638ada15c44b64a5780561d42492c92500561e7c13585c10b2e295a579c6290f6124965798924966300ac4c54af38056165c2e0826b0ea318c43d442b385661d4446885ab10811d46527802b131e0fbc3a882731a552ade313884294a315bc18583d107411d465278ab714a22cc43f988450ea22bcc2cc859b16c6231a3a8c4d309fa231c3a888a516c722d461584be9663) (ReplayFast.packedGroup 6 0x174007496585f22dea307c3ef0c1d143e2e9850e90cb004447d42198432259226dc4db10c929760088cd88ca313f4328477980221de2492c26312491cd600887348e6700443994837887620da3f2c59b0fc9296e20783a694a3048c05b49a58aea2692527c3c907122fba525c2730f3126fe18589be948314ec5614a3f8bb2176c3e24a2b87d625020c1c15503050bce17982f90925286650c8bb48bff00dc0d1401d803a005c00d85ff0345284636f807e93ff316c1d349fd91fa2b2a4fcc3a3065a0e9a4f2c30b116d19ae00c866a93a30e5c05683c6934b2d3c36c400f801e01224c8c53f15a1263e656886c9313112421b8ad090eb0f3c36e442d93120b9a06cc38b071a03621fecb4907fa10b21aac21910e90d461a8835492d309cc4be496593222e0249ec17d17ed248601a8638863b0c745e0491f846a24841d447518c321d42484c7cf123a270a480c66509712286275830b18660cc204ec38d01392266115890890eb0e344f6486582fa2ae2427c17d106520de21a8d008ea3186c434473f854220121aac35509351c2618588068dff020c36a46c98cc61cfa333c267015225d4066461d831e2732308c267015215ac12c46098aee15cc51f45ff949612e22d9c4850a2d15c613585c28adb0a5c3fa456b8b262fa44f1452f8c3a185443744bf810a1c1a17accff0c62186c45f41df83be336a145c76d10a9090e08c81270c8907fe0ff80350349067e47a885a8327118c1e640e991ea04a2062c1c502d900ae041871e8023031400885a5048622e44fc802b0f5a0fb42d3883f01522a4a062c0110b4e00ac062819305ea067c3cd87d908b20fb4074814d156a11cc1ad838713a20b1c30f88430be225120cfc2f5018a12fc0c78459033e02a413383ed14d1067e06282f5097e1164145819e897f0bd40c980c5002200ac3ca80a908b20fb41e3858b097e12f457f42f58022169c17a856c847f08fc30242f5818a064c008802b0a5e0bd416680a90076228217ac011032602a417a8267031e096c5168225001a18bc37a42f585ea1f720f5c44505ad064e0628011005603a40c981eb0ae20b342d182630ad5168e30f87b08ae307ac00885a715d915ae05489ab07da17fa0f5c0e9018a064c00885a7005607ac3cd845907da05344a1847308de154c1ad84310dfd07ae0748193018a175c5b641938022169c2b58193107618844214193802215ac01585a30b6603a40628571059a098c36480a904ba064c0ba82f103d62a2a2d1c7a90adf18843d8456b8022169c01585b30a5e15ac2b6c62b107515ae06280e90bae31342b882cd04c61b2409c82f103d602a441b825c8a5f18ac3d442d780161d42074c011005603a416b83ed099318b43cf40e9802203142d3819f05ae03a4417845901520f1c2c584bf184a12f622c89430aa612f225fc55705b2182225ec4590796009448f8683087e2b1a16bc0e910d2090e31580108353006c44c419f80561e7c074c62d0021031600885a3145600ac3d98791015203a4062819384c604e40c9896481d300442d1802b0f6603a41f68c6f002103a60088a2b0b4600ac3d980c504c602a43c880cf01d21fcc01d803914ed03a606280110b4600ac3d98a2b04c602a4067802701d20636407829d06e903a600884f7160503361218b0e818b00442d189f280cb099c0c78beb176100ee133818f04b90046015801101d21e243d7803b119216a42d688d110820b3413180a904b209742c682250c0a078c0cb846113a2016201dc02b01d21ebc00880c5119e00ec0a68b50807703a406288cf00561ebc032803a80af23c4420403b81d200ec461819f11a2031446780110a4a06a41638859097a22ec5ff8ab4807703a406288cf00561ebc03280e9033e234401587af031a00ec05184bd117629e455a403b81d200ac3d7819f11a2004401d80cd018a233c02b80ce831b033400880e900561ebc0cf88d100760b1c062818d019e028c044870702d20a9a0c6c0e90022067c468803b018a233c02bc05716a100ee07480c5119e00ac3d7803b00cb0fb45a8403b81d2067c4688011018a233c06682f100561ebc3c4856b0ae200ec0538673101614b411888df0e9617a420784c9156a22ea01dc2f10906033c032803b09fe256c0c68461097e162c1e341c7831e3162066c0e900561ebc066801105d206a6074819f11a2031446781a901d2067c468802b0f5e071c0dd82d7111a029c3c486070aae016425e89fd117512f607480c502690b5e2f080ae838f03a40cf88d1018a233c0e3858b03520f1a0e3c9ab16a106ee2ef8a94835311645a8419f81d22274062c0e900561ebc0cf81a90376279445d88c307a203120ddc5d70f1222c4665859f07d20b5c244859507d2167c2eb8085080e0d142f984bc835306a40dd80e900561ebc0cf89e51176071c00844bf85e21814032823f88c201620ddc0e9108200440cf87871106227c458829f18960a4c14e87cf0fde216440581f909f223d443286a10d4e00bc01a86b714661a7c0ce8b67047e06ec1bbc52f008607320e3c3d10ccd06a6008819f005603a43d7826306ed067e01580e90f5e00442b7857111a216ac42080a90c220a7425f880b1186067c1e783e913fe22c20cfc011005603a43d785ab1082098c4928859015218443c4856d0ae206a406782ab14ee009c01c8cc10fde))) (q (q (ReplayFast.packedGroup 6 0x11644a1812305c6015c42c86c3081e10fc218888d0aa621041ec821b028a27b4413405780ba0a5c405805703f6252a0a2c8c90b5a1164191805d071215f41e680930d59036e06d81450c621f220a2c0db05ca28d42f3829917d604a4318873f00ba23d446f86c10c621dec44988770d52244435086b703f60b9c08e812b07b205fa06dc0db146a051431687cf086e10fc21887c5146a11644a18553143910de30d80e7143226ac22c83eb172600941feca6700d211b20edca611385051606d82e50c3628d4073844305320a844c08c1b11ea085c35086a911be1adc48886c10c5a05140ed417f842e05fc1408283036a196c33e86f901b20ff44f641db8c36039c02e880b03f60b9c08a8883113e1e2422184650bce26ac22c8a67128611bc2388511079e0e0c446817f0eaa076a0a2c443143226ac5c98025028905fe2e985d51349036e1728a3505c602cc06d89090c621f2432580250a29036e06d84370892103c5a18beb00ba0e6c1ec83550d461abc3388631164a21dc449883b1956085447887330a1a27b4354838b12220ea41858305061a22dc471865102fe22e206dc61b1686039c1718299129e08cc35388fd0c62260428c8299182a14ec29b8cab132a0e5422f840d0c0a036c4aa4c158de222da5f5c62d0bf12d0e30d80e705c6110c581c2990d871b0c4c04aef989214dc116490992121eea361c9ab08b21b0c083894312ab079c16e494f842a085c41646c3935611645f542e585ca253a240c39508be2c0a172c7b9146a30544aa8b4303f6110c02e82e505ce04545c942e5968607ec22189810a321d9435f86c312b21a1424087d709f22bbc58582e510452bbe22184571902250c16c854511aa2bbc2b4448198e6307c2408824982b25543b282e30166192a5f5c47111ce2e761ae83869703041c16e4b4d89de0c2c67a8987075128d63138a3515c318c445e4a35905218b44678a35180a1fc251ac78d0166311250ec323143319e41f58459143a30524c9c5df15a505160a28a668d8b19e41f58d2d04e9192e33c8c4504e9015e02b88268aab23c410a86a1045e2414195c033005a2d42172c52914310abe169825683b70e5464c412f824603aa02ec05d025e186c31388d30b2e076a02ec6310c3604bc02e882b03b622fc33c826903c730143f9405d825e186c31388d3108a01742cb859d11a2192c41588c707b623c446b873b152d017630d812f141a186c0978845055a217415b82b505c6189c46980b305321f4c091882b042a08cc35486a70d0223f40ed8a030cf20fac13a8d2d0a06233446383d90dd608bc28c805c83b704bc30d8a3480bb0a643e980e70bea0a5c207843f0862203c4f680ed199a0e2c021805d0a1a2b82097c2e517d61b142d881db10b20ac4157832b055604bc31881e2893b10fc161c53f1301093622182a283c70f6430d80e7166226ac302845f0efa224c23085b110b223d4353869f0d521a0433b823b0b2e02dc05d824d1956078c5ce82a10a7e1f242fa840f06aa03b402e866a83c7224c2cb82e3038a07ec0f182a2849b14442aa85f500b2103c02d83550cd5078e071834b0892003c4c9898083b718c430d82ab025e039c3028461065626ac14b8b81173a0f64097861b01ce1b145f582390d4e28cc354867703f60a643e4889304f616c41268a510126269c66781e304d205d40ed87e9033a1584161432b825e186c15580e7065626ac3188bfc865704bc30d82ab01ce2d3419589ab09392d364d58b4c865704bc1ec861b01ce0aac4d58beb025e186c36282b5056e0a5c31882ab01ce181422f88f10d5219dc35388fd166215142cb8b9d065628043f48501159622dc62981bb1955314e1af853b18310cae10a822f117200cc1954c4b91ba219254fc3db07aa26ac45d46c58c620aac30d812f01ce26ac25dc62d117504be54f86270b16160461982ab097604bc1ea86c4897712ec45e46c58c4e2fac6198a9f0d8a23d435486770b1602dc0498631117a311e22c8a4c953f0aac3138631153d30ce313862d119d2ff642982ad10752a561928a9497d7186c5d780e7055626ac4a74bb187160e8a54ac00915292ebe313882897531f4422088bc953f26ac45e494f8c6220823f0c41f01d51b162eb85e310b50b0e68c894f0471078e11d82ab10b20b0c1118ccf00b62a7c0f18058897711645018c150c0e130419144b591be23d2126c0f9049912063758822865723c435486770d421c5c10a8011045e02dc11e8097065615e424086c50fc10cae25d832b09692e9e4418787113e22341a5893a8a2b0fac62041c38a2a070a5cec9ab10092e063c7877b16fb178c4d54b7b843e06dc4dd4b6380061c6a46dc57b11b52d461238249030205fc4ae44998af612625a7c27507092b9e2c585d90bb62b9a5a6c29916092d262798b1d963a23d259dc22b05f91276318883a8573165c1f888e10b7e14ec29b849d0572318a581c3cd00fa10324b0c961104d2bfe17182a895e70fc45fe4aed81c6022a159c2b311912b9e63e83b2958f09cc4914921805e248255cc3f705e92aa62cd85be909303ec038866a906321242e888308d5b1ab45284a9580162d32549c3eb124527fe2ce882286230c4429389fe94f323d4413470d89de1c32007c017001d29a62d08d268a1f147c28744db8b5a136a25ec3ed0979101e2cf8406801f) (ReplayFast.packedGroup 6 0x1c8e1f18a968e07021c00388150e06022c11c86a711fa059c43588d50e451c0e1398c38810f1bd4043881504721a9c47e895310de258443882a902d621ac643886d0a021c0a4b0c95310de235451d81af07ce248a4aac4a10b29254e40a823911ae1cec37a80850f3e00441f1894b89ea16da484c2170aa923562cd886f0b3e309243ac55d13a9212604480870f3e1bd4571816916a91d5635388fd0a4a190c618840f06061b9239fc70310e11c8e04386f502ca1fec656886d07ce34b2381c42d17111be652b85d705e91bde19f83470a811b961f38bc08da30f945e046cb83f2302a362c59707e210ec470858b07651b0e38b89050a9213840be86ca8d5b2ac41e3455589de151e1f18864886f0ab45ba44118dca135c36d43fd82b22ef2080c1010e690c260168309067104160828bf8832b015c05980490aaa151c0ca87e7086e2c34150875f0b2e175c21d83f1093a238429c8c6308ae32041fe8b36832b15542a381951a5215542a38195016610420cac0570d5a0fac0ca46ad924606bc4cc4547981a15542a3864b0c4e1ab235fc22706851ab6134864715c119f61348501031e28c42c884ce8c9715542a380b304830f9c2cd82408c7f089c557463388be0d222fccbe511e1155602b88b1009227142fc85d7052e0a842cf849d11c214e4446845719020d2403b89c083e70f9455a404983e6155402480b3070a09a431387f1063e2c322aac05703e601243f382690aaa2a4c0ca455580ae22cc0f980490fce31cc4578c1f115a207c11c86a711fa321a024c0490fde10de02b87e705c602cc5a74049809210dc0f94551931a32b221bc0570166104431888ab179217f4537441187ce26642fe8c3c83e701242fc80570dee22c2095c0930ef104761f388aa80932bfc02b81f30092047409587e7088e05cc2eb85970bea015c3f38c610a6e2cfc1c88b0d05630fc421684a3076504ae14c885900ae09a460f812b1006191c208412b8b2e275c02b812b0c8e18c445b8821193e22e2095c8ad103e327c457411d981a18c40f980490a8e09a43238702809307cc3f7880b138a209c21b88c30bf2015c45884470bae227c3c380e30bee238414c851910b223d435486a711be19dc34f88fd0d0a1b040fd88e5039a072c46481b9036a0ac408e812b0c7e1c8c2a884eb093615a41a6830f00910ac644f87890f0e038c17382ab0562180c3028c810376155c22e888d11aa01641a5835d00b6012443a8474886f015c45885f90bae0e3c1f2845914d21b42208c631100907ce21b81f30822175c22382990aaa0f9c2b3c38f080d15562eb85970bea318429b822d0c620e442eb85970bea155428184a30fd20fc41d9455587ce2662208c43703e618c402b85970bae038c1718411160622aa0f9c4370bf2210414c8859104e015c0f98a5c886f18c421b444987ca2e9221bc44900ae0b8c05984370aca2adc2aa87028acb189c40645558a8e166c1f8842d1a5a140c313882911963444462454780ae131e31388b28893015c42088bb03e6112442c82ad0ef2209a224c841104e015c45d81f30ef2178c45d82ab135510de3f387e904ea191a216c59b179d07ce458809319960f944a940578c5a015a02ec4ef0b6e1cec47489591699015e30d805705c6234402e859718d1017630d805700ba28320f1c2391055017602b861b1056017430d805703c5017602e80570c3607cc468405d80ae186c41588d107d6017417180b3108a23c43bc86a90126244431388d315262f2413a85030bfa293c46342e593fe20a20bfc6270245015e3168056825f00441ed84f50b6e1d0c39d892d11d226fa02bc62700ae04bc57085970bf104be3138057028a048c2c0805d025e26ac169885907b20c2c27588f50d522c9c3534145828a165c5744145919e1664462412f88b2048c2c2812f11e21de435486a70126244447e8a4d078e233c1e7859d142e230a097c8410b2e210a091c881104d036e2078a9a80af0514097805701b6048c639863105c9048e318812f01b6048c02e8821117205fc681842c82ff04bc0a280570b62036c091805d04d230740bf88b6828b051409780db07b218c4255812300ba208441d82e511e208543bc86a10d52237c1178099120a1a1c36080330e660b9c0eb856503f6159c32e8805066205ac4f24145825e10dc1ec8144886f18c445c4145825e036c091805d0c62051441042e593521fa216dcc351445051600888771126155441d412f80ae0b6c0a282e51432116409742e580ae036c17285bf0c4e0232172c4650b62151a16dc145143a015a0f9c2690cf105fe18589b7172a1afc04982e7134e158c42c88ff0dd5051602b82e301661b14059805706461452097ca030982250a02bc62d0bf218b41ec812f0c36036c02b8c3301ce048c071805d08b218042a9863308b218042a989ab05a60b6c0bf8145111905fe4c0851918921274461880b03f60b9c35f84eb0616343a097c61b01b6015c61980e70246038c02e812f079e2a7c16c82d308b2274442c86010ab205fc4b082e682ff1e24171820105461fbc0b28344825f227c3c4861b01b6015c61980e7047611644d5860105b20b4c533855910b2016c28885f5081e209c091805d11ea1a8c35486bf0ce21a041738a51025e07cc4244145872a103406f8227194e131c5b540578c5a186c06d8c3301ce)) (q (ReplayFast.packedGroup 6 0x19c5f9478384e2166433c45078a0e1e0c46545078a0e23242d081ed11de22e41f9807110da053421d8ae711c211bc29d853718f2184c22b88cc8f071454283c1ed00e228f4436449d8022298a235ca6115410c4e1eb886480e311ac41280710bba07b447788b90c36233431688c907ee165c4fd883f064626ac22c824d87960aac095415f8c360422038c62d10ae01c40e282e303da23bc45c88c90c360fdc2cb89fb12462334084899904e609340af8506849b09344c0415f91de22e429b815f15dd01c630d88cd11de22e440480710a7214fc4b040718c5a23bc45c861b119a175c47088af1012209410b81ed0166004444d887f0f06232452b859713f609cc4c0849d107e1fb4207843108860ab41008c790f9a14344788a5d0d421aa446f89050d6e244436082470d4a0b9c0bc8119024e090c32b86690d2e02740de83a7050209fc2ea807112760c4c31c49a991ae265e39d894a8f5b10a435141ed83da232446a87ad03da232447788b90c260c7c46648d58c3e232a3d6c8af0f5a07b446483db104a004446a88cb12961eb402b886d13aa209246ac1ed0a2b187c46441ed8f5a20942d881ed119614543f688d510da09bc50b87cd143a22bc21489971351287613788ef0c8e22e250bc5150fda1eb42d888d510da09bc47788b90522215c50b8647115d285e0f688cb0a2a1fb43d685b111aa21b4137882511ea1aa4353891111fa3074460830b17de28362bc888893530f6447788b907520c2c46083eb12f914564d488ef11720c8c28a88af19de2bca28ac32303da232c50b85151419285e41287ad179623042cc8a17135128665df88f4942f23bc5c888b8941b1834466451591de145445c49a990da07b4235c627119507b62d887ad03da21b446a87ad180a20920f6c8ef117211ac4578cef11de22e445783f103d911ae47788b90646285c4668515142e233447788b90b2e045c5958a0d059a26c42838c8108d631244d48980942f23bc45c8597142e2e4441f4a1791de22e441287ad141a1fb401b83d9064608541f588f1045e1a8435489050cee02e404983c9071224441ec889b10fe0e941868293053e215c3e68121157d2836477859704de2e2a4ffc29d119523be477862b119123be47788af13fe1eb4048805710da189469249ff93fe165c5098271141923be31588c90b3618c44368a3d07ce0e3c08b88ee941b18c443649ff8c4a232a4f2c3dd10c923764d68a22847f268411f455589de23742aa49d58e8624b447a829310ad272e0fc8b4a935314dc63c421d81aa08724d3c2c716f926460148014931f2c84511496988fa05e40db815692c3057c63c48d58c36065446648898a4a13ac2494849824a301a3d2c65d02fa19aa17ac395078a272c22f82f481470e5c05183c88eab174414189bb01a60354444405f892a146c2b4847d00be06fe5bc81be8ea30a3c42c411f8b3611644d58bc10bbe047a082c0bd020917fe2ff87fa8e8f13a4625473f864a002c00482fb05fe0eca1a9c535039a0d4c24d4703806e2d2237cc20303451b165aa819c8cf7149457c45ff8a72264224cc21b16c21e9215cc4e70bfd0aa603b8866854b00dc1ef8c068513080c0f8893a8483001c045415f82be2f1464041eb8f32074e10b8864839f16741e783d715ce1e9a0e0c43503d505be694824082bf115c4a1415b893208c2085c61b116a015c3d940f187de25a2043c28903c2070203bc8d5010e01dc43780f102e6074c08588730c3e18ac438867b10d1042e309886e81e301dc4378613102a021c3ee807710de235443980f1010a022437a848702b205a40ad815d05520a8c084810b105e085427b8b55151618ac0be8c6110d221b44708a530a6e0e4456840f181e2205404387dd04721a9c519884881e31e7c40a808700ee21bc11c88d70e762354008808b000e05b40e98c25021221cc65f8c611302238456883b110d212144b084d3095101de04387dd102a03c4435815f10e605bc3cf82390d521a9c33b8a3315c621245aa87bf0116073c0e9864100ee21a42168647094e09d43628747054905be0af887301e221ac46a808501120fd437a85bf090e05a40ae84a50e060aa20afc9bf01e221ac04387dd11aa20540af879f04721aa43538677146621243df808b0c8201e443482b907e210ec573415f81e221ac46a83f50ea21be425285be81e3021c46a849102e631d40e980f111aa021c248817303a605bc0af815d10e61c0c39f8087092205bc0ae815f02e6074c63a881511aa134c07888730e0621c43aa82388e0704245dc83ad0be903c62fb80f105ea26fc37cc3f1087617d437c85d90bb6031c51b8ad081e317dc04582a11a1a21c2043c8d5010e001c0b3815902ca056c0af815d0e0606bc4c789a7011603c407989a90c8e21ba4dfc60d10e126a630981f310e5269e40a886b000e02241f982a90546248c43789a70c2621ca4d3c5dd0876134c08585f5105e146447886a711fa126c4cac3031781263e38181af010e0594434898f01120aa44ca89a58c5621ba4cac3f51245263e3cf870309a62054043816710d605943fd801104721a9c46b88fd0e7625844378501131d25861f085b68e071c0c437862b12c1042e66782d302152586381886f010e059c0b2886912c2022415482a30bba10ec1f9856692c3205443580110f3e08e44a9c8d70e76) (q (ReplayFast.packedGroup 6 0xc3a2433d800619ca17dc00305f50c96001834285ff000c17f42df80060cf2158c00314ed07b60018a668327000c4d7412d8006268202cc0031235014e001805880a305640cb404b8b3e10ec368402580ae1ca4025871f0b3e02cc30d86d5004a111c045404b8c46015c394870707ce000c02b87290e0e166c059833d06860d1439f808b087a141a012c003067a0d0c1a286e7004a1c1c02586f500ae0654394873f079e0fc4604800c809702cc4e740258166273c404402393c602a41f68192804304b41e440058852001411b86a911be24443a5801f8db217a2002c5770afa1c42001c021064a008c0028003003e0664012871b0ebe1bd428186db03da0014001801f064a008c15880250096014c028894703321c6c3af86f5001a140c3b041ed8a4a14a438f829d0d79009619283ef003e0c94139800500060ac400689230049008e00f80230c8d007e00280030562003400f80258c4a1c7a00fc00500060b7c37a801f064a28f44e74021864a009401083e71269007e001800503da1c6c192801f04e2133a00fc01f0c8f001400184cf8dea0b7e002800305621c8200fc005000607b438d80030c8e0c9400f802107de033a0f6c0050006012c0298051128e1b4c37381ed17961b6a0f6c003000a0c9437386d303da08ec01288b9006e2e7c0f642b1864a0fac192800500060ac40cc82df0dea1d7c3ac82790e350b7e15882df06490ac60028003064a008400f84cf12e21c6c36981ed047600943c4807118820ac2477c1f915191e260028003064a008400f84cf12e21c6c36981ed0476014c028804b004a1b6c3738bcb187a251a267c00500061bd430d84cf0da90c961928788895712ac57a4071945601c246ac4ab160d19f633e8070919b314c03848cb9a5a01c20c4c18900e1232651880708c3b187403848c195fa01c245ccbe300e122be63f8070838f071c038489b928a01c225ec4bd00e100ee01d8070837706ec038487f895627ba268c4d100e121b653480708c1f183c038406580ca01c23f2c7e500e1077e25581de90af2734038484b989a01c241fcc7300e1209625589328ffb306403846518ca201c23f6c9d700e11f0e61480708f232724038447788ee01c23c6c7c300e11e063fe80708efb294c038477193c201c2395c72b00e11da64a08070898b13140384191832201c2261c4c300e1155e2ab80708aa7154c038448b891601c20c7c18f00e11306260807089fb13f403844ff89fe01c2280c50100e1065e25581968ab312ac2ac44cd899a01c2265c4cb00e1123e255848e891312240384483890601c2282c4ab0a090c8e25583228a1312ac2844765927201c216fc26f064a1e2416f86788ec31e04312878d0526212c3b28b2311e91d7e0028003064a186c0ca86d48047008c00f83250f1209bc0d88209000a30740b84759800a000c39483250f12007c01080570eb209cc0678141011d1c86318800c8c8f04fc0474583858e178c30142b183da1e440be82b10d1a2e5a158c1ed00a601440258905106618341588a58899f0c943c48025004230ea192c3250ebd104610a8cf704690c96001800503da009401183250eca085430986d509a201c420885390a6e1d8464b87808823133c19285d9082217d2267c0030c561df421d84ce864b00140018583104a10c421f83248b071c843f644cf8c8e023a208c003000a07b401280230b0616743b28769154a134c26784108e4307b42d387650e4216743c084e9121a1da61e782de8e4318b43b8862b0efa191c02880030526037c3b4864708ae0d2439047698c5a1dc42eb876905d6260428c829303da1d94315877d04760c94577835d0f0211d41e787468ed3175c31589ab0ef9191e323875f8c3e1e32323c00500060a7c404462989ca2a9220ac41517610b7e012802105bd145601b8ab285bf16141e442b185261e320f6c005000607b441f800c83db14540f6827b0ed2014c028802300420ac42c685d704be325417482de856314543b482b10c36184c3b8878904ca2a4a158c5150ed2008c002802100061b5415885870b2e097c3c482cd10110ac600280030daa0ac439487690c521e243168b6d0ee118a60118005004227ec5b180570ee20994166825c856314540f68769000a000c2cf86290f12243c5b188570efa10ec3238cef0eca09a437a875f0c361b544c082010e061e041588c610a6e0e441924857800a000c41fc83f0c621bd241fc7690c521e24011802104ca097416686190f212096315800c8c5300140018629101318b437a46298ed2008c010862904ba0b343f6c6130f2118a628a876904c6000c4e745158ed21e3428a87710c52187c3c4462980460084132825d059a18343c845158c4e1e32283c629001907b63b4805300a2012c52c80210046333c3c880050006088c12f82c50c361bd2038c07110da141c40489ff03da14523c2c5251225141e28388c903db07b4038886d04e223bc45c8b8b0b0a165c465860d170a23323c1c2ab0ef1141e2838783115e23540f688ef11720fb4038886d029a167c21d84750da20d645d547838a0e230441280110a521c32283c8ef117207b4038886d0a0e22bc3c188c90c3e232c30988cd01ce1e1417489aa8f9b0f5c55047858c3e232c0f688ef11720fb4038886d029a20943c288cd01ce116458889ab08e620fc15589a10ef2) (ReplayFast.packedGroup 6 0xeb406588b6875b063c436839310ad0dc6434830306ca22dc3958c6c86cb0854065c4e90a521a42061c0471176032c061883a81970ec42ec8869019614444b78c6c819717642cf85f4818717642cf88bb019617d41d8804790d222ec02388050186111c2228c6f025a08340a4837106c9030e41b80c304ab06ec63740c38db6030c41d808511e2003435388fd02ce32b445b40cb8a3214dc20888b681932dec3aa40c3875a20dc2cf8085001a123434b406d8c8e0bc2023c8bb10d209b42cf80cb0e0620ec02383930dce0032023c26d07660324042808901860dc4023800d04aa01b415847038b3e0e3c1d983cf09ea2a92065c869071e032a373c6df059a31b232ec139019d032e136859f11760ecc1e780c3010a032c16f816709ea19744ab8aa50c8e20ec16582548cbb134c45d8505115e197236dc5d718d91b4e0888869053a22f2245c48b0d2f08942ca469192be126a32ecaa5107512ee2cf85db1845044600a84ba8007000c00a8ba31175000e088801511761974001467d94c20dca32ec01114c21fa445583db1541044600a88bb000622ac0088111107623c446b873b0ca313d41b94111802a22ec00188ab117a012432e82cd0ca2081c088465d802a19f2328c26107b60044178811504661aa446b86770e7602dc1b9809309ba063c12e4111853e098432382cb18de26c4088825d0cba063a024c2170091000e00a88bd0f52194400187e88cbb175c4b789850ab223542c38c8d1301000e32e8207041a19f42eb80028cbb22ec13688ab0526214c10b865d107623c435088d7120a1cec33e85d70d220bc409c89e910951a46136801105561de4123809302ea0b3c09681390072033c0d883cf09a6219233ecc6f1175197613688bb0cba0bc41668c6e8cbb04e405489668ca3005445d88bd115600441498853042e29aa283c59d0a6e26020cec1f903390eee3a1892d056b23d4024427f916e20142948c14812b0e0432e40498526214a00ac049115622f42cb801500ae1ea404a880504f21fa413f88b7052e1dc409488f50d422414650883b17fa2a4213fc61b117e165c11c86a90d4e244447e830b09e6126c24b85190af2296c4c042798b2e308204ac0491156005445e8095116e07d611c89fd0d4d025645580570f521dc407887e903ea02541358cd3107502562cb805714261ea202fc8f10d2224f200ac8bd10d208d445e80490f5222ac00a88bf021209e443488f10d4e28cc02f826f05d2181422f87e91156165c63d8b970ca213f44668caa80bf21a414e8805012a017c3b2427990d2165c41d88a913620b34595811712de0ef414e825d100a025402f84c2802b21a44558015046a1ea404ac8b710d2165c63d80e509b211e4185829313e204a200ac8690b62260c455809510d2165c11a87a9053a0a7c2f988050f92017c2418014846b165c50a409590d2165c3bd887711260a4c09482790bea0a7414f85190a6e14ec40287c919560fe413f85030fd207e404a823484ff165c14981290bea14dc29d8cab07f20a7c3e4829d100a146413f87a904e22f0a13fc77b10ee224c40087a10fd109e64348597052604a42c485db0bb232ac14e853b053e20143e4801590d2005411aca150f51005610b886910021fa411b86a90cee1a8448286a710ee224c1ec803700be2d6c3b284fd115212a455f8303007e0052024c8bd0092186c434829d100a08d451e8278846b22dc2cb861b10d208d43f480e5053a20141498c9f025108d630d8869053a20141498129147a1ea401b80fb91ea1a9c51984f30a0d039613787ec80bf21a440087e9047200dc27386a71466141a024c8bd0b2e16c445f810900be1ea4072812900920a744348195046a03ec30088b70a7a260441b85530646281211ac2a10b2e2c1407d88b70a7a260441b82350ed213f41dd8780846b00dc10b8323149208bc04983cf126903ee0cc8d030e05012645f88bd00be039409487a9021216c440280fb10d22f3402440fb8b2e08d407d8604846b165c3d480fb042e09e445b82350d4e28cc47e827f1656045c26983bb056a1fa401b850783f2069215accad0cf909fe3d48bd10a0e1fa213cc7a9100206fe3f4811d83f22c7a07dc39b05d204742e140e5852622fc14b805f0f5216c44348c050091017e45f80b3147a0fd413c890f10d226643f4883b09a609fc40280e504f60a643e482151332134c3bd889301f60aac15b82b51662151402f88b709fa05f45448bf680bf07d411a85290d4e1a7c47e86851a32017c0e640fb83ea08543bd88930da61da445b82350a521a8435388df120a28cc34f88fd0d821ccc39a8b671a322b6c28d82e702f603dc0df40e583ea20ec10a80110ef6224c0948bfd0da61da445b88f5169214a435086a711be00d430489050d6e1a7c36082830d4a1cd40e6897901f60394098427f85421f244878a3d10d2004414b8bfd0252071441d821507ea266426982790fd21dec43b889304021b6c3b488b711ea2d2435086a711be00bc01a89050d6e23f436087330d4a146c4bc81790486046431b865701aa1a5c0de827e8db70854369c17d13b61acc5198bf68da314942488c148d7f19e4410406d841a01b211fc38f0b29000e001823e8ce7000c35f41c78006071a09cc0030271191e001895a8aef000c55145078006300a267c00317650d1600187908687)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x227c00884790a4a135405d86270e32218c4ac8a3d0dd6223a223c0f9088e189c43144478626227c273824b01f200441388a3d111e0c7c2e18599112e11e4224830b120d0c7e1fb831e883718c4001436d91e22c6c26d424b849603e418fc6250005092e3d18313113e004418f824b0b361664447889707b212ca18fc31307d6227a125c7a30626227c1b7836b0022092c08b88350cf2280c13784d30fc605f425c871d0d2a1452125c7a310c6015c30d8447111d03e6189889f1146165c07c83cf0646092c3d183df07b2000c447838f0cf20c7c4538bfb0c360994431424b81f20f3c189889f1146165c2df88a30626227c07c83cf04962b1c3f1424b8496228c269836b00220dbc189889f0b2e27ec20d424b864603e41e78313113e228c2cb836f06d6004400183d1111e0e14487838f079209cc41a85bf01261f8c10a817d09a612e45d6824a81f3228c1b6888f01f21f8c189889f002212cc44b84890f46015c400886289670dbc1b5836908f213641858bf489130c4c44f88a306da223c07c80f10fc5112623c84d9017503e6189889f0b2e0dac1b4801109ce112450a87a3006e0cdc36686d70e2e24b407c444989ce0c4c44f859706de0dac008886300ae1e8c650841b906a08540be892e86db0c4c44f88a30b2e0db40018323083618c4431441b87ce0e3c51e811717f50db6189889f06da0dbc00883f1088e186c431829319de213441a85d1057e17ec3ab86b51522106a223c8a70646112220dc7e306cb09bc491431386ca15ec189800300220f7427188fa86270d9430988a70af60c8c27184490626223a1b2c365082318b443143658022137405d871d125a187c1b288a2878710ec0f943bf8c16228a1b2c29311ea2132160c3e313cd03e655580bb86d60dbc25940278b3628ea006c0bb017203dc3354003801a0d940018b89004e187c45d8a3d064630f2006c0030c3e22ec013800d116e02d61f38768801b000c5c480270c3e22ec51e87a9001a1fa401b84f910420d9441d82150022166c306889310ee1dec29288f10d421aa435389050cee28cc47e81a115c6126c5b7817b04060c0c1878b6512ba2f7405a83cf01f22f045ff82c086cb000c5c480270c3e331c45d4027804e2e24001402786ca214c147802686cb000c5c48027171a22ac410800306ca1ea447a88df0e96173c00687e912a2158c2b0803716390d96001861f1176189c5c488210b9e22ac1388365085223d446f874b07de17a42e185250b3222da1b2c027038a0d921ddc47909ce0efa1b8c23911ae1cec52f4365971e21a20dfc30b141a0e9a006c003037e21a41b88853001a22ec1378801104222dc1b283cf0b86171c2cd8501115611e418588ff11110d960df8869001a22ec40088b7104209bc1b8885306ca1f24001838511560ec6214833f8616032e4d683a8801b0dc44298027019622dc0b28821001a004447a88d70e760ec4277833f0b6d0ec61b888531042032c45b89090f510dc601381bf051e21a21b2c027037e0a6c43441bf8c4e000a065c16b004f009c41040498852007a013c027009222ea013c0cb116e06fc01382af10750ad62c68cec855f1664650427f84460aba065c8050922000c29681bf004e20ec27586091712243c455827f0e2a1c3c496874b11ea032a0dfc0271076201402488bb037e0d9415a88b686cb20ec45d85990006045c5c441bf900a009c02488bb10760d943d482b5116e140c0df42b5856a08e21b2c3cf100a009c02488bb1076000c1b288b7056a0dc445586d1061626f438943718006166c5958b88856b000c29687a90d4e28cc47e88e5107e0ad21b2c027009222ec3d4883b183e335c3f48c0510d10cfe1eb80851155032e4298951191d009e10a8003100a14b406587a9009222ec01388b704621a9c51988fd0da2239430688ab117e166c5e887e9032a14045eb8868804f1ea410a82310d4e28cc01382b597a21fa2013c027100221a2065c0030196187c45d40cb8006201406587e911e207e435388fd056a189c2cc886904e217043b284d315190ad60018b89147a09fc45540cb8006189c43480cb100222da088c27307de1f0a065c003042a032c4af8c86819708543f288ab0cf6000a024c61f0005011e2418594804f16c430d8015117d000e0018820802b06640ca4003917a005400181110da6009c21a85db0b3e17d445d804710d2176c02480cb0fd20cfc1a38541056a151c3d44049809221a215ac3910bb6167c26e848302ce003403c859484ab312c24d83cf1885011e2ed8869008e032e6378293053e021422f863313821812023c80503f2004406540278222005445e8027008d032e3d4875b15c625ec5504047917621a41dd804681870c84259404780221d6c4a540278da6044445e8003002a009c43482631176011c3f4880509ee0ad43538a33033a05d463782cd0836095a013c83b042a08c445e80150006044436980470fd2030c4348805002222ec3f488d70e761a9c519859f09ee07e40ce86130b6e06940ba88bf02120f3c013884b0272032c2fa883704aa154c26882e90c020f0c06740cb819632ac63081728197122429b85110a161332061c2150da6201400a88bb09ca05f466a4047900a22ec0238303018631f445b866706ca20ea061c047060621a413688051176176406183711076063c6628853042e) (ReplayFast.packedGroup 6 0x102e02584b68593012c4ae416d8096240a028c26304b633b4164805080ff01fc0cc81af0212176c2ec85dd0b960a7c14e8ca5069611bc42c88b11016209c3e78217046e1a8435386b702da210415f828301aa13120b6c1af08de209c2ee8859042e0a7c3e788b1046e1aa4488829d101617642ed807f033232942f685eb0bae162c2c685890b3a05b40e98263068a01340a4847507a2107c1d48303081612a223ac38307da10c20b6c5db0bae162c2c6847504c60c8c0b6447588de209c14e880b00fe074e08e87ae82db2824165802280ff01fc3f787d709ea06bc3f383d70bba074c3ed4007800e05b203fc475053a0a7c1a581af0212176c2ec85dd0b96059c16f806f08de2164458880b104e1f3c10b82370d421a9c35b84c505560afc420826100fd1316025878711060a0c1408b7b01a6035c0da81b9174e238c01e830d132112f60c78a2c88eb04243098cb688e7086c15f817d15810bbe177843088db175c55c846c88e311c43cf87bf136e0a843478cfa88e30a7c14e87930f6e26dc0fc868f15c511b623188f108cb1ddc42744638ae2170c138882e801b012c1ec803716b6086400642b399da0284159445d902a2004413440b93ba1314011405580aa21820d7c40b0212119422e840b08ca06bc084829f0c2a118a232c1af0212209c30d846510dd0cae30d8ad0835f17642ed8c7d0b1206bc2f58142835f13fc28185d902ce06b40d7832b08da11bc2e2432b8212176419585c50c2a051a195c1090c260caa22ec61700ed0cae025859d15ce0f3c08485dd0b1a220c413861b10b221bc3d78707042e117403a825b108208e415f86a1120a0cac42483e488df184c084446d82121674573861903e51196232845d853e11742ce85d90bb631f42ee8589053e28fc3de853b02ce085c25484d308161b843e780850a8e1e4a232c0e308bb1174231c59d028e118c0f98ae688c70a74120816c8817102c22ec6190211102e2ce814700e22b9a0e0c1c10fce04745ae41c183821e9c28481090b3a07ae13885c3039f186405d41c1821217642ce81cf147a0704573861900e1073e0e7859d0bda0fa457341cf8bb2176c63e840b09a617743ce87af0382073c0f5440b8bb617642c481430a7614f465244098812102c2ca445b8f2e015c3fd445987860fb41e24457827a014a034c43900d210ca22ac0f90b85112e4508579186d012e025881a888f0f0c300432b8b5a0caa221c5ad16a10dae1b587a4888314a43a3443f88ca112a21ec46508c5000e2398002887711c4001443988de000a219c46d000510c623a80028297052c001414f829e000a09bc137000504ee09d8002827b04f4001442f88aa000a216c4330005106e2188002882310bc001414d829a000a1f2c3e500050fb61f6800287070e0c00143f788b6000a1f9c45d00050fc622b80028787116400143bf8872000a1b4c44100050cce21f8002866310f400141418282000a128c443000507ce1f98002828f10ec00140bb87ee000a038c3f1000501660a380028097012c44f80bb06d60da403887e30662000c27a825110c6016444783d70666228c14e87ff0c26229c1df81f3112e1bc41858b1483e7094443180bb0662000c19988a30096227c30988a700b2223c073884b03e61e8c0a682930b3a1a0c25e80a911350efe28c8529112e13fc241859d18920c6a199c04b0c3e227a0f9c059111e012c44f84f5002219f202cc25110c6012c44f8331000602ec309861f114e228c2eb843b109601640f94251809618b444f411f802216da038c04b113e0dac1b4801109f601c43d1811f0b6e1ce43a18905125a094444783330c56000a199c04b113e0ccc30980bb114e039c22c89ab12860aac0f384bd012602a439a88348667012c44f83bf114e23d442689a708210946198825100050cc6025862b113d047e008836906d6012c44f80710f460f741eb8003023e223a128c04b113e047e30988a70c5a187c43188a3029a0f0a038c4fb07c600dc19b86c90b6d012e19887a3088e1f8c05d804b10c6015c44780370c36229c20d827506d60da403886d7085a225c279833706660f3c1ef83030006047c1c78251188d10b602b888f09fa1da421683cf144a000a038c3310f46012c43184470fc61a545da404b8836099441a821517e202ec22387e306621e8c025888f1796225c038800306d625da025c41b04ca0cc43d184470fc600dc41a821501760dac1b4859b07ce16fc3b484d3112e136c4bb833300060c0c02586e51146103c2928a7289b7112441a441b888e1f8c05d8765112e0cc43d18bcb070a223a198c3310836228c26cc5971425106e19880bb0c4e218c3b28897147a106c44744b38986095a20dc525131a1bc21b7c4fd0b810cc613888630662189c451433184e2218c1358835042a111c3f184f907de1124198888f0836111c3f182010c36229c2eb836f06d22384118851909131a9c34285688663186c45380bb0ed2225c2cb85bf0bae08541b5836900220c2c19883d1000626ac22c8c170556250c482824909822fb2224c6ab0dad111e05d8501088e228c5e182730f4606642d8826f10c6186c0ca88a6888f06642d885e7088e09cc13782690f46218c30d864b114d111e05d83eb8a020c4e2e3824b8c4a03e61f5800281770c4c44f824b088e1f8c05d80f1112d02ee12580f90626)) (q (ReplayFast.packedGroup 6 0xa0c2fd83a901a615342a783050c651ad630688c48a0b059c28241ab84ce06ac01c82b104b900ae14f802a8d5712fc45846979056231c64b880e8077063c133803b13b91a0e05e81c7913a234205ec61306e900ee05e804d0b26089c11280a900760b345f48325004502f6158803b038e099c05e82f08cff18ac30c88d083af0f941c781d68caf052c09d805287270e4c17f461787da073c3008069087207b40c981e7170117b627d88648b9707cc1c38432820f041c02940b790260a4c4144061816e018405c45bd8bda24522bbc8d3021212441fbc07107ed159e130818f1989136e32188f0899b13f424184cc8967004450344a780621be2240c29310b911ce1ed874906e511c61588a7d0aed11b605d897c88bb23d43b6445387ae22d41fbc1470acd0e962cf81470be90dae2f08a7b09010d9e1e1833781f20f12197cca316b2342a032c06501421872196c1c505450cae1e183ca85f7106c199873085eb04f41fb800284b7016c221424f88720d6c001421d866617d20f7c5130965035606a80d70cf9075e1e183c483a304f40a78052839f0f0c30241c18176171a0d7c14d05e2180c15381dd042201ac079843082a707e45718143959e25da06ec63100e10366630859d028e141c21983f10e7d01fe00e80d90b6201fc58f40d98b62015c30d859d032a22d43f985030c6202be03885be80ff186c10081fb032a203a00ec2a9102a01fc00e853b0a6e2b4406c879f015e117c67e842e81b31dc41f7832305e902be00e853d0ff614ec29b8ad107f214643b7800d0b3a04741ec87dd0a0609a42df882f01f2085447881250c320dfc20f86a90d4e290c2fc887312221c143428033013218041d484690a8a0cbc22985690dfa07bc26d407f902a007429d853715a214f4006859d0f7e262414c8129042e08cc350890500fe1f742818269105e0e542df80af0ef21ccc049817501b20f34206832301ba215a06cc0f908be33f2057c2ab057e02bc439406180c204ca03fc815042e08cc3538a3316aa01fc417826b16661e7a03fc199047609d43b884e102fa1b1200ec01d0fba01fc3b484e101b21efc150829916aa04a410b88f515161a9c0be8a33105e069413580370f3d036603b807f0ed200342ce85f5081e219c00e87dd002208e435086a90d4e241433b891114660c8c53d80d906662b442428143074e0e8c1ec832d0f3e274c2314143871215f42bc83c9078a165404983c3049e21cc5dd882e81b30f4451083a30f3e0e242be8463079205f4547407f8b3a003403b85f5081e219c00e87dd079e16f403f89890f7e1a8c33883ef01f20326510879e80ff16741a08485063500761348273105e1e7c03b850310be1dbc006859d10ce17d420788f10d5224442df83d901f20ea41aa8bb1060612a43fe84850cd6262419388490f7d00362ce85e70b12172c2ee85d90bb604240d785eb00fe16c430d8129001a05ac400850308ba0cac433885f0ff6050c5e1821706960c0c13482730b7e08c4417879f079e0a8c35086a9057e1de407186b7122202641408283074a0ea40dc838b01b21a0c33f8656801b01fc084861b035e003440f87e710ce00740e084fc803b06bc03f81090c36219c5178271053a1e9c08e8802801b177403f81290212186c2f585d70b12167400e80c90fba205410b8153028616fc2e08303157209d43cf823b08e22ccc4db81f10ce200320a9c07f0212186c0b486f500de13e42ee8129042e17642ed832b0bd6167427e84a702a607441b3837908da2a9c3cf86a90d4e00dc1ec8b33165219dc3438a33017206840eb820301ee0dac19b41538bb2176c19586190665032614e801c804302ec2e1401d8bba01fc09481090b3a00743fa87d7004216fc30c8b188043134c27e81f90c362054239881104ca186435f401d800e042430d85eb0b12167400e82fb0952008406487dc804301fc084858b0b3a13f419181eb02be09942de8020803b01fc084861b0bba04a410b80110bb2176c652834b0b9616740a9801d0fba1f543ae87df053e1ed411b86a10d52241435b86771222057c13882650f2a1f641ec82bf16c208741fd8281036a06e433e861702421b720afc1cf0b8500760ac807f0212186c2ee8129042e16342ce801d0ff60a7c11b86a10d52241433b87b70c361fec0af8797006e0f6432080b901261a5c132825a8d2f1fdc427849d81f21da200ec01d0191057e1388765109e057a00ec07f02120a7c0ac81530bba04a42e5858d0b3a0074232c769039f186407c401d91ea1a9c519821700221a845a086b7120a213c0af84e7042e00440fc8ae30a9200740d287930f3600d4017826504ae0aac34b415f8c36073c23140c980fe042430d85dd0252085c2eb859d16aa2ccc3cf8ab90ed215c423184650d7501fe0af807f035e219c43783d70bba211c40a82170939012e02580c88353012c0d4428980960a2224cc04b09311a5e02587548d07012c5a3467d8096238a221c04b088519ee0258920801f012c007467980962592121c04b048504c602581308cd7012c5cc465b8096304232bc04b15e1192e0258c828c73012c31c42f780960bda322c04b170504ce02581328c77012c5b24633809624ea30bc04b16890cee025833a8bdb012c31d451580961b1a271c04b0dc5136e025865a898b012c32b44b78096221223ac04b0c89) (ReplayFast.packedGroup 6 0x71e40581a7101a165c06d81390faa039c1d288030fea03e43b48a1a81b7202c07c81131016069c4068597022e1fdc2d680e70b7e170c13787d50fea05f410a81c7100e0034191803704ce200c1ec8bd901260f2c1e4842f07120b1414985f501b61fe2162c5371481099e00683a50a76099a0e3c80b022609bc3ea849106460b120d3c1a710160c042e1880b034e0c042e3831f0faa17f42c28367038d0c7e0d3880b0602039c3fa831f100e2f2c4858802863f0c040d38c2710150c0607c880a834f202c07c880b034e16e408982650fee1fd410a801104de1f540738037060213f4191817d063e200c1ec8bd901260f2c1e181c6863f202c073811304ca09bc0d385b9060213f419180b3187d0c063ea87f5100e2f2c40180b3071e0b2c306880f07861ab2165c05906622f0418e83590861069e089880b0fea09bc3ea80e705961da42df88070b36069a165c80b022609bc3ea8323058a16642df42c5900e202c08980e705960e1416242cb900e039c059880b04ca30f4162c1a70fe902be2cd80ae8563166c0d8c071022d069e5e588028227044c2b287fa8227069c24887fb0c36039c059845b1006044c3ea8109074a02ae05587f4834f202c07380b308b6200c2cd80710b86201c3fa81a700fe20320d3c6270ff5039e0d387fb0c62039a0d3c797101608d40d3418f853e1eda073c7971016069c2cb81b11006063c3ea82b1101e039c01d87f70fea0b1440383bb015617d4048841b06662b0a162c1b110061e5c40587f5034e203c2cb803b0fee039c0c787d50ee2245c15581ce85631e5c40580bb034e186c5a987fa835f124428941a78362200c3cb818f0faa20340d382b1100e13b429285650ff60b14384849b0e2a24b40e3880b017609c42e185810fea171c0c788f10fee0b344b781af0986330a162c2b10f2e063c40581a7017609c428985c685631e5c40581a7017616642b287fb04f309c42e14241859a1814303858d0bbe15640f28256844f10d42ed8391080d06c63cb8227101a09043fd861b02121fd431881b084cf14dc2518ac304a710d44e341b18362063c3ea83a5094a02aa120ca3d1015089e3cb880b0c4e28f43fd41c78c1a203a0d8c80b07ea2aa20c7c80b031e202c13c860d1019063e0c7880e834f1894406418f84e6063c2808bc30b8e0c7c406418f864630842c28597101a18941b341718bde02ac3ea8139100e14643cb81130ff60a4c68d87f882c309bc0af413990161fb407282730ff61e5c089c61b002a203a055c5f30bde08e435388fd1016201c28c84f309360c0c38486e5100502462f985d90376154c3c68601010e058c3be816107821342025c03f007a086c025407b8fde063c03d8261059a284203dc7ef022605c4055818f00f6069c467829d0122069c46788b1104e202c33f859f031609840a381390526094c42c8c9f118600342fa8c6b07222552048c0910d060244467818b059a0984178862503a102461cd829f012104e60d6845705e101ee3f7818f022605c403d88b1198204e415887af03620aac16682c510b2071c461816b1016016c413821711a21e1c44182370d421aa414f86b70f9e012c103c03f061a00b431e41c7904e327c57241b1859a071a09cc26104ad01ee3f7818f015605c409c807b1a5d06b60a782f080f7233c413807b058a21641588261029e0a7440581ad0362327c461800d094a0e920d6c14700ce0f9421841398fde063c0b881130356098409c880b04ba0a6c1208300827304e40d5c2cd034f1834468413984c204e4461825d00ea084a09cc82704c214cc6628d1b10b102ae08987af02721fbc32382cb04c21b7c106820701561c1a0c7c11302721eba0b8c1130f5e05c409cc13910dd05c63f78261197a1fbc0c781711016159c42c82cd11a2174415588c309d614a43c38883104e085c3418a790d421a9c35b88fd16f60a0c28d849b053e0c1c18780d50f9d063e13084bd0425061e35486a7122223f462e417184c2063c65c41598812103209cc61b032a2342089c0830fdd02fe06b80d30c65020e05f8631010502fe05f80a904ce0fb42b589dd0316063c01c805302260c8c54c40398072052c06740bf84ce282405f83ed0ad502fe05482670c7e25d405f861107de1c1a05fc62f0107099c054897500561bd4015808510ce020c3df8267145a063c31f83970646278c1f783ed10de02fc015886b0c2a05ac4758872817f0c2c51186ef11fa25ca05ec1c502e100ee05d8570805700ac05f81aa805700ec133802b0a9e02a44ee8a2d064611c412e89750b260f341f682cd064a10f203dc2cd0cfd00ae09c8253058a0b3413381a7035a061c0ac839b004602f44ab807b0dfe182c015407b804616c4047807b054e00342ce85950cfe128424285f50666106c00440bd80460a7405e4139831604e432e415984ce14140ac86670e52089c0508b710a9a22d232ec1a704ce0bc20acc26702b22674323854f85963152238c26708e114162a7865d004616c401d85050e5119760118267044e02845b886131169153e01d8323161d1536309802288e3259c32e40238076099c1918667015224944b381ab12ea216409c80cf079e0fbc1f688830f0e22c43278cc10e0e284441387cf16e211c403d8ca705560b2c0088217083e234402d8023089e08dc2e883f90d421aa435b874f1222))) (q (q (ReplayFast.packedGroup 6 0xdac56942a58786050c06e85810b16177c2f085bf0b860d9c56983230982181c09682ed0706000a120c3c302860374059859b140a0e3c19183c70ed20a945584143828603e20c9c6251345050e0c9882301ba050c40082408327050c06e844903260394120c7d703f202ac312829d1051039e0738b768327064c1f3881e832703743128487032620a20a1c0dd08920dfc1e781430fae2004072882309aa11e424c86251052175c1f38409103e15a418586eb0a8a30dc38582410c06160c25784ad120a204415588911025126606e88011046112407280b30e4a2564243816f103d121e3128cb10dd5050e0a18823006e0374312882907ce207c0738ad483db1d440554143828603741f3881f03da0b2a19acb75102507b639683af053e28843dc414389f20374224837f079e0f9c40f81430a8a15a43128519105226042eb829f081e1ee409281ed104a10fc1a08559059e18142278469174228820f6c48309fa233418d4143806e13e419a84cd03da05d4190814303450cd606e858310260904408821b02fa0ae4346890513b60aac59882ca848309944b782410b1a0ef45b842cb8c4a20a20f6c48309fa132a06ec81500ae207c06e88150b62005402b881f190a02cc2e18275066a18c40f6858b0bbe17845698c7d059507b63188057103e07b45d7836596160e9219ac8150c622054411862700250c7e19183670786162c69c41ed87e2104403481ed0c09064e389891114462b52009c4911052004c40a861b0212064c3cc805707ee207a0c9c0bb0045004e07c82e3092222044148023022e1e6440881930526204c14e801306ca1f5a009c0370436051c1cd84eb102e1d8c055831f0a5207e43dc8a390d1a1a3c48286b712d21a6c4ac881906a62b6c0e581cd1452126c0dc80130606035416483b309320e2403941939052207c24880230f320a7405581930fae00dc0fc8cea83270d944144095806e13ac1ec8335012a0ce20bfc23d094e2b7c1644023832615c4011817f1029008e0c9826b0b8e16042c385b10046121c16681ef83de25ba243c82b0b620b0e30681228327208c2d881930b02048c642830b02fe205413884490b8e134c29282c3170e14940a6874b0c1a20ac2f4840f08e30f0c21c42c38b9a173c415885905470b1c0e7417f8b6205fa147c28f015509e605582bf0ea1064e0c9861b04f1064e0c980b30b7e170c1388a4b102a144c5d7882b0376170c1388815166204242ab86050c62195c1f983f100a62b4c1c183330861064e05984711052121c41585bf0212248c1388a4b102a144c16181c50c6212844c0819311ce0a8c0a08b9d0861064e0c983c300d11286199841b15a6154c22342c3902a18c4055856d11ce0b742508333058512861c38ad307e2106c21942dd8a72154c3c6860103c20fcc16e44878c362d4c40a44718c4e09e613c881488b714a414bc2970155115e3068828889316c4312812287fb1864415429b853602aa1cfc3fd0f9e1f2c3dc8217073e1f443e587cf0b2e039421ec29d192e02aa204c52907e90fae07c8922873f1ee430684eb04de10243dd83eb04de11e447885cf0a4a085c00886a10d4e237c39788fd0e96124c2f48625073e1f1c21ac59b00e2170a204c7d304de20fc120862507850ff63dc89f513850fd614e80aa851723d414543c9851e0a7442d43c187ca24aa1ddc8d70e760d7e00887cc863f0c7c14f8866863f0a7c03b41c787be0f743d7417180f62102055c1710fee02ac3fa81c710060c662d3830187ae26a447841c7838e1fd2165c3bf0765071e05584f502e21fdc0558215038e2192162c68b08e90a961f282ca84cf169c48e87228453121c114859480fb01f41e341c781560f3c1f183dd0f2e0e3c0e382a5101a167c0448bc104ce0c7420383590bba10c40a682a284cf167c5e0800d06320e94162842f00d2172a0e3c0ab07ba051c13341718602071c0b887f5063e1d0c3a4892d11ea1fe41498291101a10a43db430182e20c043fa801104c21f5418f8aa10155011e006804686030c041fe863f0d790c060b882cd06010c7e0e383d70155071e3fa81c70603203c30980aa838f200c0e383010bae099a180c17101560a9440689b112de18ac1d283f1058a14442a042a58c3e02aa133c0ab0c3e20320e3c80302e202ac315861f077e20342eb859f06be3184403829309d21fe410b838f002224641d941a78b3a09444c0418f87ca2f020b8c7fb0c5a02aa023c59d008d036e22489768157036c40686250155058625b8bdc827305f42594113870a0f9c1c7826517f5036e06d87fb0c6202aa06dc0db0fe9039e20f8a0e81b70a7c3db80e70156049406d82a50fa9036e405859702261fdc08b83cf01b602ac07380b3053e0a4c3db87f906fe049410b8161101e04244d88233089e05c435485f50e0a103c2344113831e039c05581130faa249c478411381b6201c40580ab04de0e1416d880281b7202c40080db053e1edc3ea87f70226039c055803707be190433a8a330cc62e5c24189df06422302089c0e70156202c27e80370c822e6c33a40db9016165c00680ab04ca045c3b2887f0c32203a055c80b01f2044c40581a7101a165c06d81390faa1da405541139016044c0d3880d0b2e036c09c87d501ce071c2c5800d0bb2176c4038ac306661fd45e5880300e20ecc2e1835905dd) (ReplayFast.packedGroup 6 0x44391879e804b0024012871a86c310d42e180bb02150256185809485bb0d841b183b281570b7405541c5838a1bda048c1c5012101fe0e2807e894f071434b4055838a0152252c1c51949001e0e28006810f071404344a1838a33ea0e1c1c50385083e0e2820e893f133c0554499838a2d5219ec33d0155081610280aa88e307142a144338a7202aa202c1c50a81082610480aa8423071410843dd8a7e02aa0b9c1c502e50a9e0e282a6879314f4055420b841602aa0fbc03103ed0d6e1f68438866b079c2ac432993d623c214ec01111ea23641b940cb8852032a081c00314ca10e2080c103020105960b280aa83af20bc04187dc839f19b427140b786520a740be84e50b4e02dc35989050cca1ce425c85b70642184c41581d707ae207a05bc3290c5a20541e4829d029a0fb40e7882b0c16213c05b41cf878610e4001835b039e0aac1638334839f073c2028992865308540be84e50b4e18a411886a10d4e1c5c51984b90652068214ec3dd0c5e10cc3a1892d11e218844148471102a0a74055817d09ca0672243c3e30b6d09de13b82f087930f241f18471172e0f22238c4e50b4e313a237c3bf16bd10ce27285a70b6d0f2621987b10c161ecc2378799042a13941e4886488df15bc219c799042a23e40b584e513b10f2619183d7079106be0b584330f5e06bc2cb846f04ca248c59584870bae26c4166896f09860ef412e41af88661ebc0d7826508df11fc3cf41af88de10cc3d7859702d6170c0d787ab001a126423841e583ca065a24cc16b10fe121e30c87b2835f10cc3d785970b8211bc0d7447f8c6205aa237c16b08661ebc13485970fda30743d5846f08e318c43cf446f85261e743cc8217087910ce315816b8f3210cc0b5879a889710bc21c416b820e1ebc0b5859d0f5613a42cf8a710f4d10ce08387af0992112c1fb87b2827b10bc1ca89d1081a10e409e80de873b0e0c218416b873a041c3d7816b05af11bc2fa416b873a05ac08387af052617ac3ce821708961ecc21987ab13ea0b5a219c29d015610f4220884b079e074423842d7873a112c3d981070f5e004429d853705ae0fc427a85b7079e10cc03483868897041c30987ae873b05ac0a387a7020e0a4c1ce879c87ef0f0c4d8439d842e1ebc19fc0110466235c39d81a789ea297a0b5c10709921eba083c59708961e7c30d87b30212069c05580f902d617d429c853f05ae0fc43028601087201a40f3810682d7165c3cc80f90b7e134c1fb879d042e05ac3d5840f028e1e9c47a86a912220cfc1ce830b074d0e762bc839d12d90cfe19f879887ef069c14b416b81f2112c3cf861b034e02ac08487b302d6248c3b4827506460f0c24f81ce834f112c3cf861b02121ecc2cb81a70f4e051c03883a50b7e0fdc63085070946094c16b43f788961e7c30d8109034e0fdc3d341a78f320714225879f0c3604243d985970b6203e41e181cf01b218040d387ab1596115c38a8859125a0b4c53f41a783ce112c3cf861b0f66248c3b4850311aa09d40d388ea88af23fc565444b81f2248c14e80ab0f32165c08b82930f3a1e6c137879508961da427c87ab0a5223d435388fd1596126c3d38303028e2f02225c17d09c230040ce44498b3e094a1fec62f0f5d0f260eb87a68743231428187f086d70f0c30b4365885a050a18fc41b06662232045c07901150a8615080aa82d305a405542ed803a2f0a165c00b00120bf2161c64f0f9d0a5614a80aa854b05f410a8245853a33540554241879202aa0c9c16b0155053e0ca87948287050c1998ba882872d7c12887c4825b11fc287412384360afc4dd40dd8c1620a206cc0f90b7d004e06e80d9093a008c41580dd0025036606e802310560364009c8230c1a004a06cc1230646008c415861b102a0364089881e81b3008c415845701ba03e4011882b0c3620542e480d9004620ac30d8815022e20442a485a90fae04b422782931026174415f884f0d6217ea096c0d9004620ac30d81230f32205408b88110fae00dc1ec83230796024c361866e8247008c415861b102a036450a40e7897a187206ec02307f903662d88023058620aa011c0dd0f32039c40a80d902461da401140d981ce20545d78143025a03743cc80230b3215c440880f10fae039c40a8d0509be16c42eb80d9103e053c1e185d70b3215c419185b10c0a180467381e70a8a195c2ac800308720d04242840f070e239c1438bb907122fb42d6817d048a24fc35786b311d2199425c83270741053e2d6817d06460f0c1e5860119ce024c2a28245127e1acc194890081b3175c630814701b20d941c383f100d1050e0738631102904b606e879901ce2054091c6310175039e06e879901ce166450a40e781ba1e641f7802281bb02cc06e814302460f7c1bf84490b7e170c269826f0fae00dc096814f103e064c411830b06721b3c4ac80e6832703740a181230892045c2e1826f0fae20443b48b970d2602cc06e814302461124096814f103e170c13787d70cee28840c987b8829f045c61e412d8286037409184490b8616fc19184c1159a175c16540e7806e2b2c0734123828603742d883c30482207c1ec82a50c0a04b40a780690006103c1bc82ed0b0a1664091836710460c84275830b0a4a112a176c0dd07860a94302812d0286053c001806906b60b3430080b30b7e170c18f84c10aa6)) (q (ReplayFast.packedGroup 6 0xf3c3168147074a21cc0c78537029a112c63e425586ea18ac005882b04aa231c08484ef154a0f3c22942558c56095414885370a76333414c81f30c5a21cc0a6844a8533002c4158011060222d2148c255001a25fa12ac59d0c56002c415814708360ccc6668537090a23c446b873b116a0c6c4f484fe80ff0a54011400b8016234c312807e844f0a4401141f18e860a5c496828a821709a45e1400b83e2089c46388450016095403d87f30b2e09a43f6807f105618c464f810a83e307c403f42559056089c463800b108a27cc17182930766242442e422780161fcc422825504d2089a044c0890045095633f807e844f140c5e140e784c2039a0edc5970075063614c80228217120443940cb8662008a03fc00b0fe62114415807f10ba042c469861f00f6307c13484351a1a231c45a883f0056135418587b3097a0f6414d80cb0045042e03f885d00161fcc422882b0212042c439802b0f66063446888f50d4e235c47e873b03b622d40a3859f074a146411388c709d20e3c12a42279056002c3f98845002214dc29d8ccd07220b0443641db908a002c3f9802b0f6620ac0088650831b211400587f3021621cc41583f500fe217410b8c1f094e20fa085c00b0fe6042c422407f80161fcc422807f052621cc085c62d00f609a42cb836080ff234c68688d300161fcc422882b04c200ac3d98683183e0a3c21a88c702b622d2005c84500fe234431688730016063203fc29f001601fc46986271a1a0a6c1328023086a22d421480f91056076c2e3859909a62144463407f853e002c084859707ea21cc1b0826b021601c41d2807f07ba10cc1138ccc853f002c31288d303e318c40e2c3f510e5002e0f88873038a002c011827f8c4a24a20e2c1c503de1eca0e2c00b03e221cc0e28275853e008a0e2c1f1033221cc1318683017607040ed85870b0a1664289860e827b085c4f2400b83e221cc0f787b304c609d400584d90cfd002e13180e304fe23440e284f7027a22d40f9800a827b20ac0088370801704240a383a5010a0a4c29d85370daa04f400541c59056098c13f88d1029a04240fc88c709da14a422083cf07ae22d40a383a508620a4c0e2835d10ba117466682170d4e144464b8a3311fa11dc131827f0332142a13fc0bb124509d643982631056234c341852d0c4a243c05d81c1116a076c26985990376231a0f8c2e30c5a2344686863111a6165c1b0826b021601c403f8577118d07be08e882a80ff00342cb882b074a243c2e183c900fe1eca0edc11710e506ee214864c82c707e41bb41618542008a02cc0590045050e3b6881281b707c40c2408782c6021a05ac5d30e7902ae15b863280471ee401181db0f9d024605b88751575008e04887d10046248c07c802301221f4415187b50b2e18c43df83f5002607e41498129042e2ccc50987928123004c2f3802305461ed404887cb016a138c05582cd01b6050c13f85830986170460985c682870a8c3da80910f9614942768023025223d4353862511fa10d424d830b0f8d036e276801116e611e438587150e2e24b419780e8815702443e580ab0f760a8c3da879300461f045e587c702c210d2055c5e701221f2c05a8525147a1f1c0558c2d0f7502ae2f38091016a138c16680230546189401d81c10b0e16040f740918b32008c12585c28047008c13887bf0c62008c13880b5004609c43df861b0fa609ac3dd801305461ed42f385970bae036c2fa841b0286024402f81ba81230a8c3da802304e21efc13587bb0026186c3e985970bae036c2fa841b0bce050c048829700be02aa048c05f012103ee0f3865681b7008c13887bf0c361f4c2eb85f306d5008e3c9802304ca1efc00982a3180a1ed205ac7bf0c4e1f42011c2a30f6a1e4c01183670f8e02d43e587bb01b61f04009827501f6058647883df06fe00dc27686a90d4e1a1c5198339034228e4187820302c103ee151821500221ed401b859b0f9613b43e080fb0fa2149447886a10d4e241451988fd1472126c101830f073e18ec1df8411055606ec3e2436785461ed405a87cb09721e4a05ac0230f2602d43e3849d06ce0c8402b87bf05461ed426884b686cf0a8c45c402381b6008c06d82a304ea0ba423283230c0a162c2eb8367096f18943e8446585461ed423283c30c4a07e425b44658f76085415187b502fa1e4c54482b881b71e4c15187b50fa6186c3df826500261eec5f080130f26036c3e387d305461ed45e584650f95134624e815307e9036e3e9861b0f7e0994009879305461ed401b80db0c1a1f4407dc7cb05461ed4149812901f60fd2236cc2b09350e7e181818e81b71eec15187b509fa22e4057832101b50a8e2d882a304e609bc3c987bf002a186c3e942a3873e0a8c31887be873f0a8c3df85b10c361f4c00a87930176170c2e385850bfa0d9a151c4e505460fac26842a388da13941cf87bd0fa6178c15144e58c4a11b41cf87bd05261f42236c5b110021efc30d87d3002a1e4c139863108d9138e30687d289a318343e844cf843618ea266c0110e4513262148c350751056e299830b02b62fbc2be857918ce08c20adc5330de61bbc49688fd02b512f623c830b0a6625b42be866089732f2c00944b787ea1f42257c7b100ae22ca256c0c70861041e2d881450b7e02ec08387b0876721cc3d9802b0fe50096005802486c7) (ReplayFast.packedGroup 6 0x10fa047c0e3011d038607180e081bf038c06f4023826e008a128c25100450da61b48022885b10b401140f381e6008a09fc13f00450b862fb82e08017180400544778c0a002a23ac603001511b6303800a87e70fcc00544658aa6002a16ac2d500150b46168800a859f0b3c00542d985b2002a22fc45f00151186230800a88b7155c00542c7858e002a166c2cd00150b4e169800a88b3178400544538bbe002a225c5e300150186592806080bb0f5c02e405180560142223c3e30aa9065620f8194876700341d942c18b4a0b02217c59d119910961fa814e87fb179444c43f787b221f2195c5d906550fc6131854e830707640c1414f829e219a1e1c5f5052e0ccc116436b84e60082177c43500e20bba195c5370b6503c648688228093138442088ef065d0056318832b009202ec3b4859900760054078432b8092166405d85bf0922005431383a081e3017c55b40498222262c00ac11108fe18c42d8861b00161dc40788015064600440ed80bb0fb2085447886a1120a0f0c1958ce711d90056318861b04721a9c51986a91222002c0248771002a175c10084e70646186c00582e3034a0dac22c840f071227e2024c1110c36002c31885d70b3205ac1d2807100920eca077c0ef00450446316861b0222002a1a7c3f1001503b60a7805707fa05aa075c0eb01da00fc06a42fb81c60cb400583f7054f038c1534195824a03b2045c59502ba0e6c355808a8033006400d84b30ecd053e00a862d116100562d880150f4e186c005881f022330140ca40158c62005407887e70ee2166401d883900be207a00ac62d115a13ac4588013002a1e9c30d800b029e189c45981110bae0d3c28c85f50c6202ec01082fb133209cc2898552869f22c431885450c36002c05d81db0042266441c82730fce144c10088f10aae154c353865705f61a144988430829f18c4263861b0016175c22340158c36002c059862d116200540098c05029d0d361a6834f0935087e1e1800a833715d42be80ed050200f40db81b50591055e23e81b7043e2dbc0ab819b0395088623a86330c6e06e41108b2e81170574698808a881323c43bb8832877706e405f42b98572008a1d9c3a50a7614dc1b040cd84c602a445780cc80fb10bc03e840c86ef12bc438406d84de01b2129c795093a1e9c3d584ed037506f61408283037a035c129435b885e0d6a1bac4250a6217a21b8c1b7037219f2097c815025e219a1b3ca8510290a6640888390fb2253c14c42fb828e0bea1b2c28b11ae1cec24340bf85020a0c0da80be86c3051c0f9859f0e7d0cee530835e86731f7402b87e68663106c1998ad0865f004c41342b981c60d9215bc1a50fe10a8e0088b5685430c2c11b896d0d5215e460742958b2e16c430d80bb0b8616fc23188cb002609c426985ab042a1f7442f830b15f60a5c42c85d1057e0a8411880230d421a9c48286b711fa25b4352812305061bc428d847d037a035c293825386761a620f7c30b042e134c443801112da23d42bc847d08f61a8435489050d6e24441d38427082e183c19d88430d32048c35281bc8283050401141e38eea008a0e2c023052a211a088c5970b3622ca005c11109be002a088c00b022213ac463411183de22d412981c511a2078c08887b283df07bc469800b09a607144688625015d094e00584f90fe507be00584d3038a23442cb80d9038a234400584d3178613e452387f2809316fc2518252801707144688049116a0f9c02488b5001607bc3d981c511a2166c41586310c4a170c43988d304de1fcc11ac11d07e907be0058049116a07144688631147a21ca005c1c511a2012445a81ef001628f4686400b809222d40f78235038a2344038800b04760c8c61f42359056071446880710b36002c3b488c70a4a23c432186a7081e23f44ca8c3083df071446888d3086a08d44398a3d04de0fd43d981ef0fe508d60e288d10b3601c42df800b105608d4281876900be1fca11ac8c7038a15dc4684049838a234402487b3046a02ec15188d30b2e170c138827310e61fcc15c82b7118d0ae60e288d10176165c2e182730fe609c4439800b1056017c3b842b78402002c415888b0f1e0c2c478896b13721a84353847d08f61adc51988fd034a1bc4565802f0a4e116c150885d004603544d942a380921ecc0e288d1046a02ec005882b0c4e21cc13885c30b32231c185852508d90a6e14d802284ff09c40e042358c4a01243d988d31416071411a88d08093015c4398049004609fc024802300ae21cc4948057038a2344439882b001623c41518801118e14941ec830b030d0a8e005882b11e21a9c47e8a330d522444024802300ae21cc3f982a315d6231a151c7f3038a2344005849d02fa067414d404980ae21cc41581c511a2002c02488c703c61fcc15184290c4a23c435486a711be12744888a330e9605f41ec82b90ac6007a151c8d303de0fd20f1c05710e6071440088d08093078c35486a711be23f43a5891107b2012214fc5250375012602b804911a62bac14f40498a4a012214fc7f310e60714468859708121bac07241c5838a002c415801111e2235c3b9899684ab106c22541c5838a22d441582550fe629b40054299877608c2148c5451261071612a829102e6187c469862d03890a4630f88d3001a167c12a87f3001620ac10a88f111ae1cec27d85ed13b2)))) (q (q (q (ReplayFast.packedGroup 6 0x9f416b88c286330b1c23a427d8fd60fd40fc827d0f56208c1498a1910a909f613e862b04fa1fac411829310aa13dc10b8865079e00a42f9814d0872184c10f427d8bce230c0a28a14826f106c0a6835a805309f401485d9074a18ac09b427d826e208c1498855042e22b419f8822826f00a42ec83470682179c46181450bea09d413e8a3d04e204dc010427d9046230c01485d90bce05142fa827507ea0d1c1a087ab04fa04dc08e87eb05af09bc1f5427d8f56230c41183f5023a1fac12bc26f070900a64118257114a00a4456859f088a17d41fa810904fa230c51e87ab023a1fac1378619086909f601488ad0b3e095c452844505ad00a62f380290b020514309862b02be066e41e8195843e0bb20afc319104500a6014819502be184c461415f907a09940af4195805220f44118257114a09d408482ed0bea113c20783330c56230c08b83cf0d461c0450a87ab024a0dfc234416d877a259a014c257114a09d41498855005204242fa83f5081e0ccc05f862b118502fe411821710f61dfc47886a10d521a9c50a86b70cee1a0448887ab07aa04945db819516021f8401f803d0af2066c11e816d04fa1962014c3f50526215415f85d1104609d410b834b10f61dfc47886a10d521adc4dd828300962dec0dc80d5017e00a4186863c84af179c13a8257090220f420083f50526215425d88ad0c2a0514411861511860afc43d877f11e21a843548a150d6e1a043d5804b032910064118481107a176c2f38487118605142fa840308020cd423b800b05560ba43bc8bc3012613041e6448784ae09d465f88ad083e208c00883d30e92252a240c5db0902117c17644818c32095e2ed85e71046106c2fa814504ae20f4309837b869e0bb212bc01111e2235c39d8613069e11dc1758439079e252a0e1c1c304ad0aee166847480870dec021416d857605b223fc3f30c8d11ee10f847688df1044237446381ea02c221fc4f509d6230a210c1110c5a0cba20ec0370e4625ec51c4149859a098c1f7814904160bc2108c47505e2116c10843ef99120d121e0c2cd05e10ee601587f104c613d40fc882900220d7c3a18c51125a05d447a8cc510b50ed601582610f6223d45db8d1d10b50e6e10b821510b6159c42140ef87ca03ba0b2c2a702c90b2e2488172852b237c3878aac821f0a543ee400980120b2c10f83c5079a0fb4236810f004a0b34058436d843e0f021b3c91303d90cb63f880b710850c7616882cf00a500960128ad085db0b3423b407980f22bb2157c0a3011d010e29a842100860c1c32f42a9871e0f9410f83c6838b1d0c49681c4852b01dc0a7801d067621ba135c3cf03bf087c21c4181803a26920bec34f066904ce0c0813282730b4c23a40ef871e0b7418e40c986061122056c089029d007615480ef10d6166409c801d08aa05f441780ef10d602b43ee80c90932077c57182af0f3d077e3a68814819305f441783d1102a04e4077886b015a1f740b0841f0d460abc33880c882fb205409c80ef10d6007405687dd03be13842cc817d04d606740b088f10d5219dc50980c884d7300440a413990e2189440a887104d620bc59681df015a1f7419188150d5e04e404980f90796183410f426b90e2077c19180ad0fba03bc4358599102a27dc01d879f006e0cb41ec860d04d619c410f80b9012603e41e5426b81de21ac2cc803b0f3e0f6440a88d70f5a071647a81c484d30f6401b8b7f1401077e077886b09fa0bb44388625093903be05687dd102a09a43cf80ef03be21c42cb83d104d61c5449688f107de118a135c30b09da125c2bd82a083bf03bc05687dd102a13b420e885081df09a43cf80bb015a1f7440a84ed052a21c429281bb06da2dcc38a892d06ce15c413585870b02183447a884705a6095c07781df05190db6134879f052a02ec1cd85c70b86161c2c2860f06da20521cdc2690f3e0a5440a826b06db20bc61788708627119416cc21f00150a56134879f015a1f7440a84ed0b2e00ec417821505b20a54084830b11e21aa4353896d122223f42bc86f1130e0e9a16cc21509da05f41b68d150aba2a2a134c0ad0fba2f2c40a40c381860f2a056c8150b6210fc435830b09d602b413489490f3e0f6416c859710e214941cd42d9902a10fc435830b09d602b413485b112921e7c1ec83b5042a0b6407c8af711950b6640a843f062621aa134c2d91426165c4fb826885b302b421f886b09d60c2c40a879f07b20b641dac5290737061c47842d9902a10fc43582d90627189443880ad05b6058216cc0f90b8609a613483230b0a165c4df833684d314045e1831310e102b64178269015a26fc0afc59702bd02b6134843f10d60ed431288710b2e170c3f682d9077a25d4056863f0de902b6134843f10d60ed431288710b2e170c3f682d9077a25d41698847191602b216cc39b102a04242cb847700160cd416982d911aa0d041a388470bea04dc64f8160876b09a4085c0f9043e11542c285c70bfa0f12056c269087e21ac40a839b0b2e042408584550b861fb42fe8c9f015a25d41dc845f076a17fc2ca85f5091e05841a0813687730f3465382fe815b02b41dc83bd0b2a0cd424686f484b309641de84768497092c2df443f8a060bb42cc89f701b10cd6005833508ed0cde10f8336865b1d342504023887201a4011805281c7038c196413781c6) (ReplayFast.packedGroup 6 0xb6423b80fb0a8a0aac18f877908ca024c23c84d5018502d62cb836a80ff01fc05a805c80ff005c02e807f0c5a16ba03fc36b00fe161408340b582ea053a03fc2730381017602e807f0212051c2cf80ef0749017602e879f003e04bc0ca407f80ba01fc00f881510e214cc0ee819480bb01dc02e814e80ff01fc43888150022065400f84e9021202d40b083a5052e17fc1a78349017e0d943cf40bf828e07cc042815e816b01fc43888150022065400f84e9029e01743cf83db03e216da02ec07f10e220540088195003e042410f83ed05b203ec198846500ba0c8c3a9409d802213bc1eb8a8080ff179c6128194802f007c00b87dd00fe02743f88109016a051c1d287d7022218b43ca87ef03e610d40ed816d0fb21014688819a816b01fc00f8017013a1fc43ee862d06721e540a785290fde004c0ed859701761f642df84d301ed027600b86270fb901fe00b807f0b6a1fba03fc0170fba004c0888795017601fc0a784350c4e1fc40848147074a10cc1ee80bf167d01fe00b87dd002604443ca80bb003e00443ae87df00fe189c3f881db0b2e1f642df88f1042a134c35086a90d4e24b438b891111fa0a5c3b68a5d02e604540938119031611e42a582430cd202742bf80b50baa18cc2138310831702ec2cb85bf09a6076c3ec8109002603dc0cd851904aa0f0a0b9c01302221e540ed87d911e20a5c3b688df0d8202ec2cb85bf09a625e42b180f791e21a9c47e86a912220c2c249857914b603ea00bc18b002e189c064c42103f5005e00b80c18c5a062a00bc01f09da005c07b832f018203240b98109074a14640f9829708660f743b68361042e112418186908193233c48788428183007c1978173042a13b40f980c102120e9428c843307ba1a4406483608183233c21a80c1055107162cf859b119d005e0c5814f002e05d602b80ab8c4e07ea00bc14f031601fc0e2862d031601fc00f84f9065e08e43538a330d5224441f6821f0402302c0ba801701520c2c1e38593071234241d388cf081e03ea00bc32f04721a9c5198201034a005c60588fd0a36237c36086a912220fb410f830b0de207fc24b85270af20be41d3840f082e03ec21c8843022a05ec05582e6838b053c31181c388520cbc11c86a90d4e244447e819f803e13e45e34139889604e416981c3051903ee084821f05b210e407d847680ff01fc0cf87dd0f2a04443eb419f838a18b40cf41c5803e067c0e2807f0f3e126440a80110839071603f819f038a05843118829022207ee0b587b0838b205403f801f033e07141b141dd888e1e7a0cfc07f032a067c0d9c16b02220cba0cfc195065e04444c5407f833e01fc0d9862d102a0504128826b0882007a0d9c07f034703dc3168870833f03dc03f862d17cd02b6278830b07ae0d7c46d886480ff01fc056801f03ea0cba03fc0f7015a007c197814100fe0584467819f01761a9c47e899f03360ae40ef419b88a60c4a0cac01d10dd03de07b8623031504e622581388317043c40a40f781ee119a085c4eb003d03de313801c803f03dc0d9801e818f0b3413081d103162a740ca401f803e083a02fc45b0cad007e00f805f10d600a6137810a803f00a4462819b003e031c078c265043e11542c082ec803f00a4462819b01e2007c45640f1815e208c41e851306da0aa410f84c101261e0c236401f904620f40788029118a23c446f874b0d4e28cc35489110cee10a406387eb10f613e40a287ab006e0f6413483f714aa2d6c00f86390ac6068a0a2c271142a07042c085850a260b642608336827f04fc1e082bb00aa0774029806b01e610c2078c1b301ee051407880c700b20b34130813185e2191c1f9847708da163422984ab119103c601488c50336031c07888230fd6089c0fc885511ea1a9c519813115c61eaa0f4c21f153105160a281b380521ad20a2c83d028a03dc3d580f1036607a4411811110d607ec107c8c30052187c46241fb84de10d20f4c82317aa1faa0d9c029118a066c3d58823005223140788215115a08cc46f874b0d522444088886b00b214b41ec801f081e03e40ef414580be03dc01488c5028a066e30f88c2828b21ac098c0f104e20704010858502e6041e2fe833681ef00a431288c481e30a6c063c86b00bf00a431388c4805300a44358631005221ac316802910d603c40fd85e7104604443d5877f118605141b5810703b61fac269883d042a08c402f86a10d4e237c42a89050d6e28cc36082ad10321cd40d28979006a03dc071813080bf208c2f3802910d6186c08887ab1186076c41e8215028a041c26980f106d6083c3f580bb03f60424118805f0d4e28cc34f819d02ea0c4c06385f50a3210140e5835d036610c432b82d508b607a20b6c35d0959057e21c813b01bd03c6014886b0c5a00a443586311186179c014886b0c360514084882302221eac1b5803b01761fac41e820111e21a8446f89050d820a5c42a843712f2045418980c70bea10e41ee834f1149031e20d8333114902fe1a780c7087100a6014862b017d00a605f8613005217ac05f815f0f56066c411801109ea0f8c078415f805217cc0a6815f115a07cc0ef415f84fa00ac41e815f017f09f4461826f017e0e1445640bf85ae0fd413e85e7028a230c13787ed005209d414985eb10aa02fc41e8619022e0bb415d816d11a902fe20f80be85af)) (q (ReplayFast.packedGroup 6 0x32c3d840f3803e005c004806901c20c7401484e9058e0aac42185a7105200e41b287b080730fb4095803881c301a4421801f002e0024014826d1052099c3d840cb92a60a2a05ac8290052110414d40298052233a011c3ed01e6008a034c61f00d101be174801680db1164208839118ca037c2064069803e005c004821f005201a419780b500de216423b845908a6223406581d1049e0f3c1f2806c8197005c004821f005201a419780b500de21642e7819902e223c446f874b08da116c1918d0706da254445840b5865e005c02c80690012066400f821f005205c423b845908a6223412783cf07ca22c4478830b1a0e10fc0c340a5854e01be225847680d3002400f8017043e0aac163831d00d201ba048c281050606d40c180d3058901a642c8199005205c403488590436173c441832f054e00443bc88f1020a1a8446f88b1120a1adc3a58247050225441ba809080d301a4197409182aa076429081bc80d3016c04883e5019601a2048c0110436173c3c3888311620f6418588f50ef226dc10c86a10d52237c04c86af0d6e24443a58247050210541ba81d90c9501be00b800900521ebc00f80170012087c014831d058e21642e783ed00d2341c20780f30bd21d2c376870f037e0594355406d876222c2018c64700da0bc413687ae8013007c1658091001200c43f8801f09e2005c0378829043e0bb422580a510b5025647a824080df024400480310fe2007c27880b30b62005c42185a7043e01bc2368545065a02bc22d847703a2112c22c827710b62d7c19e80f5016a16dc39c89050d4a093c00f80090b4e00c43f884f1012216dc3a0868707ca025445940b5879e0f6c05a88b280df169c278888705560b1c18e885b00b60f8c10d85b70e721cec48288e912b218ec1248317012601ba052c2170a8d024600f82cb0122005c01881fb10860534166826305e2082c19e820507de02941f88197044a33b206dc34507e6163417640ad8a520a5430486b90d3a0a040b183ba8123002400b801f00621fc40fd814d105202b451388b303e623c43538a3311fa02d404880ae816b087c2378438815f114c2328474815b20a415582c708ba1a844828735012602b4037c2a9116500c630f8009801201bc01880a18fde01fe08e832e806301bc00488cf006201fc00b87af015e210402ac14d04c60b3417882a700aa112c111899b02720dec05080e0815f1ebc0f9832f003e14cc057406f8012233c03f80b500de341c3f7832f04721a9c47e801f162e1fbc00f84ed11060cbc3268239083210ac3538a3311fa2dbc28d85150d1200dc57180db034101be037832e820b024c15440bf87ca02fc1df841101ef066c44640ef87ca02fa061c21b037a0af4319406f801202d4467803100fe341c3f7801f11e21a9c47e8a3309da30c428d84db16de1064215801f0fde08ec059878711062b8c32d82a9051201bc23140b58012005c3d7814d016a2104166826307820cf41f980a5056a0bb205ac009119e00c43d781f31a0e0cbc057c7ef003e005c3d7814d09da136c20781de801300c400b8a3d065e02d43f881fb023a00c400b82b1016a210c1978011003e1fc403f8a3d03f623c43508905051e21645b080c30a4e02bc26986a711fa146c51988870f1601c42898ae305120db41c780bf07f213041df819b0011030e19780af09a628f40fd82b1108623c435388fd0a3628cc35086b7120a0854443878b002224dc24d8b6f0ae615e41478859006e0c1c571830f16c21a940d0820301aa06f40bf80730c7102d605a8030817f087c1548105087102d6197801f04721a9c47e80af09a6166c2928c310c860c0c207818e806301fc01888cf1162070c3f74083816a0cba018c32f010600c4197807f002e007c06180bf01e21f62061c01f0a66030c08e87e7021606ea061c01f0a66005c06187e70f2a06ec13884d30381030e10a801f0a66005c68a8253029a09c405d81c10042134c2c08a75054e103c1638431042201ac1784031865e01fc018808391661fc400f8bcb0f62051400b4031865e005c00f803101060cbc05fc0b501e220e205ac4ed053d00c619780170062020e3f3873708520d9a018c32f002e007c041823b11e21a8448280190d4e23f400884ed0a4a1934179851b06a20a3c20c88590a2a1a945b084c5051200c45ed4083865e007c47886a711fa005c2928c87028a094a03fc08300fe007c19780bf0fde233c04480b50f5d02fe00b80590106032c03881de8157116c23a408380fe0cbc04188b1002e089c42c8457003d020e197807f003e020c05587f102b61f9a055c083065e01fc00f80ab116602d60fc803717b502ae19780831796007a041c32f010601fc00b801f016a005c3d3883904c602ec01d8581027d020e03f801f065e085405587ef119e22c4299801f09f2020a055c32f0156339419780ab042a01fc00f82310d4e28cc0ad8bd10fcd02ae197807f002e007c05588b3016b089c22b88588157007c299832f002e042c0a282150f4e020e185869080ff0a6c00b405d88a6223202bc109074a0f74219829700fd005e02e862d00ba005c0d98057002e051c0f980fa80ff0d841a780bf0691005e197801700ba0444055401780ae005c2d7859b06d5015e00b807f00ba053c00f862d00ae05ac05a810901060cbc008884111e21a8438b821f07da) (ReplayFast.packedGroup 6 0xa4c42c8c9f01ca018c3ec408b80d2000c30d80ad0329018e10a80030c360654034859b003e00442948147016a0a4c21e88f1052a182442c80e50d421ae45a082bf05de1d74082804b06f204840fe803300c50016001861b032a01a4197810b003e14a4045809d000a22cc3f88843005620fc0fd866107b215f415040058006186c0ca8069000a0faa045c01f065e08540458afb1165022e00f80030c3606540348215192e08c404586a713fa1f9a034c0170006186c0ca80bd119e027413a814701c206643c38883003e14a419780a103f605340f9808508720a4c227885900d203ac420826319821c1c0c889dc81d7007c29480030197032c47840e1817a0714467843f003e14a40b8832f013a08540a382310d4e23f41cf849a81970afc2e885ab0d421a9c35b874f0d3e012c2fd855f039902f6197801f03ea22c205ac0030c3609d40ca40a5800615242e885ab003e241438b874f136a291456285fa802f18340014005800a005a04ec619000501ce305800280d3345c00f405d88b2017200dc45908be11da00bc26f0fb10016132807a8007000c00d862100d20cbc002801703da000c00d84230f0a007a00dc005002e000c00f8073013a006c41484f1051e04f442d401b80e61fc4034809d1052005c001801b07c202d40528742816b006c04e801f00e6133441440a5925a23c40528842803701cc3d880731052005c04e801f000a000c3f8802b10860a3c42d88f511ae1cec00d84d713b1027604e80731052005c00188cf147a1ec405a8bdf00d102d646780ad947a05bc3f8409d800a005c001801f00d201cc04e88b2814b24b41d783b4813b20a4052841f0139029614788dd10b1022e13780a480e700141fa801680d3001414d8016807f0aac12d831c80371fc41cd84ef13c900160658003065e001403480bd003600fc3128bdf0f6100fe00f8017000628f42948d3d083e1ba200dc109065e01a4002801f00220384001852903f213b414a86090d3a058c56d81cd039600fc05a814308ba085c0db81b9036a1a843538b41146623f43658937003615e404580ad01aa06a40c280ff0d1201cc31a40bd865e001403480bd119e000c211801f0a6613e432640bd800a007c27681f90a5204243c38883065e01a400182950e4e1a7456d80b50286085c05682ab08ea15141bf8568816b0a4c00b408b8a5223c435388fd126e15e451986cb02f613b429181f916ce1a8410a82950d3a073401f816315b61ae430480ad01aa0aac15e84770442113c20983fe80d3005c0f1801f000603841978005016a01a431284ed03f214a40cc80110f6223d414a86a10d4e1a744828a3311fa055c0e681cb06a60adc36589cb03ee06d4007804516c22ce2034c0b5003e0cbc00b800300d228f411388590c4a115c4594069802e078c19780b5119e007c0018cf302a1010e4e5863a800b000c02188f3017a010c00f832f01c2005c001808b00d2039428085c70a5216ec1e7800507362c4a05ec043000623cc00f832f01c2005c001806901ca089c42c84570b7501a602180688117010c00b826f00d3233c31280028087007c19780e1002e000c2948069016a022c2cb80e50086263c1c287e68087005c070859701ca1e5400181250eba1f7c00f85290212099411c87d90d521a9c16d868111fa1f9c1f38c3d071e042c2ad84070b7e010c28d847d081e1304075831910b1022e00b8983065e05c410a80b5003e01a43d782370d4e23f43548705000601ec3c382db1162167c665812501c214a4084827b011602bc23b85c5089e117c2fa822d06960b741e788490bf210fc016809706fe125423484130cf1022e00f852901c2005c155831d00b610fc0824069802e260c00b80b5065e000c00f821700d21fbc51e8b130fcd01a6197821701c2042403480f51162167c04580e1017a05741d5877c820b085c1188609052a1a8435c890501221cca045c8b10b3e042404540f5803e2c4c001408b9996101c04585c481e709b413887ee81df086c322844281c3032c00f8551065d033e19788f102e1032e3158002811722c466584bf091a022a05ac275002d00a6084820d0c8e0c742308476802f005c014406984e60292014c1810005005e318800280130f4c20f8a828007005c004810900060bac23d4003802e00240348147021200a400180b701dd01a600b8009021200a400180b700d202d400f40b785da11fc1e040b587ea14a405a82a307c61104386881e816b0a4c0a183f5065e327c0528457116102962808bc280d3002400b816b029a01a4037c1f3028e077a034c009002e05ac13a821f07da2a1c04740038012042423d801f0012005c149814307ea00a415582cd063a0bac02d806909ea0a8c00183e30b6e1ce43a18905125a1a5447a87d7102e20444e584ce80070a4c084816b026e087c1f682d90006093c07d854500ce051c2f880cf053208b404984650ef202dc3eb4069802e0c7402d82cd05560024149827507ea01a401483eb001101a600f81430fde220c3c3832f09f2253c056402980120424037847a8013005c0048029059a098406381308053007c00b800900d2210c07080f3019602943d8882904ce00a2052c0b5029a0bc432383f3014902d602c82f1041a191c1f980b5079e040a065c0f301c2007c00b800900d200a442185a704120a3c1788829029a))) (q (q (ReplayFast.packedGroup 6 0x1e1c47889ed0d461a8400d85750d5e1adc155831d0e66016c04840538c56020400288b1065e210410a803b083e0f4400c80ad00d204241fe812e8077020431582751039006608581070606247a002c019000a28f40af40058032001401d8079000201d401d807f103900ee0028019021200ec0f9806d0032001401d814703e601d419780531082220c3c3800d167a0e940a682750526146421c8859089e032a01dc075000a186404280ad001a00ec084823f103a00141498056810b186400280190212021203fc0cd003101e6006803b0722122c339804680eb001400c8109010e01d40f9806d800201e41a7807f027601b40a0407580ea18bc03b4085871e0fa422f807f011202141a483c7014e037a043c0eb00eb001400c86130c5607cc0a680790001015e0298005001a00ec08485f5197e11141168465015e021c28b4053800a058400c805300ae18ac0a84053800a04e400683a50a5e0fd4002402784c633041594005800a009c00c82a7011100160028081004e051403a8053021e271403a80530c5a043a029c075021200640f9807f0896053416380af08ee02ac1f984a500a60efc1ce40818c5604d203ac44b00760424085807508ca02541c98595068608ac05d82df08e2020a03ac109099600ec0c48074804f009c00c861f02ad01fe01d839107fa04ac1924079869e104421c4075967608fa013c1510033006407380268033006403a81af00f2044403f800d027e043a03fc07500320fd4006813f000e273a03cc019017e01d40d780810c560cba03ac019000a01e43d78075047601fc0b84075817e00640ac82cd0f5e08ec0b884f9007604240ad8021015e223466080b5006e04342ca82df089601d442c88f50ed6097a0adc7af003208ec0b880b517be2f4a03cc5a3000a004403c410d816a0e4a05fc019047605140d7861302e22cf411a832e80f30f8c27a8c56803302fc00c88cf0f5e04340ac83f50142006405f88cf021a05640ad804700f209d20adc09507250436197801982ca00ec0848167001a18ac0b583a501160274040811100ee0a4c13a822d069e006423b8349021a056a040c109001a0e94052834f003211dc1a48421050e0434040881501be09d20b3c0bf0f620014421821509ea151a0b2c145001a184c30c8147074a02b403ec39107ca01f205fc5e7017d057e00e8015802a004a05fc625028a187c05f415b8102037a0acc7af022221ba0abc085016a1c7a0a8c0b5097d05163068613119d04ae2f2812a80030ecc00041438656000200ac015000104fe1d680008007000c1d0413d893e000209cc3c9000104c624e8000825f084c000412b84520002023c04700010036006800080cb019400041278ee20002091c8010001047e1b78000823322e4000410b89fe0002084c4830001041e3fe8000820b10bc00040e789fa0002070c00305c902f618d8000817731f400040b582d20002056cc6b000102965858000813b14dc000409582ce0002045c53b0001020e254800080e7121400040698b3a0002020c599000100ee2d08000804311641bd401f81ce0002002c0051051006600085a108b20d3c208839102b1005e0c98000800b187c1974003892200060018619000a000400c801701390066001861b015a0654002803b065e006413f80bb04e20a3c01088590b2e005c00f87f10082140443c827911e20294350401f803200ec001861b015a065413880210b2e005c002832f051e21642c2858704fe007c0cc80690a2607ba034c0ad000a000c30d808a803302b400280030c36065414780050006186c0568195053602b4002885900320cbc001861b032a007c22e86a90d4e244447e83f5119e10a40cf4019815a220c002832f0006186c0ca817107ea233c14d801f11e210a435089130d6e148429880188077000c30d80ad032a001414d80030c3602b40ca8005051e007c05688590076020c05688590076000c30d8195000a07ec1fa80ad19c20cba01dc01f015a00ec2148785065d00ee001861b015a06540fd803b00d1006610b80030ba2001415f84090246076400c403b800a000c30d80ad007501a63f888cf04de023444a85c6808300ac4a640018006000405680fe8003000451e80e0803305540de4001802e01a40028cbb002600140348cbb038a06c414d81fb016a13e40088069000a000c43c88f1042a1a84353892d120a1adc47e8019017a2164418801f0a36000c2e88011000a0afc4da883302461a9404b8179000206f4293831506a20d34020835680d301cc03480030c1602d40fd83e3003e13c408f8743125a001404a40b5800602d469a80b5000600141fa860d0fe103fe30d819481eb183465d40eb8c3601da070c00500060fd4056889c817b001414740b58006186c0028017015a06541fa8257119d02b63098002813b1094459406980d220a2045c29b032901a600283f480770fd40ca40058006184c001860d065e02b4001861b032a01a404e80050b3601c408b808b1085001605680030c360654034809d000a06640458ce3108607ec13f803b0a26161c2c2860e815b000c30d819500d20274002832f015a28f408e81fa815b007c04588b318562b2a045c09d000a01a4001861b032a165c08e81fb00c709c401040058006183419780690006186c0ca801f021600142cd8a3d013a01c40fd81170116) (ReplayFast.packedGroup 6 0x85c56b86d9166a0ea4186830506e20a0425a86b880330bc423b8115143d005e45880050fde0c8c1f480a3025d003e315832f0f5e071c04083f504ea049408e829310b200141978171042a1ebc4418787019e17e411786a1012e00cc016890501de110c31b823d15b9002e54680048013031c13080b6800f16242c8807315290016004815f0012001407380410246047c13285bf07ea04641db8047000e057417e40058012057c00480e700822cac00481310012004c0078005008218943d8811d01ca1fc2002c00f0012002c0738041002e046419080d9000a00643d887f112ee2b2451040198012039c020824a8017002c00480e700822cac0af400b8012003c0058130801f049c004400b8012057c02080e502320c8400586250f62054c3f84005800a34f2005c0090536057a004c00f001201ec00c800d0036007c27c800b00562cf417d807905a602bc23b834f111900ae004800f00f6006c0cc80a10f5e098c015400b83f20034034832f04ea094459e8159028206342fa88590a3202b447a834f0d4e002c21d86850521009e16980e2803f002440e8009065e003c03d801b0032001445888830f0e07e41498859042e007c20f88f50d421aa435383d10d6e244434f83fb0db22b5c1d183a902c615e4186837103960724142851f007a034c06a82f702ee196200fc2750031006e00c800d00d2002409c801b07ea2cf42fa8313063d006e004881d07ea006600488cf08ce0024467800f0356002419780190036003c00481d300f5006600488cf08ce0024467800f0032007c30682cc803f002400d4019803200244678005065e003c03d88b1110608ec3d783d9006e007c1668021015e22341a5829b08521eb41aa867104d202e414788591536244c1c5851d039e027a00fc0091139006e013800e803304d4004c00f00360194060800f0036002400f80188057019405488af0189007e032800507ea001c047401b800a006c00480ed102a004400280528037003c00481af000a13d430982cd015e18ac010829300f22b4c55e829d0e61006613a8009801e006400480650345002600c8005001e00ac00f802f003600d445984f50292002402a4035805600d41318621029a0f0410580db067900d63108054805f0064007802b000a037430588b306761fc200fc00f0032001414d861f11660f5c1dc4019800a006430f837680330014007861f116620a43d8801107b6007c23587f0801f0064007805f00f200ec07b802f0032017c00783ed008500be01d832f0032003c02f87af02b20fd402b80a0801f00ec2d7805f0032001401d88cf00da0534007802f043e0fb421c824f089900be01d88cf065e003c00288b10852004402f80191082220c3c383f908b20d3c23b82c7063a216402d85cf005e1fbc27c88f112261a8435385630a5a147429589050d6e28cc3528b67018500be16382a7002d003e02f80190076019c007836901ed003e033803b00da2104197821500be006400288b111061e1c02e87ef09f20a6c29681f911e21aa43538a330d3e06745b381a5039a05ec0178035033622341a5800f008a194c31b838d0136195407e877880bb00640a6805f0076042c10f805c80cf00ec00c806d029a0cbc02f884108b20d3c216800b087615141bc80670fde13e414d852d03f2122447840678032053402f834f085a10ec22c8477063a019c035803b021609b44ce82c280db00ec420832f042a001445888830f0e1ebc1ec806d085223c43d684c911ee0d5446f868f060a0c342ba838b0e9617a42b1852d0ac2147400b867d16ce1fba036c03b065e1ebc036805f00320164113885911ea1a9c519821f053614b45e889130fde103c085805d887601fc2c0805d06ba01d203fc05f003200ec16c847b08ca0c741c1888c80eb001408480bd06b2020a036c03b1082085402f8019000a22c44418459069e11dc15582c7063a216402d85cf11ea1de435086a9072a241435b89110e660a0414181d902aa0344164840d081e0fda02fc03b1082220c3c38019000a042459e805f00d20fd413a8079065e085403680ad111a0a4c05e850d10b2134c08582bf0ba21fbc0fc8231048a1a8435381790d6e28cc34f8283034a058c01780d480db00ec00c8b3d00be04dc01d87af00be2cf413a83f51082220c3c3832f042a23c435086a70d6e28cc5e8829310b20afc2e88409009602440908033070207f432440618126018202fc03b1139010e006841b069e10e402f800a807700ec00282a30086014e53081a7029d010e31688148077006401d8613000a015c14982990546010c18083f500ae01e400680690bce00143f3811d00da07ea021c07900a60c7402d82ab00ae0fd415185e7000a207c40b87d71026086c021807503f501e600680690116087203ac00d00d201b60cd81370459010e27b83730e721d0c48286950085015e0068069000a042408581050526025405e809d045a106c1a78325073212c40234053801a01a423b80af069e08b201dc01b000a0a8c30f88b30602210a00dc61f10510066040862b108200144588883065e08541e8837f00321fbc27c803b083e18c443783f503f22a2c35183550d5e1a3c38081a50cf6040408d8468803318ac40e8053010218ac19780051162210410a803b083e0f4400b8019015a18640cc8859065e0014458841f042a)) (q (ReplayFast.packedGroup 5 0x12c0168ad88043048c003401f800e004430c860d000601e4006804100e2051c1d2809d00fa1cfa001c00700260474003804100060362008c6190022005e30681fa8023001c30c829b001e0fd4020860d1166023406c400f800a001c1918112801303a40094007800e003c00b8009000a0c8c10f8021059e008a003c005001e005c003832f06461ebc008807b059a00dc08e828f10b223d4354867706da22c41ec80288023001400387af001e005c197888310820854008801f116200ac467800d07ea23c435086a9120a11ec103803e8057001400387af003e22c41ec8011065e210410a800f002e220c3c38323099210a43d688f7061a0d5435787190ce20e2c01f840b064e00a2008c005000e0cbc42082150f5e003c00b801111061e1c19182e3044e216400f88b107b223c435086a9120a19dc10f8b61005611ec236858b08a615641e681d500c1007e0028017001e0c8c1b64017801e005c00f8005000e0cbc42084df01ea23bc0078007002e183446780790fde03cc14983ed005e0e1c1498079029a02cc09b888d05ea00c417081e703c2050a017c20d035a013c02682e0802f001c19787af002e01ec3068235119d005e00280070f5e0cbc00783231082183446783f504ea0a4c42c8005057e174426f8549042a0044441878704721de435086a911be024c04c80970d6e1d3c343812d05062dec2fd80d7089e11442de83cb0df60df41e783090c6d001e0078613000e005c0028323059a008200bc005001e001c0a686130646005c284836d043e0fb41e28caf049e163c2c2858b072a2a5405e851105b1008610f83ed078a162c23d4017801e184c003861f002e008418e82ab001209b413a803910850086002826d029a0bc432383f308da12ac2298476802f003c30980070c3e20a413a8009800a0c8c1b683ed055d001e00286130b4a003c00b861f005e001c26e8c56800f00140078021105203840068079014a002400383a50a1202f2017c005001e187c30980170b4a137401785b70e8624b447a88f1192220b2017c005001e187c0fd861310522044160802f0e86337c3eb402f800a20441498813043600342d2832305821ce4482847b05560924049821f079a0e5c04a82fe8057001417182ab063a00fc123805b02661b72014c21f08f6162c5844017800a0c8c1b68016803f00141f680a90ad6014200dc12116d1005e1f183d70f4d003e0028017033218ac040861907ea00340078049059a098c15d80a91412006612e822503c9005e007862b01e61fbc040861904ea0fd41498859001a0dfc19788830f0e005c014841f07a2006c4b1801880370aac4d683d1083e) (q (ReplayFast.packedGroup 4 0x1bc1a7814b0b95004e0018011103a18bc00440118006057a003c011000e188c00980c9000d004e008862f000d00460018007002a05641974007800a000c008801d10de13742d2879f001e205430f8871001a01e40048069029e11cc20785f5013a001c012401180060602007c0030c2603fa004c00300ed001e002834702f9000e0038003001203c4002800700120044001832301f2087c19b83cb0b160e5c23d82d1016100260038041001e2cac1328625001228541c28013001a32743d84013800a001c0018041022e0b34132812305da0aec12c83bd0031003e0028625000e004c0208a15001e139c00b87b1054a1e6a00bc625000e003c00480130c82047433883f511ae3372007c0050012001c0098041142a003c09187950eba1f7c3ec87e7024a0f7c10a841f11e21aa41aa89ed148624441c583a9064e19aa008c04100c50026002800900b2001c00180410646285407c821f066e03c408183cb072e01340584009800e010450a8625001209d43d840098c4a0a6c0088bd10d1e235c1138009000d004600381231969000e003804103d6186400b8011000e18643068003003609941f5401b800a007c003801300221864306800304ea047401087e70fb21d743ef83d911e2085435086a90d4e241435b867700360a4c09482bf0886) (ReplayFast.packedGroup 3 0x1e000c000800500110006000800f0016000c006801110820cbc0028007043e093423d40038c62000a005c003000200444e240038006000631680008007000c0ca400787da001a002c3230009000600280030026003431580010fba205426e8015002e1264005882f0c26009c23d4017800e00141f6800d0c26087c543813d0669005600383ed04a20052000c0050002000c003881503320ca40eb40158c2603ea009c0031849002600383ed03d100060008003029d000600a8003001203fc0098000802b000c00885af001318b4004400180f2001c00981470002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486501 : (runProg 6 (evenMask 217) (s2486501,get4 s2486501 0) p2486501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h36 h56 h58 h64 h74 h82 h94 h100 h107 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486501 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4007,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u56 Z1200 56),(R u101 Z2304 101),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u65 Z430 65),Z4094,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1469 u30 30),(R u57 Z2503 57),Z3456⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1704 65) 101),Z2682,Z3759⟩,⟨Z935,(R u56 (R u36 Z2030 36) 56),(R u121 Z2931 121),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4027 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1254 57),Z2344,(R u64 Z3276 64)⟩,⟨⟨Z522,Z4127,Z522,Z522⟩,(R u94 Z1546 94),(R u82 Z2574 82),Z3563⟩,⟨Z769,Z1765,Z2758,Z3823⟩,⟨(R (R Z994 u18 18) u28 28),(R Z2138 u58 58),(R u121 Z2980 121),Z3947⟩⟩,⟨⟨⟨Z265,Z4047,Z265,Z265⟩,Z1360,Z2370,Z3331⟩,⟨⟨(R u74 Z575 74),Z4153,(R u74 Z575 74),(R u74 Z575 74)⟩,Z1577,Z2626,Z3616⟩,⟨Z797,(R u101 Z1892 101),(R Z2802 u120 120),Z3863⟩,⟨(R Z1070 u69 69),(R u107 Z2207 107),(R (R Z3100 u123 123) u128 128),Z3966⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4066,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1425,(R u107 Z2427 107),Z3395⟩,⟨(R Z647 u69 69),Z1605,(R u56 Z2654 56),Z3668⟩,⟨(R u65 Z849 65),(R u101 Z1937 101),(R u64 (R u56 Z2870 56) 64),Z3902⟩,⟨(R u71 Z1169 71),Z2242,(R u121 Z3143 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1219,(R u101 Z2320 101),(R Z3263 u123 123)⟩,⟨⟨(R u74 Z479 74),Z4100,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u94 Z1475 94),(R u121 Z2525 121),Z3500⟩,⟨(R u71 Z740 71),(R u36 Z1725 36),(R (R Z2698 u100 100) u120 120),Z3764⟩,⟨Z947,Z2064,(R u121 Z2939 121),Z3934⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4032 u90 90),(R u36 Z154 36),(R u36 Z154 36)⟩,(R u121 Z1279 121),Z2348,(R u64 Z3280 64)⟩,⟨⟨(R u107 Z529 107),Z4131,(R u107 Z529 107),(R u107 Z529 107)⟩,(R u94 (R Z1552 u90 90) 94),Z2588,Z3569⟩,⟨Z774,(R u36 Z1827 36),(R u56 Z2766 56),Z3829⟩,⟨(R u82 Z998 82),(R (R Z2143 u10 10) u58 58),(R u57 Z3010 57),Z3953⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4051,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1364 u28 28),Z2375,Z3336⟩,⟨⟨(R u74 Z585 74),Z4159,(R u74 Z585 74),(R u74 Z585 74)⟩,Z1584,Z2639,Z3647⟩,⟨Z801,(R u101 (R Z1904 u69 69) 101),(R u56 Z2811 56),Z3875⟩,⟨(R (R Z1097 u18 18) u30 30),(R (R u107 Z2220 107) u123 123),(R Z3104 u128 128),Z3973⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4072,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1429,Z2457,Z3425⟩,⟨Z667,(R u94 Z1633 94),(R u56 Z2658 56),Z3707⟩,⟨(R u82 Z897 82),(R u37 (R u7 Z1962 7) 37),(R u56 Z2882 56),Z3906⟩,⟨Z1177,(R u107 Z2253 107),(R (R Z3183 u30 30) u58 58),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4017 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1231 u120 120),Z2330,(R u64 Z3268 64)⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z4115,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,(R u94 Z1529 94),Z2541,Z3512⟩,⟨(R u71 Z749 71),Z1729,(R u101 Z2729 101),Z3780⟩,⟨Z958,(R u121 Z2096 121),(R u121 Z2943 121),Z3938⟩⟩,⟨⟨⟨Z158,Z4036,Z158,Z158⟩,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2358,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z540,Z4137,Z540,Z540⟩,Z1556,Z2614,Z3575⟩,⟨Z780,(R u36 Z1839 36),Z2770,Z3841⟩,⟨Z1021,(R u74 Z2161 74),Z3052,Z3958⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4056,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1373,(R Z2404 u43 43),Z3372⟩,⟨⟨Z599,Z4166,Z599,Z599⟩,Z1589,(R Z2646 u123 123),Z3654⟩,⟨Z805,(R u37 Z1910 37),Z2832,Z3881⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u36 Z2234 36),(R u57 Z3118 57),Z3978⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4077,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1439,(R Z2485 u128 128),Z3433⟩,⟨(R u94 (R u74 Z690 74) 94),(R Z1657 u128 128),Z2662,Z3713⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u101 (R u71 Z1988 71) 101),(R u57 Z2922 57),Z3910⟩,⟨(R u56 Z1189 56),Z2261,(R u94 Z3203 94),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4021 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1245 57),Z2339,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z499,Z4121,Z499,Z499⟩,(R u94 Z1536 94),(R (R Z2566 u18 18) u58 58),Z3524⟩,⟨Z761,Z1755,Z2753,Z3786⟩,⟨Z970,(R u121 Z2109 121),(R u121 Z2974 121),(R Z3942 u90 90)⟩⟩,⟨⟨⟨Z184,Z4041,Z184,Z184⟩,(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),Z2366,Z3322⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4148,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,Z1560,Z2619,Z3593⟩,⟨Z790,(R u36 Z1844 36),Z2788,Z3858⟩,⟨Z1032,(R u107 Z2200 107),Z3093,(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4062,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1390 u123 123),(R u107 Z2414 107),Z3385⟩,⟨(R Z621 u5 5),Z1597,(R u36 Z2650 36),Z3661⟩,⟨(R u82 (R u65 Z840 65) 82),(R u101 Z1932 101),(R Z2855 u120 120),Z3896⟩,⟨(R u7 Z1141 7),(R u36 Z2238 36),(R u121 Z3136 121),Z3982⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),Z4090,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R Z1446 u90 90),(R u57 Z2490 57),Z3439⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),(R u56 (R u36 Z2666 36) 56),Z3746⟩,⟨Z919,Z2011,(R u57 Z2926 57),Z3922⟩,⟨(R u56 Z1195 56),Z2276,(R u64 Z3218 64),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u56 Z1201 56),(R u101 Z2307 101),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u74 Z467 74),Z4097,(R u74 Z467 74),(R u74 Z467 74)⟩,(R Z1470 u30 30),(R u121 Z2516 121),Z3469⟩,⟨(R u7 Z725 7),Z1712,Z2688,Z3760⟩,⟨Z940,Z2052,(R u121 Z2932 121),Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4028 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1274 121),Z2345,(R u64 Z3277 64)⟩,⟨⟨(R u107 Z523 107),Z4128,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u94 (R Z1547 u90 90) 94),Z2579,Z3564⟩,⟨Z770,(R Z1791 u43 43),Z2760,Z3825⟩,⟨(R Z995 u28 28),(R (R Z2140 u10 10) u58 58),(R u57 Z3000 57),Z3949⟩⟩,⟨⟨⟨Z267,Z4048,Z267,Z267⟩,Z1361,Z2371,Z3333⟩,⟨⟨(R u74 Z576 74),Z4155,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1579,Z2627,Z3617⟩,⟨Z798,(R u101 Z1898 101),(R Z2803 u120 120),Z3864⟩,⟨(R Z1072 u69 69),(R u107 Z2214 107),(R (R Z3101 u123 123) u128 128),Z3967⟩⟩,⟨⟨⟨Z360,Z4068,Z360,Z360⟩,Z1426,Z2432,Z3401⟩,⟨Z652,Z1606,(R u36 Z2655 36),Z3670⟩,⟨(R u65 Z854 65),(R u101 Z1939 101),(R u64 (R u56 Z2874 56) 64),(R Z3903 u90 90)⟩,⟨(R u71 Z1172 71),(R u36 Z2243 36),(R u121 Z3144 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4014,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1222,(R u101 Z2322 101),(R u64 Z3265 64)⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z4101,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,(R u94 Z1476 94),(R u121 Z2529 121),Z3501⟩,⟨(R u71 Z742 71),(R u36 Z1726 36),(R (R Z2699 u100 100) u120 120),Z3775⟩,⟨Z948,(R u57 Z2070 57),(R u121 Z2940 121),Z3935⟩⟩,⟨⟨⟨Z155,(R Z4033 u90 90),Z155,Z155⟩,(R u121 Z1280 121),Z2349,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨Z531,Z4133,Z531,Z531⟩,Z1553,Z2594,Z3570⟩,⟨Z775,(R u36 Z1828 36),(R u56 Z2767 56),Z3830⟩,⟨(R u82 Z999 82),(R u74 Z2147 74),(R u57 Z3012 57),Z3954⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4052,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1365 u28 28),Z2377,Z3337⟩,⟨⟨(R u74 Z587 74),Z4160,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1585,(R Z2641 u123 123),Z3651⟩,⟨Z802,Z1905,(R u56 Z2813 56),Z3876⟩,⟨(R (R Z1098 u18 18) u30 30),(R (R u107 Z2221 107) u123 123),Z3105,Z3974⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4073,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1430,Z2462,Z3427⟩,⟨(R (R Z675 u10 10) u30 30),(R u94 Z1635 94),(R u56 (R u36 Z2659 36) 56),Z3708⟩,⟨(R u82 Z903 82),(R u37 (R u7 Z1971 7) 37),(R u57 Z2919 57),Z3907⟩,⟨Z1182,(R u107 Z2255 107),(R u94 Z3193 94),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4018 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1234 u120 120),Z2333,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨Z493,Z4118,Z493,Z493⟩,(R u94 Z1530 94),(R Z2562 u58 58),Z3514⟩,⟨(R u71 Z751 71),Z1730,(R u101 Z2740 101),Z3782⟩,⟨Z961,(R u121 Z2100 121),(R u121 Z2944 121),Z3939⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4037,(R u36 Z159 36),(R u36 Z159 36)⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2359,Z3318⟩,⟨⟨Z546,Z4138,Z546,Z546⟩,Z1557,Z2615,Z3577⟩,⟨Z782,(R u36 Z1841 36),Z2771,Z3853⟩,⟨Z1023,Z2164,(R u64 Z3057 64),Z3959⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4058,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1378,(R Z2408 u43 43),Z3375⟩,⟨⟨Z602,Z4167,Z602,Z602⟩,Z1592,Z2647,Z3656⟩,⟨Z811,(R u37 Z1912 37),Z2843,Z3882⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2235,(R u57 Z3123 57),Z3979⟩⟩,⟨⟨⟨(R Z410 u10 10),Z4078,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1440,(R Z2486 u128 128),Z3434⟩,⟨(R u94 (R u74 Z697 74) 94),(R u37 (R u1 Z1666 1) 37),(R u36 Z2663 36),Z3715⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57),Z3914⟩,⟨(R u56 Z1191 56),Z2262,(R u94 Z3204 94),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4023 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1248 57),Z2340,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z505,Z4122,Z505,Z505⟩,(R u94 Z1540 94),(R (R Z2567 u18 18) u58 58),Z3528⟩,⟨Z762,(R (R Z1760 u66 66) u100 100),(R u56 Z2754 56),Z3789⟩,⟨Z977,Z2117,(R u121 Z2975 121),Z3943⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4043,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1341,Z2367,Z3324⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4150,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,Z1564,Z2620,Z3610⟩,⟨Z791,(R u37 (R Z1888 u5 5) 37),Z2796,Z3859⟩,⟨Z1038,(R u107 Z2201 107),Z3094,Z3963⟩⟩,⟨⟨⟨Z334,Z4063,Z334,Z334⟩,(R Z1391 u123 123),(R u107 Z2415 107),Z3386⟩,⟨Z629,Z1598,Z2651,Z3663⟩,⟨(R u82 (R u65 Z843 65) 82),(R u101 Z1933 101),(R Z2856 u120 120),Z3898⟩,⟨(R u7 Z1143 7),Z2239,(R u121 Z3137 121),Z3983⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),Z4091,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1447,(R u57 Z2493 57),Z3443⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1692 65) 101),(R u36 Z2667 36),Z3753⟩,⟨Z922,(R u36 Z2022 36),(R u57 Z2927 57),Z3925⟩,⟨(R u56 Z1197 56),(R u37 Z2278 37),Z3237,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1210,(R u101 Z2310 101),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u74 Z470 74),Z4098,(R u74 Z470 74),(R u74 Z470 74)⟩,(R Z1472 u30 30),(R u121 Z2519 121),Z3477⟩,⟨(R u71 Z736 71),(R u36 Z1723 36),(R (R Z2694 u100 100) u120 120),Z3762⟩,⟨Z943,(R (R Z2058 u100 100) u120 120),(R u121 Z2933 121),Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4029 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1276 121),Z2346,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z525,Z4129,Z525,Z525⟩,(R u94 (R Z1549 u90 90) 94),(R u82 Z2580 82),Z3566⟩,⟨Z771,(R Z1814 u100 100),(R u56 Z2764 56),Z3827⟩,⟨(R (R Z996 u18 18) u28 28),(R (R Z2141 u10 10) u58 58),(R u57 Z3001 57),Z3950⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4049,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1362 u28 28),Z2372,Z3334⟩,⟨⟨Z578,Z4156,Z578,Z578⟩,Z1580,Z2630,Z3618⟩,⟨Z799,(R u101 Z1899 101),Z2806,Z3866⟩,⟨Z1076,(R (R u107 Z2217 107) u123 123),(R Z3102 u123 123),Z3970⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4069,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1427,Z2435,Z3408⟩,⟨Z654,(R u64 Z1616 64),Z2656,Z3675⟩,⟨(R u82 Z891 82),(R u101 Z1940 101),(R u64 (R u56 Z2877 56) 64),(R Z3904 u90 90)⟩,⟨(R u71 Z1174 71),(R u107 Z2250 107),(R u121 Z3150 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4015,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1225,Z2325,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨(R (R u74 Z489 74) u90 90),Z4102,(R (R u74 Z489 74) u90 90),(R (R u74 Z489 74) u90 90)⟩,Z1499,(R u121 Z2532 121),Z3508⟩,⟨(R u71 Z745 71),(R u36 Z1727 36),Z2700,Z3776⟩,⟨Z950,(R u57 Z2074 57),(R u121 Z2941 121),Z3936⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4034,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1282 u90 90),Z2353,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R u107 Z535 107),Z4134,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1554,Z2611,Z3572⟩,⟨Z776,(R u36 Z1833 36),(R u56 Z2768 56),Z3832⟩,⟨(R u82 Z1000 82),(R u74 Z2150 74),(R u57 Z3014 57),Z3955⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4054,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1366 u28 28),Z2380,Z3339⟩,⟨⟨(R u74 Z588 74),Z4161,(R u74 Z588 74),(R u74 Z588 74)⟩,Z1586,(R Z2642 u123 123),Z3652⟩,⟨Z803,(R u37 Z1906 37),Z2817,Z3877⟩,⟨(R (R Z1102 u18 18) u30 30),(R (R u107 Z2222 107) u123 123),(R u57 Z3106 57),Z3975⟩⟩,⟨⟨⟨Z386,Z4074,Z386,Z386⟩,Z1437,(R Z2482 u128 128),Z3430⟩,⟨(R (R Z678 u10 10) u30 30),Z1638,(R u56 Z2660 56),Z3710⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u37 (R u7 Z1973 7) 37),(R u57 Z2920 57),Z3908⟩,⟨Z1184,(R u107 Z2256 107),(R u94 Z3194 94),Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),(R Z4019 u90 90),(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,(R u57 Z1239 57),Z2335,(R u64 Z3270 64)⟩,⟨⟨Z494,Z4119,Z494,Z494⟩,(R u94 Z1534 94),(R (R Z2563 u18 18) u58 58),Z3515⟩,⟨Z758,Z1731,(R u101 Z2742 101),Z3783⟩,⟨Z964,(R u121 (R u107 Z2102 107) 121),(R (R u121 Z2945 121) u123 123),Z3940⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4039,(R u36 Z160 36),(R u36 Z160 36)⟩,(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),Z2361,Z3319⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4139,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1558,Z2616,Z3579⟩,⟨Z787,(R u36 Z1842 36),Z2772,Z3854⟩,⟨Z1025,(R u107 Z2197 107),(R u64 Z3058 64),Z3960⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4059,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1388,(R u107 Z2409 107),Z3382⟩,⟨Z605,Z1594,(R u56 Z2648 56),Z3658⟩,⟨(R u1 Z823 1),(R u37 Z1913 37),Z2847,Z3883⟩,⟨Z1129,Z2236,(R u57 Z3124 57),Z3980⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z4086,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R Z1441 u90 90),(R Z2487 u128 128),Z3436⟩,⟨Z705,(R u37 (R u1 Z1672 1) 37),(R u56 (R u36 Z2664 36) 56),Z3733⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57),Z3918⟩,⟨Z1193,Z2265,(R Z3205 u128 128),(R Z3999 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4024 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1251 57),Z2341,(R u64 Z3274 64)⟩,⟨⟨(R Z515 u43 43),Z4123,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u94 Z1541 94),Z2568,Z3530⟩,⟨Z764,(R (R Z1761 u66 66) u100 100),(R u56 Z2755 56),Z3792⟩,⟨(R (R Z992 u18 18) u28 28),Z2119,(R u121 Z2977 121),Z3944⟩⟩,⟨⟨⟨Z261,Z4044,Z261,Z261⟩,Z1358,Z2368,Z3325⟩,⟨⟨(R u74 Z573 74),Z4151,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1565,Z2621,Z3613⟩,⟨Z794,(R u101 Z1890 101),Z2797,Z3861⟩,⟨(R Z1046 u5 5),(R u107 Z2203 107),Z3098,Z3964⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4064,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1392 u123 123),Z2418,Z3390⟩,⟨Z632,Z1600,(R u56 Z2652 56),Z3665⟩,⟨(R u82 (R u65 Z845 65) 82),(R u101 Z1934 101),(R u56 Z2863 56),Z3899⟩,⟨(R u71 Z1165 71),(R u36 Z2240 36),(R u121 Z3138 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4092,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1461,(R u57 Z2497 57),Z3446⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1698 65) 101),Z2675,Z3754⟩,⟨Z926,(R u56 (R u36 Z2023 36) 56),(R u57 Z2928 57),Z3926⟩,⟨(R u56 Z1198 56),(R u37 Z2285 37),Z3252,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1213,(R u101 Z2316 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u74 Z473 74),Z4099,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u94 Z1474 94),(R u121 Z2523 121),Z3483⟩,⟨(R u71 Z739 71),(R u36 Z1724 36),(R (R Z2696 u100 100) u120 120),Z3763⟩,⟨Z945,(R (R Z2060 u100 100) u120 120),(R u121 Z2934 121),Z3933⟩⟩,⟨⟨⟨Z141,(R Z4031 u90 90),Z141,Z141⟩,(R u121 Z1277 121),Z2347,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨(R u107 Z526 107),Z4130,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u94 (R Z1551 u90 90) 94),(R u82 Z2583 82),Z3568⟩,⟨Z772,(R u36 Z1822 36),(R u56 Z2765 56),Z3828⟩,⟨(R u82 Z997 82),(R (R Z2142 u10 10) u58 58),(R u57 Z3003 57),Z3951⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4050,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1363 u28 28),Z2374,Z3335⟩,⟨⟨(R u74 Z584 74),Z4157,(R u74 Z584 74),(R u74 Z584 74)⟩,Z1583,Z2632,Z3620⟩,⟨Z800,(R u101 Z1901 101),(R u56 Z2807 56),Z3868⟩,⟨Z1080,(R (R u107 Z2219 107) u123 123),(R (R Z3103 u123 123) u128 128),Z3971⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4070,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1428,(R u64 Z2451 64),Z3424⟩,⟨Z656,(R (R Z1627 u28 28) u30 30),(R u36 Z2657 36),Z3679⟩,⟨(R u82 Z894 82),Z1957,(R u64 (R u56 Z2879 56) 64),Z3905⟩,⟨(R u71 Z1175 71),(R u107 Z2252 107),Z3158,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4016,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1230 u120 120),Z2329,(R u64 Z3267 64)⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z4114,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,(R u94 Z1528 94),Z2537,Z3509⟩,⟨(R u71 Z748 71),(R u36 Z1728 36),Z2722,Z3778⟩,⟨Z952,(R u121 (R u107 Z2093 107) 121),(R u121 Z2942 121),Z3937⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4035,(R u36 Z157 36),(R u36 Z157 36)⟩,(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30),Z2356,(R u64 Z3283 64)⟩,⟨⟨(R u107 Z538 107),Z4135,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1555,Z2613,Z3574⟩,⟨Z777,(R u36 Z1834 36),(R u56 Z2769 56),Z3833⟩,⟨(R u82 Z1011 82),(R u74 Z2158 74),(R Z3024 u43 43),Z3957⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4055,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1370,Z2382,Z3341⟩,⟨⟨Z597,Z4165,Z597,Z597⟩,Z1588,(R Z2644 u123 123),Z3653⟩,⟨Z804,(R u37 Z1908 37),Z2824,Z3880⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2223,(R u57 Z3112 57),Z3977⟩⟩,⟨⟨⟨Z387,Z4076,Z387,Z387⟩,Z1438,(R Z2484 u128 128),Z3432⟩,⟨(R u94 (R u74 Z684 74) 94),(R u94 Z1644 94),(R u36 Z2661 36),Z3712⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u37 (R u7 Z1974 7) 37),(R u57 Z2921 57),Z3909⟩,⟨(R u56 Z1186 56),(R u107 Z2259 107),(R u94 Z3202 94),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4020 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1242 57),Z2336,(R u64 Z3271 64)⟩,⟨⟨Z496,Z4120,Z496,Z496⟩,(R u94 Z1535 94),(R (R Z2565 u18 18) u58 58),Z3519⟩,⟨Z759,Z1732,Z2748,Z3784⟩,⟨Z966,(R u121 (R u107 Z2106 107) 121),(R u121 Z2973 121),Z3941⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4040,(R u36 Z161 36),(R u36 Z161 36)⟩,(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),Z2365,Z3321⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4147,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,Z1559,Z2618,Z3589⟩,⟨Z788,(R u36 Z1843 36),Z2784,Z3855⟩,⟨Z1028,(R u107 Z2198 107),(R (R Z3076 u28 28) u58 58),Z3961⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4060,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1389 u123 123),Z2411,Z3384⟩,⟨Z609,Z1595,Z2649,Z3660⟩,⟨(R Z833 u18 18),Z1931,Z2850,Z3886⟩,⟨(R u7 Z1135 7),(R u36 Z2237 36),(R u121 Z3132 121),(R Z3981 u90 90)⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),Z4089,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R Z1444 u90 90),Z2488,Z3437⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1677 1) 37),(R u56 Z2665 56),Z3745⟩,⟨Z918,(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57),Z3920⟩,⟨Z1194,Z2268,Z3211,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4025 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1253 57),Z2342,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R Z519 u43 43),Z4126,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u94 Z1542 94),Z2570,Z3531⟩,⟨Z765,(R (R Z1762 u66 66) u100 100),(R u56 Z2757 56),Z3805⟩,⟨(R Z993 u18 18),Z2122,(R u121 Z2978 121),Z3945⟩⟩,⟨⟨⟨Z264,Z4045,Z264,Z264⟩,Z1359,Z2369,Z3328⟩,⟨⟨(R u74 Z574 74),Z4152,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1566,Z2623,Z3615⟩,⟨Z796,(R u101 Z1891 101),Z2799,Z3862⟩,⟨(R Z1049 u5 5),(R u107 Z2205 107),(R (R Z3099 u123 123) u128 128),Z3965⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4065,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1393 u123 123),(R u107 Z2420 107),Z3394⟩,⟨(R Z646 u69 69),Z1603,(R u56 (R u36 Z2653 36) 56),Z3666⟩,⟨(R u82 (R u65 Z847 65) 82),(R u101 Z1936 101),(R u64 (R u56 Z2868 56) 64),Z3900⟩,⟨(R u71 Z1167 71),(R u36 Z2241 36),(R u121 Z3142 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z427 65),Z4093,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1468 u30 30),(R u57 Z2499 57),Z3449⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1703 65) 101),Z2677,Z3756⟩,⟨Z932,(R u56 (R u36 Z2028 36) 56),(R (R u57 Z2929 57) u58 58),Z3927⟩,⟨Z1199,Z2299,Z3253,Z4006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486501 ok2486501)
