import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2479641 : Store4 := (node (node (node (node (node (lf 1204357) (lf 132503030849709) (lf 59380608049188) (lf 123157382692916)) (node (lf 1243039678521868309) (lf 106115557138589) (lf 139104396091597) (lf 1243039678521868309)) (node (lf 4228128799) (lf 114912455614661) (lf 8523849851) (lf 4228128799)) (node (lf 6912598055) (lf 9076798001593970114710) (lf 3326223) (lf 6912598055))) (node (node (lf 9731907717) (lf 483379) (lf 131407143526599) (lf 1572928)) (node (lf 7822230218758660702340) (lf 4362592287) (lf 132507192090855) (lf 7822230218758660702340)) (node (lf 35736342749209) (lf 15906513101) (lf 8389607532) (lf 35736342749209)) (node (lf 102815948431523) (lf 16846119067) (lf 3277151) (lf 102815948431523))) (node (node (lf 774704907479523460) (lf 4161159206) (lf 62129454227529) (lf 2080894)) (node (lf 88520954929301) (lf 35738289045536) (lf 508967238281003088) (lf 88520954929301)) (node (lf 106113677893785) (lf 1008921229187940496) (lf 141304358887615) (lf 106113677893785)) (node (lf 130303739125901) (lf 140202833862815) (lf 109961363914776) (lf 130303739125901))) (node (node (lf 14026940557) (lf 7010609527555859234970) (lf 15772442795) (lf 139653010145376)) (node (lf 981886983952621714) (lf 125907571875973) (lf 999474) (lf 981886983952621714)) (node (lf 160535408902181) (lf 118761551708356) (lf 141304224686273) (lf 160535408902181)) (node (lf 16040468655) (lf 123710025113761) (lf 102266124582956) (lf 16040468655)))) (node (node (node (lf 9463472261) (lf 12953460909) (lf 130307766132933) (lf 138550545711156)) (node (lf 117108525670547) (lf 139101174472861) (lf 139104127590573) (lf 117108525670547)) (node (lf 10805829787) (lf 119311039013061) (lf 17114833147) (lf 10805829787)) (node (lf 15503581351) (lf 123709622509769) (lf 3277079) (lf 15503581351))) (node (node (lf 900803498022609028) (lf 12550824099) (lf 8781695141208057757862) (lf 125357211287616)) (node (lf 5838675991) (lf 69823216705583) (lf 132507192058031) (lf 5838675991)) (node (lf 35736342732817) (lf 1062963875027648652) (lf 139105067180221) (lf 35736342732817)) (node (lf 129204361715875) (lf 68725987057693) (lf 3309935) (lf 129204361715875))) (node (node (lf 1302673) (lf 1581237) (lf 128108608659657) (lf 131954818023496)) (node (lf 14563877001) (lf 4362469408) (lf 141303419363565) (lf 14563877001)) (node (lf 123708011454621) (lf 14698586323) (lf 9445881521099734106302) (lf 123708011454621)) (node (lf 6936768500368374268044) (lf 1008928926708973726) (lf 131951596797976) (lf 6936768500368374268044))) (node (node (lf 7674638256168252833928) (lf 9224218816401005428890) (lf 62129722662957) (lf 139653278580836)) (node (lf 414348759850500116) (lf 125908377182341) (lf 2023603) (lf 414348759850500116)) (node (lf 99517413499043) (lf 118761551593620) (lf 1157563658807279808) (lf 99517413499043)) (node (lf 12819226791) (lf 1153045214564909216) (lf 123156845821996) (lf 12819226791)))) (node (node (node (lf 11074117765) (lf 132503030833297) (lf 1062977070778040484) (lf 109963645616186)) (node (lf 117108257235077) (lf 139100905906333) (lf 8855504637150434525356) (lf 117108257235077)) (node (lf 10671579287) (lf 8560262138234951729288) (lf 17114816747) (lf 10671579287)) (node (lf 1450149) (lf 123709622493337) (lf 3260709) (lf 1450149))) (node (node (lf 86321394720901) (lf 29140480991253) (lf 1908841) (lf 1638472)) (node (lf 118208171548823) (lf 140200686117039) (lf 140203773452463) (lf 118208171548823)) (node (lf 53330676293649) (lf 62127843385361) (lf 140754468946108) (lf 53330676293649)) (node (lf 1053937981860438178) (lf 69825498701911) (lf 3195259) (lf 1053937981860438178))) (node (node (lf 3288473609) (lf 549473243359494186) (lf 15638257865) (lf 131955623329876)) (node (lf 155035032076315) (lf 12953559201) (lf 132507057660081) (lf 155035032076315)) (node (lf 7084274890716363292816) (lf 14698569875) (lf 9408965512754617893054) (lf 7084274890716363292816)) (node (lf 8707709976289488437388) (lf 1843297) (lf 102265050841116) (lf 8707709976289488437388))) (node (node (lf 10403111059) (lf 106115557187741) (lf 139104396091627) (lf 139654889193596)) (node (lf 6936696433977169445004) (lf 1026937276964839556) (lf 1859795) (lf 6936696433977169445004)) (node (lf 15369347237) (lf 712726) (lf 3326217) (lf 15369347237)) (node (lf 35737416622125) (lf 15772459235) (lf 138550008840236) (lf 35737416622125)))) (node (node (node (lf 13221798021) (lf 132504104607889) (lf 1062977070777794724) (lf 125356808634426)) (node (lf 117110136348821) (lf 35738356244527) (lf 69826572574823) (lf 117110136348821)) (node (lf 14966841503) (lf 1925325) (lf 16846119099) (lf 14966841503)) (node (lf 1044931881714614408) (lf 977398781112287384) (lf 3178801) (lf 1044931881714614408))) (node (node (lf 112711552868493) (lf 3557064724) (lf 7584161895) (lf 1867876)) (node (lf 18143619768341) (lf 864796144299262110) (lf 1144045712696983726) (lf 18143619768341)) (node (lf 123705863954589) (lf 132506252353737) (lf 69827176546398) (lf 123705863954589)) (node (lf 59926672416811) (lf 140202833862875) (lf 98966247473176) (lf 59926672416811))) (node (node (lf 5436219409) (lf 103916399648923) (lf 16175145161) (lf 131955757547606)) (node (lf 120409073885339) (lf 117111747322053) (lf 9445818464107209818288) (lf 120409073885339)) (node (lf 12013854883) (lf 696340) (lf 141304358904033) (lf 12013854883)) (node (lf 7449485359) (lf 53332622835744) (lf 125354795368476) (lf 7449485359))) (node (node (lf 29139004497941) (lf 139100906021045) (lf 139104127639725) (lf 29139004497941)) (node (lf 846763051944411276) (lf 15436792007) (lf 17114783975) (lf 846763051944411276)) (node (lf 99517413499013) (lf 8191327264458147414166) (lf 3211535) (lf 99517413499013)) (node (lf 62125695672337) (lf 15772442787) (lf 1474612) (lf 62125695672337))))) (node (node (node (node (lf 1335429) (lf 12953460911) (lf 6980149284) (lf 125356405981236)) (node (lf 86321931657363) (lf 139101174472885) (lf 139104396091565) (lf 86321931657363)) (node (lf 6375612447) (lf 119310502125765) (lf 8389615675) (lf 6375612447)) (node (lf 161635054764071) (lf 123709622509781) (lf 3195157) (lf 161635054764071))) (node (node (lf 10268778629) (lf 12550840499) (lf 135805726941383) (lf 109964048269376)) (node (lf 7822230220957683957892) (lf 8523358271) (lf 140203907735787) (lf 7822230220957683957892)) (node (lf 53330676293663) (lf 15906480325) (lf 8389607516) (lf 53330676293663)) (node (lf 129204227498147) (lf 1126021967331868826) (lf 3318163) (lf 129204227498147))) (node (node (lf 918820095555379332) (lf 4161159190) (lf 7047258185) (lf 116561655005256)) (node (lf 10805780629) (lf 4362584112) (lf 508967238281003056) (lf 10805780629)) (node (lf 123705863938201) (lf 1080978823225868432) (lf 141304358756543) (lf 123705863938201)) (node (lf 103915728511117) (lf 140202699612375) (lf 116558433779736) (lf 103915728511117))) (node (node (lf 14026940553) (lf 9224227824150620029098) (lf 9224444023324234498218) (lf 126459138850916)) (node (lf 1286173) (lf 125908377247941) (lf 2056439) (lf 1286173)) (node (lf 11611185315) (lf 118761551708308) (lf 141304224555201) (lf 11611185315)) (node (lf 11745452199) (lf 141302345441441) (lf 1409068) (lf 11745452199)))) (node (node (node (lf 10000343173) (lf 11879686289) (lf 130307766132901) (lf 139650057355316)) (node (lf 117110136283283) (lf 103915996946589) (lf 130307497500845) (lf 117110136283283)) (node (lf 10805829783) (lf 8560262142083443769540) (lf 16980599019) (lf 10805829783)) (node (lf 126455515504802) (lf 123709622509721) (lf 3277083) (lf 126455515504802))) (node (node (lf 1155085) (lf 12550824083) (lf 9076843046387410583718) (lf 131954281152576)) (node (lf 5838725143) (lf 106115691405487) (lf 140203907735727) (lf 5838725143)) (node (lf 53330676293661) (lf 1712209) (lf 141304224653501) (lf 53330676293661)) (node (lf 129205167055019) (lf 68725718556701) (lf 3342703) (lf 129205167055019))) (node (node (lf 1433745) (lf 1482905) (lf 15638257893) (lf 138551887888456)) (node (lf 7969714099905612644488) (lf 12953575613) (lf 132507192107217) (lf 7969714099905612644488)) (node (lf 123705863905425) (lf 14295916691) (lf 9445881521099733975230) (lf 123705863905425)) (node (lf 8707709976289488486564) (lf 1144037465621479582) (lf 138548666662936) (lf 8707709976289488486564))) (node (node (lf 10134659219) (lf 9224227823600260169882) (lf 68727060930605) (lf 131956831289446)) (node (lf 103914654638235) (lf 954875284611965060) (lf 2056419) (lf 103914654638235)) (node (lf 125906229436579) (lf 1761367) (lf 3350935) (lf 125906229436579)) (node (lf 16040583343) (lf 1153045214564843680) (lf 125355869110316) (lf 16040583343)))) (node (node (node (lf 13221601413) (lf 12953460881) (lf 8707908163813707907236) (lf 116560715481146)) (node (lf 117110136316053) (lf 7084401006900703232156) (lf 9298240007368015970476) (lf 117110136316053)) (node (lf 12819095707) (lf 8560262142083443769480) (lf 17114816731) (lf 12819095707)) (node (lf 1908901) (lf 119311307448473) (lf 3309861) (lf 1908901))) (node (node (lf 95117487743109) (lf 3557179428) (lf 62129454243941) (lf 1736788)) (node (lf 86871620378770) (lf 140200686117023) (lf 1080995317913796782) (lf 86871620378770)) (node (lf 87046200935750735069642768) (lf 132505178579145) (lf 139105000063164) (lf 87046200935750735069642768)) (node (lf 1053944579064430763) (lf 1576329145255452702) (lf 3219847) (lf 1053944579064430763))) (node (node (lf 5435957257) (lf 549473243359494170) (lf 132506789388489) (lf 138552693194836)) (node (lf 102815008792731) (lf 17248559265) (lf 9445818464107210014928) (lf 102815008792731)) (node (lf 8265006124671624741008) (lf 1744981) (lf 141304359002353) (lf 8265006124671624741008)) (node (lf 3288719403) (lf 53332690051105) (lf 105563585773596) (lf 3288719403))) (node (node (lf 12013756563) (lf 139101174472891) (lf 132507057873069) (lf 12013756563)) (node (lf 720662262378037388) (lf 127008023060679) (lf 1859763) (lf 720662262378037388)) (node (lf 12148056197) (lf 6308945942) (lf 3178765) (lf 12148056197)) (node (lf 62126769446959) (lf 15369789603) (lf 139649520484396) (lf 62126769446959)))) (node (node (node (lf 7231862348606289805445) (lf 1466419) (lf 1892455) (lf 131953878499386)) (node (lf 117110136283269) (lf 35738356244511) (lf 62129856897071) (lf 117110136283269)) (node (lf 1318945) (lf 1925339) (lf 2072701) (lf 1318945)) (node (lf 1400875) (lf 1008925627905540248) (lf 3260721) (lf 1400875))) (node (node (lf 95118293049477) (lf 12685058227) (lf 62129454243913) (lf 1884262)) (node (lf 17593863946260) (lf 1144019871287591070) (lf 1974385) (lf 17593863946260)) (node (lf 123705863954585) (lf 123709085524113) (lf 69827176546366) (lf 123705863954585)) (node (lf 59926672416805) (lf 123710025195679) (lf 102264782405656) (lf 59926672416805))) (node (node (lf 9731940489) (lf 105015911276699) (lf 16040960235) (lf 138552827412566)) (node (lf 120409073868947) (lf 125907840344261) (lf 9445818464106941382832) (lf 120409073868947)) (node (lf 8338730055520019054755) (lf 6174711828) (lf 141304358904001) (lf 8338730055520019054755)) (node (lf 7449468967) (lf 53332488618016) (lf 138548935098396) (lf 7449468967))) (node (node (lf 46731190542357) (lf 103916399599773) (lf 139104396091621) (lf 46731190542357)) (node (lf 846764701413179532) (lf 1646665) (lf 17114783959) (lf 846764701413179532)) (node (lf 125906229502117) (lf 9076798002144061571222) (lf 3244303) (lf 125906229502117)) (node (lf 62126769446929) (lf 1876069) (lf 109963242962996) (lf 62126769446929))))) (node (node (node (node (lf 1335443) (lf 16174686383) (lf 59380608049188) (lf 126455917625396)) (node (lf 117108257235091) (lf 106115557073053) (lf 132507057627309) (lf 117108257235091)) (node (lf 6375596055) (lf 119311039013063) (lf 8523833403) (lf 6375596055)) (node (lf 11745419427) (lf 119311441764553) (lf 3227925) (lf 11745419427))) (node (node (lf 13490069641) (lf 12148170915) (lf 9076870068535266394310) (lf 116561118134336)) (node (lf 1237015) (lf 4228341791) (lf 132507192090799) (lf 1237015)) (node (lf 35736342732825) (lf 13758931085) (lf 8389492828) (lf 35736342732825)) (node (lf 129205167038635) (lf 68725987057749) (lf 3342687) (lf 129205167038635))) (node (node (lf 918828891648401540) (lf 3355754518) (lf 7584161865) (lf 117661166649416)) (node (lf 10268876937) (lf 4362584096) (lf 508967238012370992) (lf 10268876937)) (node (lf 106113677893777) (lf 1080987069898653840) (lf 140203773386943) (lf 106113677893777)) (node (lf 130303739076749) (lf 122610245099679) (lf 117657945423896) (lf 130303739076749))) (node (node (lf 11879587985) (lf 9224227824150620029082) (lf 1941613) (lf 131956697071716)) (node (lf 18143888236565) (lf 117111747289221) (lf 2023651) (lf 18143888236565)) (node (lf 12148056227) (lf 972894631594852500) (lf 141303419248833) (lf 12148056227)) (node (lf 12819226795) (lf 1153045214564909264) (lf 109962706092076) (lf 12819226795)))) (node (node (node (lf 13221568645) (lf 16174686381) (lf 130307497435301) (lf 105565599039546)) (node (lf 86321931657349) (lf 139100905971885) (lf 139104127393965) (lf 86321931657349)) (node (lf 12819112095) (lf 7969930299079227113608) (lf 16980599003) (lf 12819112095)) (node (lf 1450151) (lf 119311441666201) (lf 3178785) (lf 1450151))) (node (node (lf 147336437301261) (lf 837768498751226002) (lf 9076870068535266164902) (lf 138551351017536)) (node (lf 1252047977422454807) (lf 106115691405471) (lf 140203773485287) (lf 1252047977422454807)) (node (lf 35736342700049) (lf 62128917192777) (lf 140754468946156) (lf 35736342700049)) (node (lf 129205167022243) (lf 1567320846489067548) (lf 3252619) (lf 129205167022243))) (node (node (lf 1433759) (lf 1581209) (lf 132506789404873) (lf 117661971955796)) (node (lf 1269787) (lf 12953575585) (lf 141303419363561) (lf 1269787)) (node (lf 123708011454617) (lf 14698602707) (lf 9445881521099197104318) (lf 123708011454617)) (node (lf 8707655931444491223180) (lf 1144037465621446814) (lf 94568469331996) (lf 8707655931444491223180))) (node (node (lf 10403094675) (lf 106115557187765) (lf 68726792429613) (lf 138554572243056)) (node (lf 103914654638229) (lf 1026932878649892996) (lf 2056403) (lf 103914654638229)) (node (lf 12148121765) (lf 770135) (lf 3227913) (lf 12148121765)) (node (lf 8781505959783715651750) (lf 1153045214162190496) (lf 126455380754476) (lf 8781505959783715651750)))) (node (node (node (lf 11074183301) (lf 16174817457) (lf 1044961022799544484) (lf 117660227125306)) (node (lf 99516339626117) (lf 1564735) (lf 9298240007367613317292) (lf 99516339626117)) (node (lf 14966579355) (lf 8560262142083443753096) (lf 17114816699) (lf 14966579355)) (node (lf 1908913) (lf 123709622395033) (lf 3227943) (lf 1908913))) (node (node (lf 95118293082253) (lf 3557179412) (lf 7047274597) (lf 1753174)) (node (lf 117658348617879) (lf 140200551866543) (lf 1144046262788374702) (lf 117658348617879)) (node (lf 88521357631641) (lf 132506252353741) (lf 140754468831420) (lf 88521357631641)) (node (lf 1053944579064422562) (lf 1576329145188270110) (lf 3342715) (lf 1053944579064422562))) (node (node (lf 3288604689) (lf 105016045559987) (lf 16175145189) (lf 123159664394326)) (node (lf 102814874558611) (lf 141300197630113) (lf 9445818464107210014896) (lf 102814874558611)) (node (lf 12013838499) (lf 753749) (lf 141304359002337) (lf 12013838499)) (node (lf 3288719399) (lf 53332555735073) (lf 1277980) (lf 3288719399))) (node (node (lf 7748434236364146507923) (lf 103916399665325) (lf 139104127639781) (lf 7748434236364146507923)) (node (lf 846764701413228692) (lf 14362935495) (lf 1728691) (lf 846764701413228692)) (node (lf 15369412773) (lf 122609976533143) (lf 3195149) (lf 15369412773)) (node (lf 35737416605713) (lf 15772475619) (lf 102266661453876) (lf 35737416605713)))) (node (node (node (lf 1122313) (lf 434227) (lf 7382827111) (lf 138550948364346)) (node (lf 6641530511650192507012) (lf 69823350956091) (lf 69826572574767) (lf 6641530511650192507012)) (node (lf 18144022470681) (lf 15705260236) (lf 68727732019293) (lf 18144022470681)) (node (lf 163830319906859) (lf 14967070875) (lf 3350935) (lf 163830319906859))) (node (node (lf 112710479093893) (lf 846776247694688404) (lf 7047274569) (lf 1966192)) (node (lf 17593863946248) (lf 1581121) (lf 62129856946257) (lf 17593863946248)) (node (lf 123708011454623) (lf 132505178546321) (lf 69827176415294) (lf 123708011454623)) (node (lf 486415151055323148) (lf 140202833862871) (lf 105563317338136) (lf 486415151055323148))) (node (node (lf 10805715085) (lf 105015911211163) (lf 15906726059) (lf 131956428636256)) (node (lf 837756402579759250) (lf 125908377215173) (lf 9445818463007429755056) (lf 837756402579759250)) (node (lf 1351717) (lf 119311307530437) (lf 141304358772929) (lf 1351717)) (node (lf 11879702699) (lf 141302345490649) (lf 139648446742556) (lf 11879702699))) (node (node (lf 46732801155093) (lf 139100906021037) (lf 132507057823949) (lf 46732801155093)) (node (lf 2214846491) (lf 6979977289) (lf 16577781975) (lf 2214846491)) (node (lf 125906229436549) (lf 9076770979996205891734) (lf 3260687) (lf 125906229436549)) (node (lf 11216124826914795126800) (lf 59930430971941) (lf 116560312827956) (lf 11216124826914795126800))))) (node (node (node (node (lf 10872832132) (lf 132504104607919) (lf 130307497681093) (lf 131953475846196)) (node (lf 99516339626131) (lf 139101174472877) (lf 139104127590605) (lf 99516339626131)) (node (lf 6375858207) (lf 128107668906183) (lf 1702429936701104186) (lf 6375858207)) (node (lf 15503515811) (lf 119311441764505) (lf 3227927) (lf 15503515811))) (node (node (lf 13490135177) (lf 12148170899) (lf 9076870068535266394278) (lf 117660629778496)) (node (lf 2080579607) (lf 8523341883) (lf 140203907735783) (lf 2080579607)) (node (lf 53328528777241) (lf 15906480269) (lf 141304224768237) (lf 53328528777241)) (node (lf 102816082649251) (lf 53332555767837) (lf 3285391) (lf 102816082649251))) (node (node (lf 148437157003280) (lf 4161060886) (lf 132506789404901) (lf 125357748158536)) (node (lf 14563942553) (lf 35738289045536) (lf 508966138500743216) (lf 14563942553)) (node (lf 123705863938193) (lf 14430150867) (lf 9445881521099734106334) (lf 123705863938193)) (node (lf 130304812884109) (lf 140202699579551) (lf 125354526933016) (lf 130304812884109))) (node (node (lf 14027071633) (lf 9224227824150619963546) (lf 68727060930661) (lf 138553766936676)) (node (lf 144131132739452940) (lf 125907840311429) (lf 2023635) (lf 144131132739452940)) (node (lf 15369281699) (lf 117112082825364) (lf 1157564758318907584) (lf 15369281699)) (node (lf 16040452267) (lf 1013431976446263456) (lf 117659287601196) (lf 16040452267)))) (node (node (node (lf 10000375941) (lf 132504104607917) (lf 1062977070778040516) (lf 1523770)) (node (lf 117108525703317) (lf 139100905971869) (lf 9298240007368016167084) (lf 117108525703317)) (node (lf 14966595743) (lf 8560226109437932765320) (lf 16980598971) (lf 14966595743)) (node (lf 1368201) (lf 123709622493385) (lf 3277089) (lf 1368201))) (node (node (lf 147337511043085) (lf 1482805) (lf 9076870067985174806694) (lf 139650862661696)) (node (lf 118207768879251) (lf 140200686117051) (lf 140203773485231) (lf 118207768879251)) (node (lf 53330676293657) (lf 53331750363153) (lf 1153060609606910140) (lf 53330676293657)) (node (lf 837765199746654370) (lf 1826911) (lf 3187075) (lf 837765199746654370))) (node (node (lf 11678236816) (lf 12886376600) (lf 16175145191) (lf 125358553464916)) (node (lf 155033153011739) (lf 141300197744801) (lf 141303419363537) (lf 155033153011739)) (node (lf 123708011454609) (lf 14430134419) (lf 9445881518900173848766) (lf 123708011454609)) (node (lf 8707709974640019669132) (lf 1144036915530088606) (lf 98966515908636) (lf 8707709974640019669132))) (node (node (lf 12013707411) (lf 106115557187757) (lf 132507057873125) (lf 139654083887216)) (node (lf 103914386137229) (lf 1026937276696404100) (lf 2056371) (lf 103914386137229)) (node (lf 11611185285) (lf 6308945942) (lf 3293449) (lf 11611185285)) (node (lf 1450033) (lf 15504023779) (lf 131952938975276) (lf 1450033)))) (node (node (node (lf 13221666949) (lf 16174686353) (lf 1062975421309026468) (lf 123157785346106)) (node (lf 117108525670533) (lf 4362592315) (lf 1957999) (lf 117108525670533)) (node (lf 14966579351) (lf 1794253) (lf 16846250171) (lf 14966579351)) (node (lf 1908873) (lf 1008925627905638552) (lf 3260715) (lf 1908873))) (node (node (lf 112710479126669) (lf 29140413874196) (lf 57731273498697) (lf 1835104)) (node (lf 1253401) (lf 140200551866527) (lf 1144046262788341934) (lf 1253401)) (node (lf 106113677910173) (lf 132505178579089) (lf 2089087) (lf 106113677910173)) (node (lf 1417261) (lf 123710025195735) (lf 85772107743256) (lf 1417261))) (node (node (lf 5436088337) (lf 105016045559963) (lf 15638241481) (lf 125358687682646)) (node (lf 120407060603027) (lf 9445602264933595480224) (lf 8892402629997261095088) (lf 120407060603027)) (node (lf 11476983971) (lf 6174711828) (lf 141304359002305) (lf 11476983971)) (node (lf 4228259887) (lf 53332622934048) (lf 123155772080156) (lf 4228259887))) (node (node (lf 1220629) (lf 103916399665309) (lf 130307900350637) (lf 1220629)) (node (lf 846764701413228684) (lf 15436677319) (lf 1126035161941164210) (lf 846764701413228684)) (node (lf 15369281669) (lf 9076798002144061571270) (lf 3162383) (lf 15369281669)) (node (lf 62126769446957) (lf 15504007331) (lf 105565196386356) (lf 62126769446957)))) (node (node (node (lf 145137145610249) (lf 3959857203) (lf 6980165670) (lf 139650460008506)) (node (lf 7822122132367603810436) (lf 4362592303) (lf 1648386740367253550) (lf 7822122132367603810436)) (node (lf 35736342749213) (lf 14027432133) (lf 68727664902236) (lf 35736342749213)) (node (lf 102816082665643) (lf 14698569883) (lf 3195229) (lf 102816082665643))) (node (node (lf 112711552966797) (lf 4228177943) (lf 7584161893) (lf 2064508)) (node (lf 17593863929864) (lf 35738356162593) (lf 62129856946225) (lf 17593863929864)) (node (lf 88521223381137) (lf 132506252353681) (lf 141304358887647) (lf 88521223381137)) (node (lf 103915728511147) (lf 123710025162911) (lf 1245208) (lf 103915728511147))) (node (node (lf 11879456909) (lf 102816351084699) (lf 16040943787) (lf 138553498501216)) (node (lf 981871590655615122) (lf 117111478853765) (lf 1007667) (lf 981871590655615122)) (node (lf 55528894341157) (lf 119311307415701) (lf 141304224686305) (lf 55528894341157)) (node (lf 12819243183) (lf 123710025179297) (lf 98967589650476) (lf 12819243183))) (node (node (lf 46732801187861) (lf 139100906021021) (lf 132507057823917) (lf 46732801187861)) (node (lf 2214846487) (lf 6979919880) (lf 2056315) (lf 2214846487)) (node (lf 1368103) (lf 9076798002144061472918) (lf 3293455) (lf 1368103)) (node (lf 11879702701) (lf 7248609381) (lf 117659824472116) (lf 11879702701))))))
set_option maxRecDepth 524288 in
private def p2479641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x63c06547cf83421f2418e46d18a320e8a1bcc37906f613f417b45b5864a0d9a2d9c32306cd16c628c859f04c916be27486d08b5b08a413445a789ea0d9a2d1c21d0485139610e8240885310a4272842c8b3f036c0034009871a00222cec50d0f9d08660f582188ae316742b840478b46011a2b7c5a30add16462d385908b2b16b42ca45878b5a161a2c2c5ad0b0915ee2d9857a8b0716cc2cf457f8b66160a2bac5b30ae915de2d785768a0f16d4283457b8b62141a023c57f008d15de2bb80468a8315ec02342198a82116c26484b48013002410c44138896104a3e7c3490745073e23c81ce8f5310d420046e9844a1ba238dc2210e351a860f186a08b6f079c3d4400b8f6a002c37e87570b6d1f0627e82f308490dbe054836e8f030bcc3c046e58b1215f62be804684bb112c372400b80161bf412e821d0dfa1e242dd479f87de1042383c18903d9097634d807d0b7d002e11783530c421bf412e8285045e1e7c005451f8a02147a12ec28504ba0ab228fc3a50a3d1bf612686208d930194364420b84161bf2005c7cf0e0e002a12ec03504ba03ec07b801501aa02823dac3ab0f811c1e13d803f0f69002e13d870701f603dc0e480d901aa1174050831d00160c8403447cf84f6072c3a581d10342069401d8007063a1bbc06a851904c91f361088201009d1f2e0d082628f6b00ec0e086ef04c2098c06c87b48e0f09ec07b870703911f2628b82628f8f082c027459b8a021a7a12ec27b01ee09740e4458f8b36169c2c747c588fe10623e1c51708b611743e1854882b3056427b47c389d2098a3e0c07f0e31163602385770b5e16323dfc15d0d190dfe23f817108310de61bc84e706fd1ef627e82f306fd15f62d3857c84cf08fc1b8426184ce13bc13047bb890a13623dcc29505ad1ede01280688f6b145c18e46ab815e0dea209c17107de104a109c4970d55080e10982028a9f057c2e3454d8a9e138c2a647b388de1ec61f884108f5f0cb426345238a02148a3d6c0a506f51c6638c82348f5702941d7837a8f53117c0d847a782ee10423d2c1a506391e8e0b181a103911e860d0815a8f3f05740b1816f046e001c03b80d501e91e76280853c8f3700d409f80fa8f330754120456d8b5a15b23cbc4e3090214b23cac07f06ad1e4e28187918752148a3c7c45b09b51e36111827504791e2e23285328f1301f411a4787852e1dfa3c2c07904691e0e1a3838506c51e0601383108eff02a4121477d824e0f6a2bcc579008d1dee0fb87748ef30454070477783ba06ca3bac12b05911dce19085348ee305ec11e476f864a105a3b6c44708211dae28486408ed30a5c34c476783760ffa3b2c12505891d8e22084048ec301fc1ad475f852e0b123aec2890a691d6e0fb82c88d1f057c347475980ee03ea3abc07d06b11d5603f869a8ea70a5c1614751864e03ea3a7c21509b91d3610f807704691d2e01f81d08e930b641c283608e8f13ac296474585c210520e7c27d034a073a395c3ef08961caa3a1c46b0cfd1d0603e82388e7f119c290473d86920d9a39dc2830a611ce61f782dd0892105239bc17705d2105239ac47109a51cce25083f508491cc61db834d06ed1cbe15182c28e5b0d241b0472b82ce1042394c205009d1c9e23783f1081d0c3604883648433003c00980cb06ea0c32103c219040e013a392c2f908a20bd2391c5010a411c8622d84b503d6079c131471f8a6a14c423884810df1014e17f805305f91c7609f8135009d1c6e15382428e33137c2914707833e1c1a38bc2dd081d130624c84c08e2b0bcc1c0471387e61042388c17504791c3e15a82b7009d1c362aa870b877a13ec2a54709854e18ba383c0d3009d1c160d082688dff0a5415186ff04c91c0e0478701868e0d8a37fc50f0a2a19c2156c2ab05591bb61328269021a1bb237ec1ff009d1bee28586f98a1a0c7237bc2890a611bd619c839507d91bce15882b3009d1bc60d081ca8ddf08ac11480068ddb079402746eb87de103a374c28d02d208f2373c48908211b961f784148dc711ec20846e188ca14b236fc20d0906137236ec3230a591b6e284852c8db30bcc27e837c8daf140423685208dab140c29146d389ca1042368c4e304c91b3e16e84148d9b06140cc46cb886a100a156c2ad009d1b260ef810d009d080e101804e8d8f120c29746c586920d8a361c4f107e61b0c1b2435b874e0d6a361c085000d1b061a580748b2f162c2d385968d7f085426a46b38d66191a35ec24b0d7709342fb46b9842a136a35bc2a70a790d76278835d08291ad61a3837c8d67115432446b18a1e13da357c3ef0896109a038c11100e202ca356c12505911aae1d785388d530d1c1bd46a782260e8a352c34706ed02f6042834b06c5007600e80bc8b03026411e456b808e15ac2c043d787520f5a351c15f04651a860ab818a8d3f0874270469d84a214840dc82c28d37087c11a4699825e0b1234bc35109ed1a5609582c48d2701fc344469182be1002347c21f04651a3610e82328d1707bc0cc4689843a08d211bc21d046d1a1e23d852c8d0b012402582b88d0709342e0468188ca1482031c063033119fe28185208cfb083426a4599808e07f42bb85af0b3119ee0a38139009d05ce0b28173000d19e605483708cef0b741b046638cee198c21c86648cef10fc21a866a8ceb0a5c339c1f70585) (ReplayFast.packedGroup 6 0x19f6227867c8dcf05c4373492f870e1c0a484c29f121124b613e852e925702dc1274725885e1c94213430386c60c0c1b349298aa614c2324c9290cca110c3244929888a10fc323492792421052492c27f04c91d261a3874892470d3c27b492185c60c7248fc5570ded24761f984f692370b8c2458418923315542ac866c922f01ac04e491585be0da2489c291100d24462a98686921f120419984d2921b0ebc430490b8456001a1dac6790769240e1a38902921307cc161490786c2005c1b1483b86c20d8c36e883a920b1e2c1ff4903870a19da480c34d0da123fe16e836891fb0a7416248fb85461a6247cc12f0eb523de13e8532902307ec408485f8262217a47ac01905d923ce281873e8017082400548f1807603e2477c46b0a4123b601d808d01f523ae148853291d30d2c00348e782ea1b8a472c16d0f19238e151869491c304c42b548df874a0d522d4c16f0b51237611088dc91170e1c35247d1843a0a8c12047cf8a6e0aea3d0c2950f4214823e3c0770d111eae13f81de8e5f07dc39747a3874a14923d0c4df04811c163d5853c8b5b061c3d041c58342000c382827b038a1f3c130803f01a6082c3d141df8a1e14c20e2c1c50fa21b240ef85ad02261f1a2d6c27b01ed07ae23b88de838b0684001870504f608a401f8035063a0ab438783f90b5a145c08982bb111607ac0e284628fa30684001870504f608a40b187a30fa200fc18e83f90b5a222c089804e91bf122c18e46058c0e1f8c302405d81ea03e402e804491bb0a9c120470584f6036428c86ef0e09236e17485a691b3136c19084d491af1dac29848d581b203da469c16b0479234610a82d6919f11c429a45a980760742023c0470b51233615581ab04c516b628b85ac9197067c0e448c98a32231e06c82648f9311743e446ab869e1aaa462c47d08de0c722c6c58d02651e8611483f702c61e82461c34701660d8a400c17f10012306242847306391b4606c86d0906b20d4207433787f20cda24ac3a50a45123e2478319092921ae001886a8f9f08a43e74785843e1e1206dc51901b510de21b83fe8edb0fbc3b6433784520cda3fcc3ef0ff121fe226887e8fbb15843ee488d8a2e223245fc27b01f603d401d80d5000d0a6616182c9053204c42a048bd8152207a21dc32d08760bf22d8c32d05f9079613c853081b7036c115800500020c6c2d881e504d122ee23283fe9173114421348b7812e22d6044800690a3112c42848b38a1611d429748b188d6199a457c27f0a6510ce0af8469086522b61fb8187084d0cbe197813107b522ae21b841e91530ec41b648a7806203c2451c2e9114522961d4852491471cdc04b84f106cd22862358722913f1194391489d8a1e088c13c82648bcf189c0fb85e691370a9c3f4489986c6022c00341e583ca06c244bc4ab0a9110ce2198400860f109c183842e912b023c1c98368801b0034178489380fe01e42e148918a021e42447c2a30a7910b627e845105e610b2446c5190639222e0f281e902b51dbe193876e911308743514719875201e438c488782be11b411984df0a41221622184028b2b16542a04883804e0c4a440c4810a6521f60a2887c90ff12841fa87c090fb04dc027487b843a1e1243cc45909b521de012830e90eb119c3914873843a1dfa438c225044e001a437c42b02fe1392436c08f06d1062e1f783f303151306196843b098121ae0b7803b03a2072422e81b487af049c1eb48698866219e24c841c90cb1a342fa40b386fa0ddc08b806b0165218e2bb85730059218619683d890bf07ec164485d868e0d8242dc2df0619216626e84d303c212e242bc4690985215608783ce90a71434298485187de10aa427c0a5075e0de2426c4f506c51b8e22a86e290970e4c1b248498542211e09182c482af078c0ab47cb84521f2a422c22b01aa09920abc15703611ca610b87289087087415182429083042c059483f86c220f61b1883b802e0bb241cc4df0a751eee19584d6866f06b40ad421184220cdc3dd483785ba105441ac4f106c90a0614085d0906712bc2a44539876214e2418c07706b120be1a8822709ed20b61d585229057125c29c40fd85360b1407e8252854b088405382a49053083c0054827854e14ea408c12d0591175e40885d6904b04943ad471589fa1c52411c2210485208609082c4903f049c05d42a5854a090a40ec50b0a1a205e40c881690370cd41f54819890e0c7240bc5970cc9205609782c8902706742ef4811810e203e04a8006901b076429d46618442138232ec65d0cde157c330465d8aaa154c32e480b851a0a3c2e6462f901618bc2a9862a9017155c2b0866e9013182c2ab85f6900f1224299480580fa1a6a401c101020614f2154c5050552127429d4801892e109a3ffc29d0a791ff614e87e88143000c05047fb80da02823fcc2db0892103a3fbc0cd075e0e8a3fac50b08ea14ca3f9c19b03791fc614e87648fdf0a3c29847ed890e11d418e47eb825e04942eb435b80f60d6a3f4c5050fc51f9e14480fa8fcb0a7416147e3893214ea3f0c32b098d1f7e089811907451f7614387db890614d23ecc4650a69165e240831c833b123423c831c819f033c2cb819c8faf14c429a850b0a1a123418e47d583ee131a3e9c41508220c8c17547d184f600d40e4424589da0d8a062c0c50331063e0bf8245014a)) (q (ReplayFast.packedGroup 6 0x4ce2af896a8253157c3ed411f864a25e2081c11f0b7e0aec37a811f01c604cc07f8969057a040c2af898108aa1d1c149871e823f04cc15d80ff12d20f4437882a303fa141408f855f020611543a385e0823f17bc46a861a8207157c287868681ff18cc151896907a20aec07f8665023e176408186670abe25ac2c785ea823f03fc08f86930c05047e07f824b0b8d03fe08f82a312d20f4440182bb05860b1402a812901fe137c3cc858c9007047c378c2a312d20f442c7c2c501fe255208fc2a30576047c4018133054616fc4b486f10b1e092c34985fa8de31bc41614803857616fc37ac24b0d26181a378c6f5058904ce1518969105a18fc081c3d1020504a602a853b1006076409941038a021e7429d81030585047e16182c50252047c3788598905b20b431f46f5888607c417f894a8b1f157c162811b0de9040e0ec810283fb14ec16182c503b20154401813383fa163c099498d8a1e09e429943b187620dba4b7c36112db0b6418e496389e20fdc44c496184ee09d42e646b192da1ac24a4c2210efd1ac648586b092730e0403883a2922b259c1b348f788fa103a45ac519124117962f28362909f1414427871a9133241c44c45e5920e22d2123c0a90bca258c123488f85ba115c367888f106d23b628788f691ab143c4a440918122245241cc2e901220da200cc019000d1f4e4b380f2833b06742994403887a10d432342bb88060aec330c35900fa17e2201c403093b183c282866088071274111827906b201dc11e815d02ea18e421f84028f7b0e243de45ed80f60d622f2c8390efd160e11e89390fa5127625d84be85770aec24e82a90c1d12764b482a307a2263416182c503f603fc2c642bb8b7e14dc4b484bb097e0a8c15e8993028609fc15d8431087210fc222867311da09fc28785ed0bd617944b78953004e232c46a80db011a001c0b38187008a017c0cc42bb897612fc4c9827f12d216fc29b82a3131a143c1e882bd093a178c15d81c512c2001a1d6c583075a0d524b0c143011a258224ec1f7058e1e2c4c8849d0985264e4c685d4932303fc4c7c057098d23b615d81c511da001a07fc0ff1006137c121498d8d2616242df46e788961b9a081c2c505860154081478188a21e0248fc509123d25861488960917f071445f470584f61c123c0c38d0f01262e148894e91ab09fc46a485b8726216a0b4c27502d124a62848928924b143c4924967864a259a373c3ef0dcd256e13c895a92df25bc4a985ea93131fb429944bf897e18fa4c3c24b0b9512fe31e82a3097d1e7e225879e897f140429d84bf0a411d1e24487470dcd2616241892c92fb04844be49838a1e07924bdc1790f19040e081858c918f176c043897a897f12fc161488d911a231c18e498182ea25fe2af897e90af07dc42b497f88f61d1c371495984f225624bec12d0af1200646e88010a75175e07181c50bad1c4e0b5871292f7203c2ed497980260baa4b4c537057a25a24bbc47f09b925d609287d092d325a431b480d901a16624b4c8fb12d125ce240853492d303242df4965892e135a4a9c4870a65253e2468532929b18cc4a2c7570b7d23c627685190a2e25a2447c0910d850326064864082c7058c0c381988193032431b4843890221123f2c1f70fc9032606486208e030e1c380483d89da143428585b306391c0e41e885c8193210c06489470e060a8c34a85d4908703241c38946892b110c34840c98192125431289530ca5125606484948fa30a8c1624495892a18fa220c44108d20cb43ea470581b223c2064c63301921882345c4350839032612580c906aa0e9c15182c507a6223c28285d504fe183a064c5f9128e0a8c064868b129a251427684ff0e091b9602c83da8d171a2c33585e28d1708744a784ff09c1164612585fe819303242c4c24b0bf10f561e98354819318cc3108947071a0dac06480b70b1218c4151863906aa110c16283d505f9162642181b707f61a3442480ad02c216442c440c98bc618844a380c90cd71a340af8638819302dc06486e512ca0a8c345844b0ce619aa372c36b05460b14091813110861f4405681810dc9259622a868b85461a340ae87d1058605fc34548cb84fe25920ffc1ff11951c1638285a2909f213c29e49718c7e1404270411384c6044c134496f863a1fd42f5496d87ee08a435849538a020a8c2918953111d25ae14887da8227044c06f469784561a5a422c47106390aee287827f010608ac06a884504d2067c15d80f48de307540ec8839048105a60b486f08f5b13a410d84f50f5a090a478c08d11e1238609188e092d324841b3496780260bb22b6c22b0ad90aee08682ba92cb036407a405780ae16324b1c49702fe10a24b0c03b01f515b61a7856c92bf057c2014311804e0b7422b831092bb1e9c175840e92b709f42ef495984ea17c24a8c0d312a1255e16e84530615255616282c300aa07c42c647ff8a0a1ffa4a9c3d3058924b6287892c92a304d4078494f8a6614c423d8566929b138c4a240e5843e141414e88fd0d360394129494b823e04a42a0494984fa201a4a3c8a90c69251629885330906159a4a1c03d01f52506287852e927f0d24368493d85ce006a49dc08b0136001a2b6c0d500e90bfe2b6801f85fe014c00f4939802e105249bc03701f524d619582fc926711dc20b430d85d20c32498c5151089) (ReplayFast.packedGroup 6 0x183413f85d28b530a9c42745a5892e141441345a18a0613822c5c3af06e515f613b85d28aeb145c45a4573844a001a2b6c33d09b5126e27e834709ee089444c40578986131c24d80568ad709cc4a044c5837613122a1c4f9117106b60d682628a4718bc46b43b5862e0c6c24841d381161e32083c45512ed016609783a90a4620540eb83d707b6041c02c857d0b420ed20dcc513074503f6281852104a203f416181d30372166220fc43d083d14ae2348400808f011c24f44b3824a175222fc2a110410f1e15e892a80a3014416443b384421e1a1d6c50304420a5c34e42ef853e07c416142bf8cf218d2152c47d09b907ee016863283cb09f429841bd88ee1ec20cbc19700d104a649088f6824301e445e40e98c6210ec31d40d18a122442067c8f90c7902fe0fb88571162130a010c5530d8d006e010816f003500b601680d10c8100be027870f112d00b60178125005900be3ab85f9005e03a201fc7ed102e11c43324037821a0ae2017c0d1005e155401b85d4805f00bc330402d805a0b12017c03f005d02e623e845309a500fe31f85d504ee00fc307402f8cf218fc017803f8a0600b411082a50482094c12882c30a4207540dc80ce805f00bc28a860e805f00b43078223005e00fc23280bf0172176c16282c3025e197c48c81f70be207140b688c7047902fe15a802d017e176c32d81210d32197a090c4fb0cf60ef42a3890108b60c7419083ea817f119405cc02d058a148426f824301720d6201fc02f007e02fc074c637005a1a6205fc5d50ab2150c01682c303de014431a85e302da24043a587a5039500fe2ea802d058a04bc31b8635005a0b0c0f782c5023613ec1de8547120200fc02885e302da1d2c0e5845f063901460fb863c807f151c251881b063900be01682c5025e0b0c01f80d103ee04a2016c02d01a20eb40f281bd00f6049401680d1024219c414a8297053e0a84164861f113a033405f80e900a219743ad802e837b00b406881210ce207940fd852b0ed617742328295052e0a7c150861f0446232413187c903360c7424684810be619bc0fb881110c606f20fdc02d01a20eb401680d1024219c414b898d0c3d0796068802d052e187c09086710ed607941d641cf8dba121c375402d8eae00b20a9c55312d504ce3a88532805b19e4016412d88be079c2594037851e235a016c297005a0a5409083b30c1217fc3868601025e15ac2fa82c903de07dc4ad85df0f960d6403d85cf1262001c01d816f0b52073c246831d07862402016c56b02420ecc14a802d0c3a185438686170242187415e80b711f220542f081ef051a05b41ac807700f608f42e8887110d600ec025804d02a603ea016c56b006e088c090802d0cb6195413c812f057a0b242f3816d007320c411e402d8ad600dc111812107660a5401c827904c604cc092812d025e0afc3f58931053e25f42ba8173033609e4111823d0bae17a43c5802c826715ac01c813300f60a7c15082c903ee07ec0174133852a09e405b889d00e2088c16481f706b201dc11e816d02e615b42e64039806e04841d9865f007223e44ac40398242197c0978223052a098c25d865f09f60af42b4854b0a920b241d783c3078e117c0f381ef03ee0c7402784b30be200e40b6886107b20744325832b0646114401282f3061d00de09083b3006e196c2aa81e4806f04841d982950e16155401b895904ee07dc35685da806f048414a83b30e16155427d83bd0aa2088c131826508be079c01b807700f6176c0698133111900de14a812107661c2c2aa83bd016e088c1328071097613ec2a8826308be079c25987bd092e0484325844507660a54111826506a615cc09282bf0bb6130c262893101a62234232832b02e6013c11e80370652231c04a872b05dd15ce150829f0242088c14a82c90eb607ec2f887cb02da08f401788c681d30e9c074456b8c7a04841d9856b0c3a17d42a9835900f61fbc2e8456b852a04842b584fb07660d6403b807b0ae618242e7855304fe152c2a483c3094625cc18e457382420a542b982230bb609dc498857782e608f22b5c65b0ad617fa2b9c55303c915ae30a827912510ece28485150c390eb63ab860a8243198414b81210c1d0e9639487b6826719ec49b804e807f034408d81250bc61754111813312c2232413181a5063a00fc41880fa8243034409081d98a2a1902090c679024204bc092811b04460a5406886370baa190431a82771192099413180d309f60ef42a881e708be0c740278359006e1d62099c9610a2a145c28c85f30bba0c740e2803f117e03dc036880e805b00b40de412182660b240ec8120825318dc3208635025218f20ecc29505420d540fa856b0b4a07dc06883a50c6e0ecc320863d06de145409486348267075c164412182420d62094c5590e15048603b80e791ca178a068c49d0cc204a431f82a3058a048409282c300aa0aec280853b03b20d642ea807704ee088c2cc86d70e2218e2017c5770ae615f42c5802f01a2039a094c969057617bc09485ed026620142fc41338c3617442fa81330e8217840ae815f12fe1862094c5ef12ea0a8c16182bb12d20b1402a812107a218f409481f10a360eb44be4129901604a42f08505101917be1a980b70bde25342fc45ef92d20aec13c863d0abe077a2f5c2250b1f05b411e458d830a056a0fec1650479))) (q (q (ReplayFast.packedGroup 6 0xa6e14d88468f9b1f3426c4801827a053c02747f980ea1a1a3f3c5550a6103f619c831280ab088414b8753058a015407e47b388b21fe23ccc0750f1b157c343476f873a0f2a38ac7b3124d1c1e1a486768cf70d1c27e82f30e2a113433d46178942185a302c4f90f1916d602e85b501f1174616e87e70bc1126e1d783a189fa0d1c40042e78e0e126a128c04b09721362066c33507d901d606685f90f7e01d20cdc4450b6103360ba807480ff158c29a40758a1a13ac3f684110896203c03a850d09d61fb43b584110a1e17d427f8455054e181203ac50d0a160c741d0850f00ea08d410f83590c2501d627584870ede1e641d0850f00ee01d410f80cd00fd01d603b84eb090e105c173876f0f320e843b5850f00ea033614487310eb901d603b84ff09da13bc275807f0e360a9c46e80a504a609440bf80cd0336056c03a800680ff184c03f85d08f3313ac371876b0a1a142c28784ff10220c7424387990c75204627586e307421dac286850b0a1e040c18e86130ca2121c3fe863a8f331e64306480f84921dac27586fb090e203c1d0850f09fe040c30686e30c761e663cc862a901f1bec24384eb07421dac28786130dc6092431d86510ffa18921d0c50b0a1a248427583a10fda103a04ec0e301390e86285850d124213ac0c98819082d0e7e1cf83a109ed203601685be86ef0e241bb480b870a1c1a33dc339071e0edc179867b12da0c2a403c1750f65201619c83e48e070d1c3814803866a0f92379c33f0de51c5e22483ef0e2d2006179871480cf0fa403383e48ff30ce426e47c987ee061c3e447eb883614c23edc3e507da043c0a7804f040e18de25484da829b0e540a683ec8bbf0af4414400b857a002a094c31702510e960a085de871b01241d240af871a02ba05cc3330171106e1c787da87a3156c20d437f88aa0dfa048c393012103262b080c8872f0f441cb439b87a20e6a2b3c3d10acd15a61e8856886830f441a0434587a20d121e5c3d107950f261e883c8879b0f441e643e787ce18da1f5c3eb0c6d0fa61f4863687cb0f9431b43ed87da18da0a5c14b0c6d053e0a78636827304e431b413b827618da09ec13d0c6d0ede1db8636829b053431b43df87be18da1c1c3830c6d0f8e1f1863687170e2c31b4389871218da1cac3950c6d0cfe19f863687c30f8431b433b867618da19cc3390c6d0efe1df863687830f0431b43bb877618da1dcc3b90c6d0ef61de8636866b0cd431b45598ab218da0a1c1430c6d051e0a3863687bb0f7431b45658aca18da1c8c3910c6d157e2af86368aab155431b455d8aba18da0a4c1490c6d158e2b18636871f0e3c31b473589421cd2064c5530abe03223f3c4750e2d1f8e243866e8fb713b4285850d12dd1f2627e82f308551f060b8863a86230e4c188470b854e1c2a064c0c90b7e18dc3108699054619023dec2dd07261b0a120c09b12f502ce27e82f3016507b6110824104a205fc0cd81ec8f6f05d444f863a8f630eac1aa442f892e10ba3d2c4570e89168611085a086230b74447831102ce05dc17c8007068e02141b2435d85ba20dc1ae83668f3f0fbc27b4799854e1f8a057c2f3015d19c623d86708f1b129c2a34787889e10a23c0c3850cb91de628583f50942118a3b6c44f0ac2085423884a109a9174e1c985d28eb31194200475188d217323a5c2ad04c91d1e054871a8b1b024c38041c58452069c2c64113800a06840e28112891f06dc24747418c920ffa39cc34709fa13da399c18708511cc616980fa8e570a2437b881d0a691c9617283288e2b0e141bb471180f2207a386c459067a21da20dc4ab05621532096c41b025918ee3cf863a8937126c31d45438a8618ea074c41b01d1073e0e7863a8d631ac431d470b900218ea383c9630c751bd6399863a848f091c31d46f1915a18ea373c6e70c75097612e863a82c7058c31d46af8d5e18ea33ec67d0c751bae3c0863a8dbb1c9431d46d98e2a18ea302c41b0c0916b62d6863a885b10b431d4307860e18ea363c8510c751ade20d88588d5b21bc31d46a18f8218ea34ec6eb0c7519ee43f863a8ce31db431d466f8ff218ea331c7070c75104e209863a8cc31cac31d465f8e7218ea32ec6d90c7506260c4863a830f061c31d42f385e618ea254c4a90c7512c6258863a895b12b431d44a1894218ea210c4210c750fde1fb863a89f313e431d44fd89fa18ea227c44f0c75112e225863a88a3114431d4449889218ea226c44d0c75195620d86a0885f10bc31d4429885218ea213c4270c7510ae215863a884b109431d462f8836198a253c4a70c75108e211863a896f106c25b43f587ea18ea1f7c3ef0c750be620d82f88973106c25c42f788360bda223c4470c75185e23784d287e3082416b417b82f60fc4499406d80da0c92305c2870a6114ae0af852a86230e4c1884601850e201a2f9c27303bd16ae06989248ae315c42d545f18aa61b6a2cfc59f0639047628286b6814f029c08e80ba8b2b11b41ff4103805a040a02cc0590d29060e2ca81828bdf142c238852c8bd30b7444a45e78fea0ba42f0c73d0639177e04787e68bbb08940b285808bb70b6444a437d869a0ddc39883c301910c961ce877885e3004c19282f0815f0d3c057837c80d7030403588408baf144441945d3911e115c39b8167000d173621f8690847308cc11c821f00f2) (ReplayFast.packedGroup 6 0xa640f9854086630edc1f441f983f20cc22d9c68f0b7516a623886da863f11f418f42118422178a2c0c44d0d4111260be84490e8915e61c7867682f705ec2f1447f80ea205c416856684df11fc2f1420f841e09bc16b457380de08b20a6c3390299107e2e2802d0c9905c60b885e284cf099c20f4539867215641f245278f5e263a291c603088617ea28ac5150e1e154228bc7c50bc5131e19583ea897b00b42dc445d841e178a204c26f0bc5101645b85ce876b24b42f143b1856a098a0f1c5b7035e078c21343a58a5e0a1e14385e285b30d1c16c438d8f0a183a1c0c6290cca199c2ec85610e550dae221876711090c9e37d852c864b2224304430787061a92098c123059221240fa85788247048c098857885f706ec16442d9870616a2169c07512250b3e09c881484730ce4413405d8bc60114319805d0512188c144828f0bee09fc306874d047217a43478628847316f43478239122e18a202ec04500ba18c2070c2490bf50176070805d0df614c202ec6330bc601743f5841b0abe14cc31582cf0c520b4c04c85dd10b10b4e21f84650d2217da167c41b0e0e262202ec05d0c41055e0b384bc80bb18cc02e80e102ae0b7448183810f8e0e920abc5610c66247c02e85e302ae0b3c30386650cb2057c1c2892f0d961972167c5e30c66017448f81570ac20b3c1d287510cad0b3e1c28783125e197403b862f101e1a243014157923e178c1b588a9074a148c3a8866880bb092402e41339152171202ec63300ba038437d86290a66119404c87830c4e22a4291843f0bba131c16f8405000e0574113858081c318cc2f1874905b20384313813302ae22a416784c71011055e2f181330632106c2da855f0a66254c2fb81570c550b3e064881d0c561424299895302af11942e6862882671eac29885350c1a13b42d9807701321a6c2fb40e18e921fac48f82d90bc60bec2b080e1026601dc04c82cf02ae143c4a9863d074a10cc33488a90cad0b3e34d85ff0c0e202424c85050a71055e2fa861f0c36185424c8539064a13fc4a9413386320c5c1b384ed05a604ca070c5e305f615843f5891f05b2176c3a48319062e1f8c1c6836906ce169c27884e709da0d2c0998533026e0b3c19380f901c21c841318157060d0e362b0807701320e341d2c5ff115220221c6c91f0d360c9428788af08ca18f42e685c70cd20ec432b43258c321d4430d42fb8e921fac37b87ab11ae205c29a84ed08ca12042d98077013201c434d86190b9a18f216ac8a90c99011602286328137023c1c6814307220a0419287d310d9011602282890c4101c645485fe808b1884022805a80bb01d429987f512a6026404d838100ba248420680d70ae6160202fc3670a2e0da202dc2490bf10116310877305f61f1c41e80450a6613b403a836712ce1cc2022c2fb107a0b5403885e700ba1fd41c0892101ae001c20684090ac20e9407d804500be016c0cc8187087618f21d2c2d310790e063fa85e085ab0c8c19385b306d20e9428b407185f620f42b083b5092201c41b38369068e09341cd407188b6117417d883d0a4e247c4b382ed01f603e41d28001026e21f416782d50ede038446684e909ea2134038839b07020bdc331483d8a6a20f437b49238a0a1c2a3b9c7730c41131e04c83670b4e0d2c0b9858086630cc426345b58a62157c29980991246124418e809b069216d406b85dd000d248e191832706d20f8c07d47738ac6052445681df09da142c286831d0a6a1dcc2d9832707d6022419280f68a2f0d1c1cd41ad8a2e08a40d642ab855609923fbc43910cd094e11082a70a0a094c3fb811c8efb0ea43be465d868e02cc362865c8fd7158c3f54115873a04541e449198ac21fe232ec4fd0cb9245e0ae835c922b119c488c43f07fd24061a3838306c51c1e1c7870684870a8412148f7886a0ffa47ac02d01fd2396162811b108d2356276841b00ea2452465c8cb011a1bba468c4ad0aa11dbe08a876e91930d9c2d988f50479231e1f9822909ed22fe0388378917303243fc47b9840e1ee23cfc0750f3d22d622784da916315943d9465d868e0e1432e48ad8ac614c21e8c55b07a220041f548978706217242cc38f1132213e42c83688f9311443e444bd87e612f232ec2f30cba213c352489580320d9a427c117079520ee286834910750e360a1884e862b0c541c282f8867b0cf41c6488f920e245c1b1488d82220e8a173c38305cd03f622c80fc90ff0e44140801906d121de19c83e681fb009c1ca80fc86bb115c1ae486f829604ec027413382660c72435c02d06a61dac03a80fe90c70d4c0814293836e0a4a430c0ed02a121661a582df000d07560ea859890af1f1c3624851879e0faa427c39107d1211e1c7833907d915f62b288d085030e4405e426d850209b42be428185021832420c3ef08961cdc39980068137026c2f347a581ea003c07b437382ee1e9211fc23f06e520de1f784109067158438f46bb8d7616e2418c27905061832416c47b0a6520a60648984904f0cd4175482188fe19f240fc2271245207606485668d9f12a433144bd88ae1b3a002c001000a022c44c8367071e0bb20edc23d02ba1012082c36d06e222ac20e843700a60bf408281db097a011a40dc45906720c5240cc43d0839205e03a8530902b051c027431f881e0c7c269481187721812407c46907fd)) (q (ReplayFast.packedGroup 6 0x2340048745011a00ac0794009844603c42fc80090cd507fe444864e801303c400481ff04aa18f4319863f075e11ac3d183bd06da18d212ac02b011a13cc07980110026115420a41ff80121bf41d7864105461e7431f41ab8e5e18f2004c02b011a13bc13f88cb12860c740048471115d002637e808d0056232c13f8943063a13d405b80090c8203d43d587f50ede0f741b180fe80130234015827f001203ec13f802b0062013c06987a4801309fc046802b0282232c4a1831d03fe14fc27787e70dfa03c4111863d03ee13cc025804d03560d141e4846308ca11d407d80090c921ebc2fd852b0c8d082e1c885e483ff13bc3e1852e81e703ec12c80f282831c3c12a825b114d03c613d803b011a00ac078825f12a204d6105816f039100ae38e81ff005618e4111802f911217e2015c141023618840288143005613cc0a08325011a008c0bb802f063a0dcc38e84f509d21b0c22a82f70822228c063846506fa1b441d786330f460db432d402f807a24f2015c3250e3a050c0a0811b044613d427784f304fe123c3d5853308ca00ac064862b0ace00bc4a98373063a188c48686d0805f17dc314843302be1d8c25881890a86188a015c32504fe13bc247811b00562204028402b84fe13bc192853308ca123c09f814302820234279831d01b203e40158011005e1b8c31e847f03ee1c3c3f98260805f09fc27783250a66123c09f8135079a00bc246448f89de1974332831c805f13bc2748553005d0f361928143026a023427a80b70c8203fc1b18387079a24fc18e82e50b4d0c9638e84a5064a123c27484f30312113c213448f895e0c9438e81ab09de13cc252846309d20624357848e895f1c740d584ef09e61294231847108f211d4192813f0282088c27480b70c7a062436e8427125e12bc32080ff0bee1d4431444af8e1e065433143258e3a06ac27784f3094a118c09f81410236088c27484af0c821c3c2eb83250aa611d423c863d0eb610ce2fb84330c510c9638e81ab027e12bc320870f011a050c09a831b09d2129428a83c90e02175c27784f308c605041118324891f123c0ffc27b007605bc0ff432588ca0c6c2b48473118a12fc1928666897f17e444487a30c9d12be38e81ab09de13cc252846308ca0c6c0a18141044602dc2578785097e231407f851e897f1e1423284bf0a3f18b428f86248f0b11d423c847101fe18a42fb84330c5512be18d8135028614dc1e5871d035613bc27984a508c6050427a84e910b60bdc44584af0f5611c42b344af88ca22a4391865a894b1c740a18141094a12bc32085670f56086c4b84099813217523c0c8110c811dde0a185d4811f023c2ea47738baa23a42f2477190f617523acc47906390a1614285d48dd71d6429642e185c21baa2e9c2dd0ba602141a5884a8d9b059c36640af89fa02ba3b3c7ab0ba91d36424854085a70b4c2ea4149829217523a4c5cb0cb6252430e47458026169a0f1c5651002078a398c4590ad91cae2b1852c8e4f089448e4721850622b22f5c3490bd51c262aa852c8e0b039c2d6893a8e070d1c3c040af8f9202bc00346fb841a1eca045c2270116195a361c4a903121aba152c335054919be139878a8c170e0c3814361871e0ce422982dd12ae1c1c4818727063a0be423e866e85db0d8448382ed062e0cd4401885507d9090e1378517081e20d400a86c2815702ac12143f98b9600b432941a387f2068c23145eb89da09d4120811311d105e62f581790479178e427836282f305e4474428d851a178a107c60b0bc5078e10785e2836f06dc0f1405d836e0172022c1b700890b4e16985e28dd320842f146e78f9a178a36fc94f0bc51a9641485e2848309042f141138226178a350c8eb0bc5082e10585e28d231f042f144138826178a0b1c1630bc516b62d685e28bbf177c2f1467d8cfa178a1f8c3f10bc506760ce85e2820f041c2f141d383a6178a2f5c5eb0bc5163e2c785e28037006c2f141ff83fe178a010c0210bc507960f285e2837b06f42f1437f86fe178a0a9c1530bc51a3e4b585e28cef23b42f146698dce178a332c98b0bc5197638285e28cb3246c2f146578ee2178a30fc8c10bc507ae0f585e28c371f2c2f140db836e036a300c7d70bc517a63ee85e28b6f06dc2db45e7836e1dda2eec79b0bc5124e36f85e2806b00d42f140338066178a0e0c1c10bc5070e0e185e2837f06fc2f142018402178a0d2c1a50bc5068e0d185e2892306dc24941c7838e178a23cc4790bc511de23b85e2891b06dc248403b8076178a0d0c1a10bc50a4614885e2841308242f14041836e01020d8c1b7036106be0db81ae836706dc0d941cd839a178a245c48b0bc5122624685e28397072c2f141d183a2178a239c4730bc5121624285e28907120c2f143578912178a13ec27d0bc509d613a85e282df05bc2f1417982f2178a106c20d0bc505b60b685e2850b0a142f1427b84f6178a145c28b0bc505a60b485e2835301ec1ab400b8016178a0c2c3f9030a06a40ad453d870e14f20cfc19f0bc514f61a380bd120e001a0e4c1c90bc50efe2b283af077e1ee429e428d81260a34374887f0479176e04989008bb30a5c38445cf89e2216c3de43cf86720e542af8093108e0f94362813b079d17361dc85388b6b0894469442f91ba14ec0bf842e85370a342f142998c02178a0f9c85f0536) (q (ReplayFast.packedGroup 6 0x3e01e855f001e00ac024850d00ba17542df873b0183026c1ac80b58d1217f204dc07b00f217f202ec55f001e143437b803c809b0eec3534049849a00f2015c03d0abe003c3fc802b029a0e4441d402b8abe003c286803d0e7600ac32085bf115a09cc37b85d5069214341c682530be900f62af800f0a1a00ac320804901360d2401e804d054602d42df8253058a01742fa40b5807a00ac32082a30abe003c3fc809b0722239441d404d801e157c04d87f9009a16fc1c8883b0d8a030c423404d8056190401e800f0abe026c2868349043a0a8c3b28873046a175403b87ab1202094c30a403d801e14342af809b062e0c9c24187f9009200f431485f702be1bac22186230672211c026886f049d026e2af87f900561904024814100ca17dc0a5862480cb23d4319405d8f5612ca026c431086a18da024c55f001e1fe4024804d076e14341a683a30fde175418b806506620e0c02e40658baa14c408480f100bb17b4319404d8092157c007850d0a621fbc2ea802b0c8225d402640498abe003c3fc802b0b7e01241a483910bb60f3c17640498b7e157c117802b0c821fe407f86bc807b157c007850d007a14b426883eb07761ca201ec55f001e14342988065005619042af800f0ff2143401e87ef009216fc0a88109021e0e8c2ce834d0c6623d4026c831021a189a024c20510dd00f6364802b0c82157c3fc803d016e21bc0a1820103ba0a4c0248391009901262af800f0a1a00ac320805d04d60e74024405d8ff213d43778907009b050407f80cc807b157c007850d007a1ca4087804987ca1344296403d87be003c08d81ef059217dc39481090272167405f85d4801f157c01e804d108603b41a983270a5a14d419a84eb09da143c05a81ef01e6046c032809b00d60304007868f05920172007c0650a6a0c6402481510212003c1b386c105ca001c10682930bce0594020c18702b5003e1af83290386003c02040c187ca09140878860813703cc05a803d1086157c076852d0a1e14d406087990722026c43782450402024c14940f38056210c2af852d09fe0c9c19a804d07d60ebc079844f09a503ce4158640816b157c4218327066a0134079406b821601ac48080b481e7113c26e40ed805619043cc80ed063a03cc31988f50abe14b427f84eb0a6a00f413c860d0f2e00ac320804d089e1c2a086c0a90bb2208a079c633007a1e64015864111ea17dc2af80ed063a0cd40a0804d089e222424940ed8abe0134285852f089e00f43cc802b0abe0134079863309421de426a81dd037e03b413c81af0de21ccc27e82f4809b157c3fc855f0bde013419c802b0abe0c7424084590d6d03b6320814111ea033644485f68183106c296404d8056157c201810d063a120419a86b7037214b427f850f03560134347805d018212e40ca84d8818300ac320855f0d1e120419a820509b2125c29d829d0bea257c30c404d8abe0bdc01e802b021a0c743cb84810a6a06e4319852d09da06ac060850f066a0a4c10684d90972012c026820a81830e0c48086b5019a03b4060888e835700f4015810d063a12042af81b90c6614b427683350d6e14d4147819509b212e4025804d041616341c181aa841700f4015855f05da0e440a88850837300f4015864106a623d431041ab866a1204015855f019a0f94087872904a205420a5c88902961a4c2ea414b8abe1a3a0a0c62911ea193a086c4710a16157c29640f38abe0ce42268734807b092401e85f8809313bc296403d8abe210c3ae85d500fe09cc126838d0b7d00c61448770805717c401583b9108500ae015855f07a21bcc01e402b8be203cc024848108ca00c401584370c6100ae01585cd06390126240847b006200ac18e83b90a72012432340f3890200ac284855f0c0a0ee418e4031805600c41dc85970be100c601883390c6201262af85090d0e181436d8465086e18e201ec54d09961b6a018c02b0a12157c01e854b0a9a139c2558031009e0124084879707460c72024c55f07d500c62af83eb0092142401e855f0a96153401884ab09ce00ac167886f0d0e1e5c49485bf063a00b40dc8633049e03c613c800501b903ae2fe80bf91261a22018c5090abe181401886290db610d445d403d8c4200f42af80bf005a16fc0a583ea817f17c401e85090abe00ac240831d0d0a18cc29882570b3900f601585090abe00f431985310e120e441f58481021a0544075859d063900f62af8621005a16fc06383ea806314243c6402b8abe16a2008c41f0c4d00261158229000e1bf4078825909ea08a412a820b001200ac04684e909e602dc36880f3007a00440098031063a02fc20b846f08b614540d58640817f13d436880f3007a0c7401884ef09d203fc320814111a2145424b84a30c5e02fc31e425989ea08a412a820b0056023427780b704fe232c4a187e7063a1fd407f864084ab00ac04682550b4e004c079425580560954465808d04fe250c18e82bd016e096432080ff103a22ca12cc02b04aa232c046827f12860c7400484ef09d205042a8845b0a65095615e800901e200ac046822309de13a42fc8255020619040a0854b0aa215a426684c9043613cc351823302ba104431c4103820618ca12ac2bd001200ac04682550c8222a41518635070e1eb212ac93f09de13a40a0854b0aa215a426484cf09460c7401e87248013) (ReplayFast.packedGroup 6 0x1f440fdc125130d03d606a80f482b307ec2df41398d1209344494117828209dc1de4111828209dc183407b85660ac4027407988b20ce42b286b880df05e401fc02b0f020c72015c29904f60c72006c02b0ac2003446b402b801a0b3c2b0876b064e0b2c1dc400d8ac200fc226800d121e00ac42286be8057003403d8283051209cc01f844d0ac201bc103843709b6013c03c81ff005501e60078189085a04e2037c50d00de045c08880610b3a01e2037c06f069201e61a6815880df00fc037807902b107fe18083050e5901e6126807880df0f1436c4061822e2232006c561007e1284006833309961be4296400d801a01ec030852909020a0c1448273007e113403780790726220a03cc03f001e01e4059c385016501e648c807b05060a2414381ff043a08d434680790a9d07fe038800e80df128418e842308420d24126830309ee01bc04e80030459003603d8283051209cc01f800f001a0bcc09c400d807e018403d8529090212a42508919089a003c00682f1049a07fc18e42f18e1a0b44178833c83ff013c1cb84fd069a0f1449c40618ac201820acc07b05060a24139800f027322a432686150eaa17fa006c30b001a0c4a070c3f702b101ee03d856110a501ee01f8561119e0c74199848100c100fe2b0871f007e01ec2b08273050617d42198843089e08542d284d480f717a444485610ff2146c25d82bd070215843fc887b027100fe2b087f9007e038403d81ff08ca120c1d284950c9d0e96007850d0ac21d841acc2890a61028618d80d901b61d2c13481450362028407a41ff801e00fc03d850d0ac21fe4223835903fe11243ca43598ac20e9203dc07b06b218ca03dc6330ac201ec144871e80f70af403d82490d75038607085610ff2191c23f823702be17a223fc643049217ec03e8682807f1db4124803e80c3113c3a7403f8ac2003c2fc803f063a1234321403f8ac21fe42fc803f0c9e22242f4403f8ac2003c25d8061007e11fa030c00f0ac2123c3b08289089e0854442815d02be120c24981d100c20d02247c00f0ac21236240847f8ec2111a224c3a7088f0a2429a4437889a15b2219c50d0ac214c413985f50692094a1bcc3270f0d09ae1a3838304ee05041358378885f00d407b4429875e029436c43cb8722023c1b143a1811e1c0219dc46508d605c4208411383d2068408980d904d102ce1a38703074202cc08b86c5079501a624b83b0804b009419d803500d1107e1d1804d0f9e04a220bc095010e001a201c2f307bf19e431343dd8e5221e21eac4730dcd0f4e19883b887a3125c40c832685270ce4423845907ca043c09487290f1e25b2071c0e3052505460718150813f038c04f40a381c6028a021c0e30085037e07180de81bb038c06e40f781ee175207cc0f90ba903d607a85d485170a2c2ea4291852217520a3c1470ba904de09b85d4806b00d42ea403b80761752046c08d0ba9025e04b85d4812b02542ea40ef81de17520a2c1450ba904fe09f85d484ff09fc2ea427184e21752147c28f0ba90a2614485d48107020c2ea408981121752043c0870ba9036606c85d481a7034c2ea40d781ae175206ac0d50ba90f3e29b8566879714dc1e543cd8a6e12da1e1c53709710f0629b84b4877f154432043bd8a8e19021ddc54b0c810ee62a4864087631534320439d878219021bec55d0c810dc62568640856b0ad432042b7856e1902159c2b30c810ac6158864086bf0f0c320434589621902157c2af0c810cc625586408653128c3204327894e1902192c5450c810c5629f8640861f156c32042ed8aa61902172c5570c810b3e27c86408533144c320427b8a22190213bc4fb0c8109ae1c286a881db01d407640058696001212dc5010a75096628c8696842f085c39841138452044a12bc3ef0891095610a88b084a3111c30b410788aa201a019c20d020d006e019801a8463088c2f5421f80ea0a62105c00f0c7907ce2e785d2838724243a64153859e1752094c3b90c8103462df80d1090618f423289110b7e03441ab863881a31a8433b838d0ba902b62aa864080430c6409440098c66082c2fc813104aa14dc0c0800902be0d6431c823109c2034431e875b121219d44708506801317e409880210c66095443587610baa00b42df835906da01dc4248153001218f430781f3052e161c05685a283031a342fc4009852200240c04131841618fa010c20b0c7e18cc2fc825510d6082c12887610baa00b4010863d02620a442df83590c1e002403b81818386177410f413187aa1d6a010c63304a204c4272829f004104c64358255075e032430281810043087427082550a6e21ac3b085d5004215ec098425590c61902128c63306aa0f4c3af40218522008210fc04f0e1e16aa105c8df0c65081632a81cc8403170c38c85fc83d309ec2ea41dd84ee17520e1c19f076106fe14d8532837319043b48558835f003c339863c83570a8c12586990b7d065623c853282f315643204165816e0af40a6c22f049d052e281821f09c1050e1b8863482830ef43204139849a171a022c07900fa01142ea410d8a02159419f814f077e0faa085c363109a05e2084c34907220d8a07dc0fb0ba903fe25481e9085103ce204826281e30c5418740ed8fda14b2061c4e709e21414217405d876e22fc1d14049833e20041f8403d87f218b2015c1890851))))) (q (q (q (ReplayFast.packedGroup 6 0x9d619388b4820b18840ac86390c7e041413a830782f20c1a01dc03b01f509d631987b1071605043bb83e8820b04140bc863d122a18fa082c63f122a18f40828435053611cc242803e820b245408240bb83d209d405d804e820b18f41ff84650df60a6c31a81050c610d3648083de867b10fc31e433382520eea18bc21d0efe02a4185c2950b160ec2183c9150c790a6e193867c82a31dac14d853080cf0e3c362896d06d101860a0826b068e0e0c4018117063a0a6403083e900ce054208bc27b0652045a182c28f0a61044e0ec811286070354003423b84ea02ec11d80fa860305e442342fb83b20ad41e942e18df6009c149881a818f085422780c6858f052415782710af9031e1be80c68113022404b800682770e4414085310a5a09f423c8489063a0d2409483a307d204ec06e41e58ed60792089c22902250af606c842f01ee0ab40e08260836b0bcc27e8451085610940c4845b078104d602282348007000c0da8134856f0abc1dd42b185ae0f8426c412d83b20ec413183bb025a0b3a08ac1d907620ee413b811481a71d2c069804e818f0c9c26d88d9067e031a14ec145009d0a3614a82a3035508c6118852108ca05a444c427583b20adc13a40bb83b20ad405d427583d2034c13241d589ca0754161423b806a013a110c36f0b71080e14a807b055e0cfc2fa83eb07da08840a083910bfe1dfc2dc40c7859e01ec01580c68393033c0d5c1d904ea06aa0dcc39d0405033e14b861c808707240168633016e0f1c1128227000e24ec2d382df09ea241c46d82230562033c11d84bb008606e422180550c9506e602a866680870f1c112802d0c6624ec113800711b618e41e3802d0c6602dc1128227000e13d448381c9044624ec46d85a705be0ac4067823b12ce0a342ca804303710a3614e875e84770af42b483830c72067433f846700a9033e0e4802d0c660f1c1128227000e24ec2d382df11b6146c02180ad05da1924067863d047616c4323423b89de0c020e4c3c7044a00b4319893b044e001c46d85a705be259c11181c9051a0a7411d875f0c3908ee11d82b1878e088c307429d8236049414580fa84770f1c0168633044a089c003893b11b618e41e3823b0a060f1c1468227044a00b4319893b0b4e006400388db05be259c39f863d041a1a040e8428d83920f1c1138225005a18cc49d85a7000e236c16f896704460a7415883ad05190ac630e82970eca0b1408d80fa853b08ec1e3428d8c221864141c46d04bf110c1ff41c9878e13bc11d8530834b0694162416f8076025c0b7820d0392097c07c4279864e0ee20fdc62702ca17fa0d2c165052e17d20cec7490c3a0a5c316416387de0b3c41b849106e209ec072c425022e0bd2063c327061e0ee2046c03b011a03ea05dc19f04c502be1a78373000d024e17080ae81231d5c329404b8c7e010c02585f90c72024c063863d01760242064c27f0a6102ee03280c90176057c28781650b7e22a429680c908ca210c41d83870802110c32240918126031c31e88890192120c0488534818f0af425d8751079e02ec06382910c0102ee13e8302812705942df8065001e0e4431e86390ea2024c063850f02c5024e1c880bb09da0f2a048c0c70521012e021806500960e3c007841b0c7a0244072809302c709f442b819c81cb0244007863d0c0610fc39788bb0ced0246007863d0122024c3f285f481271d4431c409180ca003c31e809301ca17d42ff829d0ffa02441d985be81230a040488007058607bc013845102c5039620d838f01a202ec063c0e50c1d02ee04782910d8a0672049c00f0c7a183c3ff87fd0935012e0328043009616fc0b2812f0c06024c47e85f481270af40638093025e1e0c03b80bb014a1c0c21a86cb05f60ffa063c16500e1024e13e867705620c0a025c0651152238c04787830c69010e0fd80930546010c032804b01320a3c0ca81a50a62031c122c4f5069615da063c36706c6259c06341a589de13b446441958a6614d412288d5018f0f8c07d404b80ca026414786990b7e031c29984ed048a012c1b340c7851e019415e80c709da0d242988843079d031e04c836706c6012e4b380c701f5010e151809303f6010c0d78695053601940d28195063a1b7c277828d009506562858194834b019418b8349107e0e44025c5bf0fe2183a021c2a303f6019415e850f04f2088c0d7824104621b7c0d2828306060f3c299828d000a11e42df800702e60c7409281a10fbe0b1c0f781c90086012c3e743038a1e1b7c1da88530eb10a0e0fd82a3035e120c4c641af8d2a06ba0d2c22304f2143c44e82630c3606942cf41ab8506039a049c1fb0356024a0fec22503f9024e0328303001e18f4049827905361f9430c409380ca0c1c18282a300ca024c3b285be860b0e3c1824307871e0a3c04c830590b221340fe4303801e18f4397800f0c7a10fc20d830185362412158c483079d042e04c828b02150a0e30d893a83f70a8c125806503f60b1408d85cb0d32049404c82b112020d9c4b380fb03ba1d220fdc66700ca0a0c12581fb0b960c0430e829d0ffe1fa41628699075e19b408d838f10ed0c0604c822303ba08f40ae86ca8563026427a8347069605cc1518749050f077411e41fb85460b140fd824b0132172c097838f0d8a1e0c1b18369069625b416f800702e61d240c383368507) (ReplayFast.packedGroup 6 0x18fa06ac63d0ed60bb4125880d0c66035407fc6e111ed0356176876b08b20b3c1938105077a085c08c804f02be0f7407f81ff079100be0178638819b18e4017801a8193188431c80d500360324097876b05da0c12064c005019a18e406a801b019204be31e80d1101d03263b582ed019204fc2dc812f034904fe0b285b2819b092c31c801b019a092c00280d5003618e4004808f02de18f43a881f70cea11042fa85fb04fe0e4c1b485e3027e0b0c14a81ac82df03540028009011e1dac00d82ed0a5a119424084710bc204fc31c88890a460ffa09fc08f07261b144b640d58036001431c813f02a205bc2e583f902ca182404c812f00860b1406781dd047a1bfc06a817282df00bc23687a30c66026414186310f060afc2df415f901616020a8c36f003504fe00d80050c7218b444385f702a20264236867f0c1a09b411181fd047a05740b987a906960b3c09f41518c5a11b40a8413f83b2035427b826504d20ad423081b08037006c3b5813f0c7a120c176852c827f1884002801b027e04ac0af827d0ebe183a0afc01b0c721dac3c58910827f006c31c843f05221dac299846507fe18e209dc22b00d5006e0028621003600b4319813b02ca182409781f482771884002801b005a18cc0218059070224aa00dc63f0c42001431c80df0262057c21a801b027e04ec2dc413f8e0a01542dd413b829a006e21a8431003604ac1d4863d064e083409f88a4803718f4125801b00aa04ea00dc44300360ff4346401b8cfe006a0afc1310b7e057c0b7819182560b2434a81d707522124372859882df0ffc12585f902de1b5400dc6310036183a0afc5bf04960ffc2fc815f02df147434f415f865e21240ea829f05fe150209dc08f0bea07a409d41518f4618ca09fc3db08ca1eea09dc06b02de1bba00dc113011e0e4c1b184f511d202ec16f801a820b0b3c13c406b847604fc05d400580d6003c00286390c7a092408287510bf104b61be812d037204ea082c06b020a001207dc42f0ff603ea082c76b06fa083a068c33d0c7101b610480d080d718fc31c800501be18f4035806d08da092406387a902be17e2036c005042a0df4036880105a20cc41d882b10252187a036c00506fa18e4036860f0a06031c08281410321053e34985b8820b001410a837d01a2093412481050762065c19c83ea820b00140638639042a0924126837d07e2034430783af02a20cc40828193071a053a0c9c5c50b8207b411f88aa82a30e7400280c705f20934124821506fa013c19f81510326065c1c782f0832f065c1c683d10bf5065e1e885c083271b9c26d81c7032d054619f837d07d901b61be821502760924126806d018e05440c8c3b1092e1a2a0a8c46d0f52057c1d78141029f08842ff40df922a18e2036c1d906fa102402483f104c604f4274833301bd01ae035800500f6053c1be806d000a0abc31c863d11e6183a036c33f07d501ae0028141064a01ec0a782af0c720df4124824d00d601b430785030e7e18f419f807907da0e6443d820280db18e400282cb049201ec0a782af00da11b433f88890be901b601a842f00da03ea035c2cb049a0924192807b029e0abc2dd85b90a061cfc31e888900d504b61be81d904e20b1c1dd84e9025904ee0a4827105ad0416198807881bf0df40ec84090092098c130822b01bd03460a4828505ad02ae167827b06e20ee2035c45d06fa0b5c159807b067e08441ea83eb00cf04a418e405187060504135806b07d100fe0ec82b6800b18e43108105000a1dac056800f0a5a18f4232803f00a2019c41285be80cf003c31e839103ee10fc3ad811b0fc20fb2028c76b015a05440f280510b7e0344092875f0be901463b580ad027500fe007863d0ed602b4298829101920a3c0fb87510ea617d2002c621007e02dc31c8105015609d4002812500a205e4030865b0152019c1c78459067207c417c801d0625019e32d80a900a205e432583d106d60c2c160400584ea0414310803f02ca02ac3048043016e18e404c890103b618f40bc80050c960e3c033845906720da4194829309a5001631c8621020a00fc05b8043015605943048275013224040ed863d02f20f440ce81dd047a05cc0c8819311b200120edc09908d210fc0ce81dd03b509d6310803f02ca02ac3048043020a0e0409281f5858a0a3406740ab8c4200fc05b8639020a09d423680ab024a1d6c31e817900c206341c788f703e30ce40bc832707ba0e741f2418d8c7a05e409282f5059207bc0f881f508be148402384ff0c6220641c240ab820a18840b286390bf2010c04c818d071e019c0558369069605cc16f8007122a061431e815306010636082862102ca18e413a85f90132240423682f50a4213fc14b81790b2a10d41bc818d07090a5e31c846d0e8109d608b8765052e0f1c146860e822f010c0b283810bf102ae04c8362807f16fc1258639005e18fc31c83070bf2188408283910c72245431e827501560504088811710060bdc01f427587220b82055c63d041a0bd431a80ab053609d4190802b070902ae10e8435015618c4133805303a90e163c082cf064e113c37a88d906390e0614580990b1d041608286390702003c31e843f101d0e0631c86210c66041401685bf001e18f42c480ad087e1a4c14887d907fd0416310815906de0412150c2a10a4d0dbe31c824b005d)) (q (ReplayFast.packedGroup 6 0x4b431e406586fa088412f80c700c9035e47482990d8a001c1cd80d706be0e8a170c25f0482096c0d3845b0306124216fc1a7037a079216ec8a10c790b6e391846504b50b1e28c829a83170b1c00340058316001216cc33b000902be05780048127024c00242d792320012169c2d300090086010800481db03b400242d186c20012166c8db000907ce0f980048487090c00242a5854a0012163c72700090b06366800482e305c400242b786ae001215ac66900090ac62098004855f1a4400242a98cb200120bdc17b00090a7e2bc8004843f087c002425784ae00120f5c1eb00090a7645c80048537231c002415782ae001214bc79f00090a4e38b800480eb01d40024291863e0012146c6e900090a0e383800484fb210400242798e2a0012128c2510009041e083800484eb0d74002426f8ba20012135c373000909a6188800484c71f8c00242618ce2001212fc44b00090976357800484b718ec002424187de001211fc69d000908ee3308004839f073c00242318d8e0012110c65f0009085e47f800484270974002421191e20012107c575000900ce0198004817302e400241bd837a0012101c37f000907fe4ae800483eb20e400241f18b0600120f6c7130009079e186800483cb248400241e38da600120edc8e70009075e3fa800483ab1fe400241d38fda00120e3c517000906e63d3800483631cdc002402f805e1aca0d7c46f000906b623b8004835311d400241a7882a00120d2c40b0009059e0b3800482ef05dc002417d82fa00120b5c16b00090686229800482c300bc0b0419f88fa00120cec48b0009065e24380048327101c002418385c600120bac40d000905ce174800482db103c0024169882200120b1c419000905361f98004827309bc002412d88aa001208bc47b0009042e0ba8004820b0b6c00240e785ba001206ac4570009034600283ef08961cdc438800507de112c0ba80d5082a197c17a82e301a1019600283ef00c9035600282cf07de112c0ba863b082a1094171832706e21242068c02b0e71022e3db800480ff0a2c00280990cae022c2da88db000d01e600283ef0446076439c4065882a0b8c0b1405b8bea012e157812c8093240c002402f87f60016025807f000a0124454863500b618cc31c8065005e127403c85f9043a1c444b880a50d4a18f406888690e0616c4318407980960924310404b800a012c03288910091019600280650c42012c03c824b00ca188402d8633005e045c2df4065805e001431c80650bd203441ff84650cee1272032c63f000a140431c80d5086a0ffc002850108ca127406a802f041218e402d8633050a1b2c0ae84e1039608740d0806481ab001402d8633005e138424e821d0b5a01962fc80e70132101202dc00506a6019431080d5016e0d4c4a6805a81ab00141a9806500ff03543104049809201fc31940df86860faa03fc00500920194310807f020a0524017814d01be18f42ef85f881bf037c03fc24d029a16fc085802f020a1d5c0a482850c1201fc15e881282171274002410582160124082814d027217f20a8c893046905361248104821f0eac3da81a90b71042e08585ed0b7d042e1268105800a0124032862081e70c0c3764049800a012431c8875020a03cc002863f0ac617cc24e40f381be0126024815f0496001403cc59b0bf101260af8005009200bc31e85bf00f20e3c0798621021e25d4085410f8b7e19e40fd40f388b20ce4017820d0cf618840028639086a0a8c12d84971176135a03cc04902be00bc31e820d00f200142df802f07be059402185f902da0e04079824103a61c8c0a8800680f300bc1068383000a16fc280802f00f2042c11880f392ea043c3064079829a17e2024c24d0c7a1594002815f0a0201241c7807904262012024c15f0c7a05cc12485b9049205a417b80490cf217fa024c0050aca00bc1c182d90bea102408682ad0092230c27484e301e505a62b2802f041a001422781690bfe0bd43a382470bea0a5420481e300921b3a0b9c63d000a003c0b7c21d12e1057e0af863c82d3113c1c1860b0aca0cd43ed415f801e18fa0a8c46502d104be3c485be809f013c0cf8260823b079c1e1411b8c3a0a9c16c8748821f1d1c16c862681872374154818281770bcc061402f817600bc1248105800a012c31040c3854e047438d80c30851032643d85ca8177001436b8638803713dc13b839a800b043c2fc812f0036032438c8004803718e4002812f0192006c08289150c7a0c3c0a58151023604dc0a282cd009e0cc41d883af07b20cac0a28137009e0cc422e830f09b212141ea82cd076202ec18e835f062e18520a8c45d061e0a1416b82af0c1d035612685be819303242df40bb855e0a1418780d507e213a40a280ba825f04bc31f413f859e0fd41b88426825f041400d82e50ed6083a08cc3a706a9045617288d6821f092400d41058036092401740d3842a0c3c15781d904e2035416b84e90b5e0514131811501a6069c2db40ff85ca0a2446b40d5861e0764157827105f60b5c1dd810f0539033643d85c08193093400dc6210192006c002877b019a0014064801b0c72054406a80ff025e097a07fc64b00b2170206ac63d0c721dac17680ff0c7a0bb43b580c90036041414a81ae819b0014064801b0ef6001431c80cd0192006c06a8119025f11b431f4119914a) (q (ReplayFast.packedGroup 6 0x13fc04288ef0c790216120832702f20a44015407b80b618f431081f708d618c4222875b05de0a84339405b859e0904193817901c9013e02d863d0bf202dc10e8631088a013a02dc32702f20a32027c23302c2007c2b785928063000c00a86330062006625e85f6800709340068039018e18f4005801500062534304874300b5000e006804b06fa01440a98015050a0fc400c82b300f606b401a800301f500e602780150071013e126804f04be00c412085b90bea19e449184fd0bfd013e126816f001a002c0278271029218242dc82dd0afa0ab433c810d0bfd013e138804f0031002e006800b0bf201440428395004e024c0a9821d046a01dc06580a50285021601885f880db0b3c120814105e602bc1bb4031843a04bc018402586fa0824036802500f5002e00a800b0073040c310400b801a052412680850bf2087412f800b0c7a159419c825508ca1f6c1c487230cb616fc30e82a70efd002e12f80390c7e22840054039802a090430985c3054e21cc01c864c814302ec2ff40858142003404282550c7a228431f4085855e013e0f58271009d00e627e82f30d5900360068015023218ca006c0b301ba021400682cf002a09040ed863d021602c40d48197056a0a3c03a86330336038c0168675049616ec111803881c70904125831d0c4616f441782570806001c0c3823081c30a7431e40dd810a005404bc0090c410216124800d016617e410e801501fe09340a8407d80ea0d62039c10502c5019646f863e80a30b3c1a2806480630054319400d8166003401880150c6609040ed80b10c7a22a415d8627010a066c3114031802a003405980090bee22a431384fd002a18cc120825f0ec2248c306827f0062059c0bb8007069e08ac14b403180ea09841e78530801b092412680b301ba0adc0d48197002a014403a88a9001a01c4099831d0ec201f401882370d36057430a80d900e6084c3778017002603e2006c0b3001a037404280150c7a253404b40dd8166097c11d82410372001c12d815d01ba1a3403840dd848213f41a78923052e08ac4324051801a00542fe82d50ca20144042819b0c850346081862c8167005409840b18216096a050c89f0c7d006600a817104120064158404f81b20af40a28137055a013a042c241036901ce05080d9055500860e38019823e074200ac019004202cc00a82f5059e090412f842506e201cc0f2823f032e0c72039c019059e0084120825f0362005405982f50462061c4748297084a125c07b81d50c7a034400380730b3a0c5408a84650c4207dc26184450c61005600c82cf004201d400a8241070e0d1c0f38085103e062a042c01500420e841208019059e02141c3834703ce01d439c80f701a21bbc071885d03ae0792042c347070e0d7c0b283a1017a02c42ce401981ee0084042818101ba0bd400a839103ea003c140824104be03840e9825b047600640b640e184be00541c8831b0d8a001c13e818702ce038206ec01500420a041c880d100ea090427e83470e7216341d0853d0452038c29981d3076e0e8c058c37b01620372042c9470042021400a80f701a201d4125825f053a0f3c0e78155063a06a4296415590a6038c1d04115804201d429640e1878207840624085802a0e1c1a381e70109034615a8020810b090427e86b080cb062412e402182b6019431f80d1045e04540ca80210c7a11ac0aa4021859e00541208327089e0084212842700560bd41c383470e7203840db822d010a1aac1b2835f04f20c740ba8462822b06940ec82cf0482097c0d8811505c2059c474890b09ed06960ec82cf064e113c08ac241084a00540f981b10de2045417a41958f7e08820adc15b0c7d05961a48259058e079c003415b80ca083a0aac67f0c1d052e0a5860e822b242c39c40f7849a0052068c589002902ce0f9801480cb0054125805d82de17e2028c68d02ba096a022c15b073e070407b401580ca18fc2df8045002a02b402882be808b16fc032863f00ea0ad4022800f0302017417381bf0c7a18d417a8621104a03441518099051e06540d28246808b16fc032863f00ea0904454863501661ce431880430c4200340cd863c802b011400a811503aa17040cd85c8822b090412f821d04c608d403b826e808b0ad400a82cf02aa1a240b280450c4600c408a41558482097c0d8822102ae0574474823304360a5a00ac2cf002a01d4120825f0362042c12d8213035207941a4882f031500561678015012e07ea00ac2210216088414980e703a60d2439e8297002a0554377857283f718f40eac2ed03a906fe03a872081a3010c4128099051e08f202ec2b5030201742df818104be03420c0c2930506098c09ac1a9063901762df807504821ce444b805d008607940d4872b0c41034617a80d10302091c3a382a3037e087409a41bf80ea17d42fb82731159060603a85ff03f600c445640d180ea17ec322816510e6188c15388ad04e6184202ec3490706017204bc19b0bf501e615b8075037d019604b829b030201e428d806501a2093a14dc181041f0b3c0b882410b42183c12f85ad05be06c412c800683030b6c04bc15d0216060203cc5bf0482168433c860f0c6a13f41a3820f03b201e427b829b0bf208ac38c8007012e0b32107c6790c6a0d1c27e85a10c1e146c12089710436087427b85f9041e224404c8366825b) (ReplayFast.packedGroup 6 0x340148019001600441d6860e803316fc00c8011003a006c3bd863d03aa004400c80590c7d006e008800d00f2006402c812b003a0b1414a81c8803316fc0068011008600a404c88f90c7a006402f801d030600ac0068099021604b40838025063a064c1a4801b0d8900b601d80e7050605ec18e402980fe0032012c099003a07b40b1817301ae0792010c28f00ea026411e8533048a05d41b3401d803a00b431e401d800a00740ac862080170264021802904220774005816b02fa051c079401d804a0084168800f001a042c00e85bf0086046c151876500530264143401d801a12ec096810b004a16fc021872308ca07b449d823d12ea0072012c0050042003c316800d097616fc09680050e4611940f6893b069900862df88fb002100760ee849c80230014310400d800a093a005c223013200e40fe8245112a08f2002c249049a16fc002887b0bf10016002800b004218fa005c5f9001a17e4005814b000a012a005c24d001619e42df400d90f616fa005c0030fee093431a863d0bf2002c0968005001e032405f80050706000c280801d0c6210f449a80508017001431e85f902921594096894d07060d1c48383e90ee60edc0a6816704f100160028003003a03a2002c63d05ae093401480050016032438c85be8017000c00e86090bf616e400682770f2217fc26f82670efd001631e85f9000a00a431f80d30295001600283530022002a006c6090c0e16e4187879307ae17d41d7803e800b0074014800b001a18f4187845d027204b40b88033055213540b4834106620014031400b8c7a0a140968025003a18f410a800a8053093402e80290062000c07084390932007410f80cd0d1a0cb426284c08063000c03a801d0bf600c401b84c10cde17d2018c2d70c7900a602e8289005a0112005c1710c7a04b400540258006085400e82850272080c0b881d102e6072c01a86550052066200ec24d0492007401285bf0042030400e8563009e01d414181350e5500961248031003a009407f8049029e170a024c01d004a03fc06080318062012400e802501fe013445e4049803a009407f804910f617fa022c8330c790096012802d8fee000a012c63d004a00742b081170e3e15ac144802d01360d6c05a402d8b8616e43aa85ba804b01240168070803b09341248045049a092400e8025021e03aa028c56507ca0fb41d7813d040e20ac26d401d84920074012838f053e085c278834b04d6027201ec39301ce0684121401d849a092401e801d0b96196c304812100490076012801101aa009401e80e7075200742dc821d046614940ae846502c5007600180e7024e1c643be85ff065602a400e80f0808b00940648608807b09240128049002300442fc4025849a092401240379136000a012c0250c12172c01b8090804b00f42fc8025128a0524022863d08d61c8c290804b09be140c11a8613009b01dc00c404584aa0ce42b28465035e067c1f5831d0e4604a2012c0030292011431e843910ce0092022c13904a901061c9808f042d00f603280370c6500ee0b880d5033a01ca01bc157011200660ab80e7003100c62dc802d843a08d403b868d02ba09d200cc27506ce05dc474401583d201aa008c761001b08043294003801a000c00c8249001e01d412082b50162065c0d48011059e02b4028898303660054016800704ae0c7409483bb0d0a00dc06f402d80ea20bc0e940158216090411280408023000c00a800d003218cc10582bb002220c405881d304be01d4120892309ce094a008c00d000600641248015041618cc15d825f0482092c2df802d0c1a248c3a384fd002100b605881d30216097c15a80150482088c06d81f1047a095c04f803080330034001802d008a02b402782cf001e01d41208051003200f415c8685006e0e741de8371063a01341f583e906a20d0c1358309000e059c1094019815a1d9c028825f056a0054007863d0c66013c120803b03fe1a4c23280ad0bee00642fd81d310de111409484c70fa900ee01d80ad0ece0054007863d0c661a4c15a80150c660b3c03a85f7003216440fb82c3052a0eec1d7836c808b0034001802d0089013e03a81970a590116056807504be073c01e82cb0a6100f605682cf00ea0eec055806680771f24036402d801a000c0168015001e18cc31e82bb0c4100c6120826b04c6097c03a827f03ae077c299831d01b60364377800704ca059c0e28219083e139c378402d849a003400182b50b7e00c400a80210136003c31e825f0ac601d40e7824103fe119434480a7005a17ec2fa844503f2030a018c5bf002a008404d8689005a17d43a380a0805b158c2f940218ac601f2001c02100060054124824b00790086001824b002a003400180310c661ec400a86330162097c120810b034e0c8c010863d05b20b3c01d849106e209ec09f86f1084a05fc20b802d05ea05043d083be805b097c120810b004218f416c8257000e089c33f823d03ba09b401685ba807701440a980b104be090408581a706460b3c14581bd063a0a644178045000e025401d4045851602c40858241044a061c0224039810e03d2018c0030062005412480d08063022c0014021864e113c0bc805b067202e4128806e801704e40104003802a17e400186930c65000e006825f001600e40018031016e013c03d863e80b7021402d407b80f6)))) (q (q (ReplayFast.packedGroup 4 0x440b38185079a1cbc0d1401b8c7e17e4346815d0016087400a8109072202f40fa8369109a001c0f2818510de063c19b814a802b008400e863d004a005400886950546075200ac353003600a400a801903ee0b2448485f90d12048c2bf8080802b00a400d801506a60b4c304801910be1a240e18585010100a631e829d004b005431f401b800a000c00a801b0c5a0a7421d862a802b0054010c24b0015005600a801d800603a40f9800a802b005403b86890bf1006e002800b000609a431140158022005400d85f90f221dd426f82330376229200dc011002a006c0058041003a18c200fc019003d0076001843d10920bbc20e8053008d005600881910022006c31e8015000610f409c812d041a0bf4195896510310056005863d027200f4017817102d2015427980150c21006e00588910742251a00cc0b700150036001843903ee11ac3ad82c30202015a005c01102b216fc008800b0036003400c81250eb6057a006c0050032002c008812500361d6c31e82d1003a05e40308765052a0b240f7800d021604b408382a500560c7409483bb03c611940c6401b8006003403c8019005a006c00e82f7022219e432d401b8022002c00e800d0eca0a540d585a10c1d002e00880430032003404c800b0042240400d865b0c3a033c4a4401b8022) (ReplayFast.packedGroup 3 0x14004801b002618f40968016800b00142fb87c70025005e0058003001e04e40b8820d0406031400b86550146072c07781cc8027003c00980110012006e00781030c7a006c0078003020618c421e841d05de007c2b8849e8037002c001817906720e5407e83e502820be2009c0030016003c31e8139025a05c410682030036004c00382390066135c0bc801d004e0e5407e82c105f221bc065837507cd00760078003023e0bac0e683190239004e005800302e2008c00982050331006e002800f012d0056319800f804217e43e3801b0006002c00a810907220da40f2800f0c7a03b4056884d03a60a040fa800700ea)) (q (ReplayFast.packedGroup 2 0x162fc8013000a005a005c019001900260078008800f0aec00a40038872000a002c015001e002c00880090eee000415d81e9022602340028006802f18fc0a585f880271a4c00a4005810607a409d4001801e0044004801b001e00440048005000218f40098179001e080c11c80328027003c0814005801e) (q (ReplayFast.packedGroup 1 0x1d400581f700060b0c14a852d015a11940e984c3025201a2005c005002200240008007015a01d415b852c800b17e4009800100220024002800b0c7d) (ReplayFast.packedGroup 0 0x108005002200240008007015a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479641 : (runProg 6 (evenMask 217) (s2479641,get4 s2479641 0) p2479641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h27 h30 h33 h44 h58 h59 h60 h64 h84 h92 h110 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479641 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1212,(R (R (R Z2563 u49 49) u58 58) u178 178),Z4027⟩,⟨(R (R Z462 u2 2) u9 9),Z1538,Z2793,(R (R Z462 u2 2) u9 9)⟩,⟨(R u7 Z713 7),Z1845,(R u57 Z3106 57),(R u7 Z713 7)⟩,⟨(R u27 Z935 27),Z2222,Z3390,(R u27 Z935 27)⟩⟩,⟨⟨(R u84 Z179 84),(R u57 (R u27 Z1248 27) 57),Z2632,(R u33 Z4065 33)⟩,⟨Z490,(R u27 Z1559 27),Z2833,Z490⟩,⟨Z764,(R u101 Z1934 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z764⟩,⟨Z1054,(R u101 Z2322 101),Z3754,Z1054⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2659,(R u33 Z4101 33)⟩,⟨Z573,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2880 u64 64) u184 184),Z573⟩,⟨Z796,(R Z2059 u103 103),Z3246,Z796⟩,⟨Z1112,Z2418,Z3948,Z1112⟩⟩,⟨⟨(R u71 Z364 71),Z1494,(R u101 Z2745 101),Z4152⟩,⟨(R Z651 u69 69),Z1754,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R Z651 u69 69)⟩,⟨(R (R (R Z887 u2 2) u17 17) u20 20),(R (R Z2164 u110 110) u122 122),Z3305,(R (R (R Z887 u2 2) u17 17) u20 20)⟩,⟨(R u71 Z1165 71),Z2470,Z4001,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u84 Z1219 84),Z2579,Z4032⟩,⟨Z473,Z1542,Z2797,Z473⟩,⟨(R u71 Z733 71),Z1855,(R u121 Z3132 121),(R u71 Z733 71)⟩,⟨(R u84 Z950 84),Z2254,Z3427,(R u84 Z950 84)⟩⟩,⟨⟨(R Z189 u67 67),(R u121 Z1279 121),Z2643,Z4073⟩,⟨(R u27 Z503 27),Z1568,Z2839,(R u27 Z503 27)⟩,⟨Z772,(R Z1957 u110 110),Z3193,Z772⟩,⟨Z1062,Z2345,Z3824,Z1062⟩⟩,⟨⟨(R u71 Z320 71),(R u92 (R u84 Z1431 84) 92),Z2676,Z4110⟩,⟨(R u92 Z592 92),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2887,(R u92 Z592 92)⟩,⟨Z800,(R u121 Z2096 121),Z3259,Z800⟩,⟨Z1123,(R Z2430 u103 103),Z3956,Z1123⟩⟩,⟨⟨Z386,Z1498,Z2766,Z4157⟩,⟨(R (R Z675 u30 30) u142 142),Z1758,(R u121 Z2938 121),(R (R Z675 u30 30) u142 142)⟩,⟨Z895,(R (R Z2169 u110 110) u122 122),(R Z3316 u124 124),Z895⟩,⟨(R u71 Z1172 71),(R Z2484 u110 110),Z4010,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1224,(R Z2589 u122 122),Z4053⟩,⟨Z481,Z1546,Z2802,Z481⟩,⟨(R u71 Z742 71),Z1868,(R u121 Z3142 121),(R u71 Z742 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2262,Z3493,(R u92 (R u84 Z1007 84) 92)⟩⟩,⟨⟨Z284,Z1296,Z2647,(R u33 Z4079 33)⟩,⟨Z526,Z1588,Z2850,Z526⟩,⟨Z778,Z2030,(R (R Z3207 u110 110) u122 122),Z778⟩,⟨(R Z1072 u69 69),Z2388,Z3867,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1469 u30 30) u157 157),(R u84 Z2683 84),Z4136⟩,⟨(R (R (R Z625 u5 5) u9 9) u45 45),(R u92 Z1644 92),Z2901,(R (R (R Z625 u5 5) u9 9) u45 45)⟩,⟨Z805,(R u121 Z2109 121),Z3263,Z805⟩,⟨Z1128,Z2435,Z3964,Z1128⟩⟩,⟨⟨(R u65 Z424 65),Z1529,Z2781,Z4167⟩,⟨Z699,(R Z1763 u97 97),(R u121 Z2942 121),Z699⟩,⟨(R u84 Z903 84),(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),Z3359,(R u84 Z903 84)⟩,⟨Z1184,(R u121 Z2519 121),Z4015,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1228,(R Z2593 u122 122),Z4059⟩,⟨Z485,Z1555,Z2811,Z485⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),(R u121 Z3150 121),(R u71 Z751 71)⟩,⟨(R u84 Z1019 84),(R Z2273 u124 124),Z3545,(R u84 Z1019 84)⟩⟩,⟨⟨Z289,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u60 Z2652 60),(R u33 Z4091 33)⟩,⟨Z547,(R Z1600 u91 91),(R Z2858 u103 103),Z547⟩,⟨Z788,Z2054,(R (R (R Z3232 u59 59) u64 64) u191 191),Z788⟩,⟨Z1080,Z2411,Z3942,Z1080⟩⟩,⟨⟨(R u7 Z344 7),Z1479,(R u84 Z2692 84),Z4143⟩,⟨Z635,Z1749,Z2909,Z635⟩,⟨(R u65 Z851 65),(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),Z3298,(R u65 Z851 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3974,(R u7 Z1139 7)⟩⟩,⟨⟨Z452,Z1533,Z2788,Z452⟩,⟨(R Z703 u110 110),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z3036 121),(R Z703 u110 110)⟩,⟨Z907,Z2218,Z3384,Z907⟩,⟨Z1198,(R u121 Z2532 121),(R u33 Z4020 33),Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u84 Z1213 84),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z4028⟩,⟨Z467,Z1539,Z2794,Z467⟩,⟨(R u7 Z714 7),Z1846,(R u57 Z3112 57),(R u7 Z714 7)⟩,⟨(R (R (R Z940 u3 3) u17 17) u20 20),Z2250,Z3413,(R (R (R Z940 u3 3) u17 17) u20 20)⟩⟩,⟨⟨(R u84 Z181 84),(R u121 Z1268 121),Z2637,Z4067⟩,⟨Z491,(R u27 Z1560 27),Z2834,Z491⟩,⟨Z768,(R u101 Z1937 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z768⟩,⟨Z1056,(R Z2325 u110 110),Z3756,Z1056⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u60 Z2661 60),Z4105⟩,⟨(R u92 Z584 92),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2881 u64 64) u184 184),(R u92 Z584 92)⟩,⟨Z797,(R Z2060 u103 103),Z3247,Z797⟩,⟨Z1116,Z2420,Z3951,Z1116⟩⟩,⟨⟨(R u71 Z367 71),Z1495,Z2748,Z4153⟩,⟨Z652,Z1755,(R u121 Z2935 121),Z652⟩,⟨(R u84 Z891 84),(R (R Z2166 u110 110) u122 122),Z3306,(R u84 Z891 84)⟩,⟨(R u71 Z1167 71),Z2480,(R u33 Z4003 33),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u84 Z1220 84),Z2580,Z4033⟩,⟨Z476,Z1543,Z2798,Z476⟩,⟨(R u71 Z736 71),Z1865,(R u121 Z3136 121),(R u71 Z736 71)⟩,⟨(R (R Z969 u67 67) u91 91),Z2256,Z3446,(R (R Z969 u67 67) u91 91)⟩⟩,⟨⟨Z247,(R u121 Z1280 121),Z2644,Z4075⟩,⟨(R u27 Z512 27),Z1581,Z2841,(R u27 Z512 27)⟩,⟨Z774,Z2011,Z3199,Z774⟩,⟨Z1064,Z2348,Z3825,Z1064⟩⟩,⟨⟨(R u71 Z321 71),(R u92 (R u84 Z1434 84) 92),(R u84 Z2677 84),Z4112⟩,⟨Z594,(R u92 Z1633 92),Z2888,Z594⟩,⟨Z802,(R u121 Z2100 121),Z3260,Z802⟩,⟨Z1124,(R Z2432 u103 103),Z3958,Z1124⟩⟩,⟨⟨(R u65 Z415 65),Z1499,Z2768,Z4158⟩,⟨Z681,(R Z1760 u97 97),(R u121 Z2939 121),Z681⟩,⟨Z899,Z2170,Z3328,Z899⟩,⟨(R u71 Z1175 71),(R Z2485 u110 110),Z4011,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u84 Z1225 84),Z2590,Z4056⟩,⟨Z482,Z1547,Z2803,Z482⟩,⟨(R u71 Z745 71),Z1869,(R u121 Z3143 121),(R u71 Z745 71)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2264,Z3495,(R u92 (R u84 Z1011 84) 92)⟩⟩,⟨⟨Z285,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2648,(R u33 Z4085 33)⟩,⟨(R (R Z540 u67 67) u91 91),Z1589,(R Z2855 u103 103),(R (R Z540 u67 67) u91 91)⟩,⟨Z780,Z2049,(R (R Z3209 u110 110) u122 122),Z780⟩,⟨(R Z1073 u69 69),(R (R Z2406 u39 39) u45 45),Z3868,(R Z1073 u69 69)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1470 u30 30) u157 157),Z2685,Z4138⟩,⟨Z628,(R u92 Z1651 92),Z2906,Z628⟩,⟨Z809,Z2117,Z3292,Z809⟩,⟨(R u7 Z1132 7),Z2439,Z3965,(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z430 65),Z1530,Z2783,(R u65 Z430 65)⟩,⟨(R Z700 u110 110),Z1799,(R u121 Z2943 121),(R Z700 u110 110)⟩,⟨(R u84 Z904 84),(R (R (R (R Z2195 u35 35) u44 44) u59 59) u171 171),Z3372,(R u84 Z904 84)⟩,⟨Z1191,(R u121 Z2523 121),Z4016,Z1191⟩⟩⟩,⟨⟨⟨Z87,Z1235,Z2594,Z4061⟩,⟨Z486,Z1556,Z2813,Z486⟩,⟨Z758,(R u101 Z1901 101),Z3158,Z758⟩,⟨Z1023,(R Z2274 u124 124),Z3548,Z1023⟩⟩,⟨⟨Z290,(R u92 Z1315 92),Z2653,(R u33 Z4093 33)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1604 u91 91),Z2859,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z791,Z2055,(R (R (R Z3233 u59 59) u64 64) u191 191),Z791⟩,⟨Z1089,Z2412,Z3944,Z1089⟩⟩,⟨⟨(R u71 Z361 71),Z1485,(R u101 Z2729 101),Z4145⟩,⟨Z644,Z1750,Z2910,Z644⟩,⟨Z859,(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),Z3299,Z859⟩,⟨(R u7 Z1148 7),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3978,(R u7 Z1148 7)⟩⟩,⟨⟨Z453,Z1534,Z2790,Z453⟩,⟨(R Z704 u110 110),Z1818,(R u121 Z3037 121),(R Z704 u110 110)⟩,⟨Z908,Z2219,Z3385,Z908⟩,⟨Z1202,Z2541,Z4022,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u84 Z1215 84),(R (R (R Z2567 u34 34) u58 58) u178 178),Z4029⟩,⟨Z470,Z1540,Z2795,Z470⟩,⟨(R u7 Z723 7),Z1849,(R u57 Z3118 57),(R u7 Z723 7)⟩,⟨(R u84 Z944 84),Z2251,Z3415,(R u84 Z944 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u121 Z1270 121),Z2641,Z4070⟩,⟨Z493,(R u27 Z1565 27),Z2836,Z493⟩,⟨Z770,(R u101 Z1938 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z770⟩,⟨Z1058,Z2341,Z3757,Z1058⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u60 Z2664 60),Z4106⟩,⟨(R u92 Z586 92),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2884 u64 64) u184 184),(R u92 Z586 92)⟩,⟨Z798,(R Z2061 u103 103),Z3257,Z798⟩,⟨Z1121,Z2421,Z3952,Z1121⟩⟩,⟨⟨(R u71 Z368 71),Z1496,Z2753,Z4154⟩,⟨Z653,Z1756,(R u121 Z2936 121),Z653⟩,⟨(R u84 Z892 84),(R Z2167 u122 122),Z3310,(R u84 Z892 84)⟩,⟨(R u71 Z1169 71),(R Z2482 u110 110),Z4005,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u84 Z1221 84),Z2586,Z4050⟩,⟨Z477,Z1544,Z2799,Z477⟩,⟨(R u71 Z739 71),Z1866,(R u121 Z3137 121),(R u71 Z739 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2258,Z3469,(R u92 (R u84 Z1001 84) 92)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u38 38),(R Z1282 u91 91),Z2645,Z4077⟩,⟨(R (R Z515 u3 3) u9 9),Z1582,Z2843,(R (R Z515 u3 3) u9 9)⟩,⟨Z775,Z2028,(R (R Z3205 u110 110) u122 122),Z775⟩,⟨Z1067,(R (R Z2353 u38 38) u45 45),Z3854,Z1067⟩⟩,⟨⟨(R u71 Z330 71),(R u92 (R u84 Z1437 84) 92),Z2679,Z4132⟩,⟨Z599,(R u92 Z1638 92),Z2890,Z599⟩,⟨Z803,(R u121 Z2102 121),Z3261,Z803⟩,⟨Z1125,(R Z2433 u103 103),Z3961,Z1125⟩⟩,⟨⟨(R u65 Z418 65),Z1527,Z2771,Z4163⟩,⟨Z690,(R Z1761 u97 97),(R u121 Z2940 121),Z690⟩,⟨(R u84 Z901 84),(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),Z3353,(R u84 Z901 84)⟩,⟨Z1177,(R Z2487 u110 110),Z4012,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u84 Z1226 84),(R Z2591 u122 122),Z4057⟩,⟨Z483,Z1553,Z2805,Z483⟩,⟨(R u71 Z746 71),Z1870,(R u121 Z3144 121),(R u71 Z746 71)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2267,Z3501,(R u92 (R u84 Z1014 84) 92)⟩⟩,⟨⟨Z287,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u60 Z2649 60),(R u33 Z4087 33)⟩,⟨(R (R Z544 u67 67) u91 91),Z1594,(R Z2856 u103 103),(R (R Z544 u67 67) u91 91)⟩,⟨Z785,Z2051,(R (R Z3210 u110 110) u122 122),Z785⟩,⟨(R Z1075 u69 69),(R (R Z2408 u39 39) u45 45),Z3872,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 Z342 7),Z1474,(R u84 Z2686 84),Z4140⟩,⟨Z631,Z1652,Z2907,Z631⟩,⟨(R u65 Z845 65),(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z3293,(R u65 Z845 65)⟩,⟨(R u7 Z1135 7),Z2450,(R u33 Z3966 33),(R u7 Z1135 7)⟩⟩,⟨⟨Z436,Z1531,Z2784,Z436⟩,⟨(R Z701 u110 110),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2944 121),(R Z701 u110 110)⟩,⟨(R u84 Z905 84),Z2214,Z3373,(R u84 Z905 84)⟩,⟨Z1196,(R u121 Z2525 121),Z4018,Z1196⟩⟩⟩,⟨⟨⟨Z141,(R u57 (R u27 Z1239 27) 57),(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),Z4063⟩,⟨Z487,Z1557,Z2815,Z487⟩,⟨Z759,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3166,Z759⟩,⟨(R (R (R Z1046 u5 5) u17 17) u53 53),(R u101 Z2317 101),Z3613,(R (R (R Z1046 u5 5) u17 17) u53 53)⟩⟩,⟨⟨Z291,(R Z1339 u122 122),(R u60 Z2655 60),(R u33 Z4095 33)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1606,Z2862,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z794,Z2056,(R (R (R Z3234 u59 59) u64 64) u191 191),Z794⟩,⟨(R (R Z1100 u30 30) u150 150),Z2414,Z3945,(R (R Z1100 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z362 71),Z1487,(R u101 Z2736 101),Z4149⟩,⟨(R Z646 u69 69),Z1752,Z2911,(R Z646 u69 69)⟩,⟨Z864,Z2145,Z3300,Z864⟩,⟨(R u71 Z1158 71),Z2467,Z3979,(R u71 Z1158 71)⟩⟩,⟨⟨Z456,Z1535,Z2791,Z456⟩,⟨(R u7 Z707 7),(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),(R u121 Z3039 121),(R u7 Z707 7)⟩,⟨Z910,Z2220,Z3386,Z910⟩,⟨(R Z1205 u20 20),Z2554,Z4025,(R Z1205 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1217,Z2573,Z4030⟩,⟨Z472,Z1541,Z2796,Z472⟩,⟨(R u7 Z725 7),Z1852,(R (R Z3129 u45 45) u53 53),(R u7 Z725 7)⟩,⟨(R u84 Z947 84),Z2253,Z3425,(R u84 Z947 84)⟩⟩,⟨⟨(R u84 Z187 84),(R u121 Z1271 121),Z2642,Z4071⟩,⟨(R u27 Z499 27),(R u27 Z1566 27),Z2837,(R u27 Z499 27)⟩,⟨Z771,(R u101 Z1941 101),Z3186,Z771⟩,⟨Z1060,Z2342,Z3823,Z1060⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2674,Z4108⟩,⟨(R u92 Z591 92),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2885 u64 64) u184 184),(R u92 Z591 92)⟩,⟨Z799,(R u121 Z2093 121),Z3258,Z799⟩,⟨Z1122,Z2427,Z3954,Z1122⟩⟩,⟨⟨(R u71 Z369 71),Z1497,Z2764,Z4156⟩,⟨(R (R Z673 u30 30) u142 142),Z1757,(R u121 Z2937 121),(R (R Z673 u30 30) u142 142)⟩,⟨(R u84 Z894 84),(R (R Z2168 u110 110) u122 122),(R Z3315 u124 124),(R u84 Z894 84)⟩,⟨(R u71 Z1171 71),(R Z2483 u110 110),Z4009,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1223,(R Z2588 u122 122),(R u33 Z4051 33)⟩,⟨Z479,Z1545,Z2801,Z479⟩,⟨(R u71 Z740 71),Z1867,(R u121 Z3138 121),(R u71 Z740 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2260,Z3472,(R u92 (R u84 Z1004 84) 92)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),Z1288,Z2646,Z4078⟩,⟨Z523,Z1583,Z2847,Z523⟩,⟨Z777,Z2029,(R Z3206 u122 122),Z777⟩,⟨(R Z1070 u69 69),Z2382,Z3866,(R Z1070 u69 69)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u92 (R Z1443 u91 91) 92) u124 124),(R u84 Z2680 84),Z4134⟩,⟨(R (R (R Z621 u5 5) u9 9) u45 45),Z1642,Z2893,(R (R (R Z621 u5 5) u9 9) u45 45)⟩,⟨Z804,(R u121 Z2106 121),Z3262,Z804⟩,⟨Z1127,(R Z2434 u103 103),Z3962,Z1127⟩⟩,⟨⟨(R u65 Z421 65),Z1528,Z2780,Z4164⟩,⟨Z695,(R Z1762 u97 97),(R u121 Z2941 121),Z695⟩,⟨(R u84 Z902 84),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3357,(R u84 Z902 84)⟩,⟨Z1182,(R u121 Z2516 121),Z4013,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u84 Z1227 84),(R Z2592 u122 122),Z4058⟩,⟨Z484,(R u27 Z1554 27),Z2806,Z484⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),(R u121 Z3149 121),(R u71 Z749 71)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z2272 u124 124),Z3522,(R u92 (R u84 Z1016 84) 92)⟩⟩,⟨⟨Z288,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2650,(R u33 Z4089 33)⟩,⟨Z546,Z1595,(R Z2857 u103 103),Z546⟩,⟨Z787,Z2053,Z3211,Z787⟩,⟨Z1076,Z2409,Z3939,Z1076⟩⟩,⟨⟨(R u7 Z343 7),Z1476,(R u84 Z2689 84),Z4141⟩,⟨Z632,Z1656,Z2908,Z632⟩,⟨(R u65 Z849 65),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3294,(R u65 Z849 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3973,(R u7 Z1137 7)⟩⟩,⟨⟨Z440,Z1532,Z2786,Z440⟩,⟨(R Z702 u110 110),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R u121 Z2945 121) u122 122),(R Z702 u110 110)⟩,⟨(R u84 Z906 84),Z2217,Z3382,(R u84 Z906 84)⟩,⟨Z1197,(R u121 Z2529 121),Z4019,Z1197⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),(R u57 Z1242 57),(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),Z4064⟩,⟨Z488,(R u27 Z1558 27),(R (R Z2830 u39 39) u53 53),Z488⟩,⟨Z761,(R u101 Z1932 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z761⟩,⟨Z1051,(R u101 Z2320 101),Z3743,Z1051⟩⟩,⟨⟨Z293,(R u27 Z1358 27),(R u60 Z2658 60),(R u33 Z4099 33)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1614,Z2863,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z795,Z2057,Z3245,Z795⟩,⟨Z1104,Z2415,(R u33 Z3946 33),Z1104⟩⟩,⟨⟨(R u71 Z363 71),Z1490,(R u101 Z2742 101),Z4151⟩,⟨(R Z647 u69 69),Z1753,(R u57 Z2925 57),(R Z647 u69 69)⟩,⟨Z882,Z2158,Z3304,Z882⟩,⟨(R u71 Z1163 71),Z2468,Z3999,(R u71 Z1163 71)⟩⟩,⟨⟨Z459,Z1536,Z2792,Z459⟩,⟨(R u7 Z710 7),(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),Z3105,(R u7 Z710 7)⟩,⟨Z917,Z2221,Z3388,Z917⟩,⟨(R u84 Z1209 84),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z4026,(R u84 Z1209 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479641 ok2479641)
