import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2287146 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100066832859176) (lf 155653) (lf 155653)) (lf 123705863905425) (lf 106115691389089) (lf 7047274537)) (node (node (lf 95117487743109) (lf 12885721152) (lf 95117487743109) (lf 95117487743109)) (lf 57727112241189) (lf 1925315) (lf 811091)) (node (lf 10537345173) (lf 11745452199) (lf 122609976533143) (lf 3162383)) (node (lf 120409073868947) (lf 106115288719529) (lf 140202833862815) (lf 3277151))) (node (node (node (lf 1409359877) (lf 13087637548) (lf 1409359877) (lf 1409359877)) (lf 93469629776035) (lf 55530505183301) (lf 8255299691)) (node (node (lf 1302673) (lf 126457259802696) (lf 1302673) (lf 1302673)) (lf 8560081976655523119240) (lf 15906611405) (lf 1007707)) (node (lf 118207768879251) (lf 11215841098488869093392) (lf 5973286937) (lf 3244315)) (node (lf 990879889489035404) (lf 12752216218) (lf 436900846807679008) (lf 11275395112))) (node (node (node (lf 1122439) (lf 14362001460) (lf 1122439) (lf 1122439)) (lf 55528357404677) (lf 8486466157489704943750) (lf 1957999)) (node (node (lf 2951695242168969035784) (lf 15033204832) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1053937981860438178) (lf 12396576851988690042896) (lf 572024230805094462)) (node (lf 48930482233365) (lf 11879653521) (lf 6241869851) (lf 3309873)) (node (lf 14966595743) (lf 69823216705583) (lf 6778806307) (lf 92369177608216))) (node (node (node (lf 84122371432581) (lf 105565599039546) (lf 84122371432581) (lf 84122371432581)) (lf 10846928735012546469922) (lf 8560226109437932765320) (lf 15906709713)) (node (lf 5570224147) (lf 1062946280693907620) (lf 1810649) (lf 141304291655872)) (node (lf 7969714099905612644488) (lf 1499191) (lf 1826911) (lf 3244363)) (node (lf 10625612834976808763408) (lf 105015911309487) (lf 4353927054535982596166) (lf 11544002604)))) (node (node (node (node (lf 1106053) (lf 109962437656616) (lf 1106053) (lf 1106053)) (lf 8265006124671624741008) (lf 141300197695665) (lf 57731139051561)) (node (node (lf 112711552835717) (lf 1597519) (lf 112711552835717) (lf 112711552835717)) (lf 468396903785332744) (lf 5436448837) (lf 1040503)) (node (lf 1237015) (lf 16040452263) (lf 118761685827734) (lf 3293455)) (node (lf 88521223397525) (lf 105565532897448) (lf 9371954918371161194702) (lf 3244397))) (node (node (node (lf 2483200005) (lf 117659287601196) (lf 2483200005) (lf 2483200005)) (lf 55528088969251) (lf 13758963909) (lf 16040943787)) (node (node (lf 1433735) (lf 15033172047) (lf 1433735) (lf 1433735)) (lf 1400875) (lf 663631) (lf 8523833403)) (node (lf 100615985488019) (lf 11879702701) (lf 123709622509769) (lf 3244321)) (node (lf 4228128799) (lf 35738356244535) (lf 123710025113761) (lf 12483354682))) (node (node (node (lf 1122313) (lf 17046683700) (lf 1122313) (lf 1122313)) (lf 95119098552483) (lf 3837319128084159971396) (lf 13503584176538449985582)) (node (node (lf 14026940553) (lf 17046683748) (lf 14026940553) (lf 14026940553)) (lf 59926403964965) (lf 114912724066449) (lf 141304358887615)) (node (lf 396334361072533512) (lf 3959857203) (lf 14832853147) (lf 3277119)) (node (lf 12819095703) (lf 96111964126363120197550110) (lf 59930162520101) (lf 102264782405656))) (node (node (node (lf 110512261111941) (lf 13893058618) (lf 110512261111941) (lf 110512261111941)) (lf 127004935774371) (lf 647245) (lf 1153052362330144976)) (node (lf 10403094675) (lf 1062946280693858444) (lf 14832672917) (lf 3227907)) (node (lf 7969822190145161560200) (lf 279253416822489110) (lf 53332690001951) (lf 3178833)) (node (lf 106113677910173) (lf 140200551866527) (lf 131407277777095) (lf 12886179904)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 3422855203) (lf 1153027620231119024) (lf 128108608430249)) (node (node (lf 253969) (lf 1597540) (lf 253969) (lf 253969)) (lf 128104447402149) (lf 7315497029) (lf 8523800679)) (node (lf 47830836387863) (lf 26941189365801) (lf 6510288983) (lf 3227925)) (node (lf 121506572230797) (lf 1531963) (lf 1843297) (lf 3285391))) (node (node (node (lf 11074084997) (lf 139649520484396) (lf 11074084997) (lf 11074084997)) (lf 29140078370853) (lf 1630279) (lf 7315742765)) (node (node (lf 927837191354318982) (lf 15435874383) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736881380318601250) (lf 1712335) (lf 999532)) (node (lf 7895918115861830975622) (lf 106114751766697) (lf 15101272217) (lf 3211559)) (node (lf 6375596059) (lf 35738356211759) (lf 9445746397716005191888) (lf 1105999))) (node (node (node (lf 40134925950981) (lf 109963377180726) (lf 40134925950981) (lf 40134925950981)) (lf 1368103) (lf 114912455614661) (lf 17114718439)) (node (lf 7674638256168252833928) (lf 486415151055273996) (lf 123709085524113) (lf 140754603065534)) (node (lf 88520954929289) (lf 3691405347) (lf 6510321755) (lf 3195205)) (node (lf 1318945) (lf 106115691405487) (lf 486445941139456036) (lf 10201194520))) (node (node (node (lf 110512261243017) (lf 126456320278586) (lf 110512261243017) (lf 110512261243017)) (lf 127005875298467) (lf 1486246157188972620) (lf 1153052362061512880)) (node (lf 29138736029715) (lf 4228259887) (lf 52232641470487) (lf 3293443)) (node (lf 87421711769747) (lf 531458844581478422) (lf 105784551419033653416149022) (lf 3227987)) (node (lf 123708011454623) (lf 9371810785588483047582) (lf 127558852591782) (lf 1695900)))) (node (node (node (node (lf 1597603) (lf 11543150636) (lf 1597603) (lf 1597603)) (lf 3615787041520735256611) (lf 1153027619828400288) (lf 7449976939)) (node (node (lf 647199) (lf 13893173320) (lf 647199) (lf 647199)) (lf 128104984289445) (lf 14832771277) (lf 7986798647)) (node (lf 10256632915856673923090) (lf 26941055115281) (lf 5973401625) (lf 3227927)) (node (lf 8117288054694580748428) (lf 4501284809600976371738) (lf 53332555735073) (lf 3187075))) (node (node (node (lf 13221601413) (lf 1597492) (lf 13221601413) (lf 13221601413)) (lf 55528894308389) (lf 1468229559387799623) (lf 13429720636300764741676)) (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 1712209) (lf 2089087)) (node (lf 48929945346069) (lf 12953460909) (lf 1794139) (lf 3195179)) (node (lf 3468267126628559306774) (lf 69823350956063) (lf 9445746397715736690848) (lf 1106020))) (node (node (node (lf 40134926082057) (lf 123157516910646) (lf 40134926082057) (lf 40134926082057)) (lf 56628003282983) (lf 128107668906183) (lf 140203773452463)) (node (lf 3422724115) (lf 95119232770189) (lf 6107619411) (lf 17249067233)) (node (lf 119309428007063) (lf 3557179428) (lf 14832853149) (lf 3227975)) (node (lf 35736342700049) (lf 106115691372703) (lf 1892455) (lf 10201366552))) (node (node (node (lf 1155085) (lf 12885549120) (lf 1155085) (lf 1155085)) (lf 8486322024707295297670) (lf 1925325) (lf 974899)) (node (lf 86321931657363) (lf 4228243495) (lf 4353827965996922093590) (lf 3211529)) (node (lf 120409073885339) (lf 104465954168982) (lf 140202833862875) (lf 3277149)) (node (lf 106113677893777) (lf 4362584096) (lf 7047274597) (lf 15436316774))))) (node (node (node (node (node (lf 286725) (lf 102265856147496) (lf 286725) (lf 286725)) (lf 123708011454617) (lf 141300197744825) (lf 57731273269289)) (node (node (lf 95118293082253) (lf 126456722931776) (lf 95118293082253) (lf 95118293082253)) (lf 26940786647049) (lf 1925339) (lf 811059)) (node (lf 10268876933) (lf 12819226795) (lf 122060287959238) (lf 3211535)) (node (lf 981871590655615122) (lf 106115288719513) (lf 140202699612375) (lf 3318163))) (node (node (node (lf 2483101701) (lf 109962706092076) (lf 2483101701) (lf 2483101701)) (lf 1351717) (lf 55530236715013) (lf 7449960491)) (node (node (lf 1433745) (lf 139651399532616) (lf 1433745) (lf 1433745)) (lf 8560118005452542083208) (lf 14832738445) (lf 1007675)) (node (lf 100615985504407) (lf 11215908654132681342992) (lf 15101272279) (lf 3277083)) (node (lf 1302559) (lf 104466155389082) (lf 436899747296051232) (lf 11543830572))) (node (node (node (lf 1237127) (lf 15033172020) (lf 1237127) (lf 1237127)) (lf 55528894275589) (lf 1646665) (lf 69826438324327)) (node (node (lf 9731940489) (lf 126458870415456) (lf 9731940489) (lf 9731940489)) (lf 1053944579064422562) (lf 12396644407632502292496) (lf 572024230804963390)) (node (lf 396334361072549908) (lf 12953460881) (lf 6376087635) (lf 3326257)) (node (lf 10671579287) (lf 69823216705567) (lf 7181492323) (lf 94568200896536))) (node (node (node (lf 92918464454789) (lf 13087752250) (lf 92918464454789) (lf 92918464454789)) (lf 10847144907794660253730) (lf 8560262138234951729288) (lf 17248886993)) (node (lf 5570256915) (lf 8707655931444491223180) (lf 1777861) (lf 3162371)) (node (lf 7969822190145161576596) (lf 34638307680279) (lf 53332690034775) (lf 3260747)) (node (lf 10625756950164884619280) (lf 105015911309471) (lf 4353927054535982596134) (lf 1278004)))) (node (node (node (node (lf 1204357) (lf 11274936360) (lf 1204357) (lf 1204357)) (lf 1335331) (lf 141300197695649) (lf 7047028777)) (node (node (lf 112711552966797) (lf 1695939) (lf 112711552966797) (lf 112711552966797)) (lf 468400752277372936) (lf 6241787981) (lf 974951)) (node (lf 30238247673875) (lf 16040583343) (lf 122060220711062) (lf 3326223)) (node (lf 88521223397517) (lf 105565532897432) (lf 8265145767599913156766) (lf 3342701))) (node (node (node (lf 4630683653) (lf 123156845821996) (lf 4630683653) (lf 4630683653)) (lf 29140078338083) (lf 13490495621) (lf 130857723322538)) (node (node (lf 1433759) (lf 15034081376) (lf 1433759) (lf 1433759)) (lf 58827831877675) (lf 647239) (lf 8255266875)) (node (lf 118209782145171) (lf 106114751783081) (lf 123709622509721) (lf 3178789)) (node (lf 6375612447) (lf 35738356244527) (lf 141302345490593) (lf 12886007872))) (node (node (node (lf 13745036271621) (lf 102266795671606) (lf 13745036271621) (lf 13745036271621)) (lf 95119098552453) (lf 3837319124235667931144) (lf 16040943847)) (node (node (lf 11879587985) (lf 139653412798566) (lf 11879587985) (lf 11879587985)) (lf 59926672416805) (lf 15101206733) (lf 141304358756543)) (node (lf 88520954929301) (lf 3557187619) (lf 14967070875) (lf 3326271)) (node (lf 14966579351) (lf 96114251527134608856825886) (lf 59930430971941) (lf 105563317338136))) (node (node (node (lf 92919001391241) (lf 117660227125306) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 745551) (lf 1153052362330144944)) (node (lf 10403111059) (lf 1433647) (lf 120960776175764) (lf 3252619)) (node (lf 1269787) (lf 531458844581576742) (lf 69825498701855) (lf 3211601)) (node (lf 123705863954589) (lf 140200551833775) (lf 130857454854342) (lf 1597596)))) (node (node (node (node (lf 1335431) (lf 11275108392) (lf 1335431) (lf 1335431)) (lf 6644080675) (lf 1153027620231119008) (lf 15638012073)) (node (node (lf 385041) (lf 15436636262) (lf 385041) (lf 385041)) (lf 101716168335497) (lf 7315628109) (lf 8523800663)) (node (lf 47832447000599) (lf 35737416622125) (lf 53332287348761) (lf 3277077)) (node (lf 121506840682637) (lf 549473243359494186) (lf 53332690051153) (lf 3309935))) (node (node (node (lf 13221568645) (lf 12214255668) (lf 13221568645) (lf 13221568645)) (lf 24741763391493) (lf 56630687899719) (lf 7315693645)) (node (node (lf 1187857) (lf 15436734566) (lf 1187857) (lf 1187857)) (lf 96218878664867) (lf 1695943) (lf 999516)) (node (lf 7896026205551422750854) (lf 97318390276241) (lf 14564270233) (lf 3227943)) (node (lf 4228112407) (lf 35738356211743) (lf 8302034753247350751392) (lf 1695879))) (node (node (node (lf 22541666230281) (lf 12214460470) (lf 22541666230281) (lf 22541666230281)) (lf 30239321546787) (lf 119310502125765) (lf 16040911023)) (node (lf 1204243) (lf 97318390292645) (lf 14027399313) (lf 140754602934462)) (node (lf 119307817394327) (lf 3691405331) (lf 6510321741) (lf 3227973)) (node (lf 35736342749209) (lf 106115691405471) (lf 468429893160960036) (lf 13892780056))) (node (node (node (lf 6198790635083801870468) (lf 139650460008506) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875364007) (lf 1695949) (lf 1153051262549885104)) (node (lf 29138736029701) (lf 7449485359) (lf 47834326425623) (lf 3326211)) (node (lf 102815008792731) (lf 105015642742935) (lf 105785658228184424664121374) (lf 3277139)) (node (lf 88521223381137) (lf 1581121) (lf 1071984270166769830) (lf 14362574934)))) (node (node (node (node (lf 873787397950718084) (lf 100067101294636) (lf 873787397950718084) (lf 873787397950718084)) (lf 11208532131) (lf 1614019) (lf 7315742819)) (node (node (lf 647215) (lf 117661166649416) (lf 647215) (lf 647215)) (lf 128105521160357) (lf 15906513101) (lf 7986667575)) (node (lf 10256777044239291965458) (lf 35737416605713) (lf 6510288969) (lf 3277079)) (node (lf 990879889489084564) (lf 105015911211163) (lf 436900847076180048) (lf 3219847))) (node (node (node (lf 11074183301) (lf 13422362676) (lf 11074183301) (lf 11074183301)) (lf 55528088969221) (lf 127008023060679) (lf 15906726061)) (node (node (lf 3288604689) (lf 14362116182) (lf 3288604689) (lf 3288604689)) (lf 129205167038635) (lf 53331750395977) (lf 69827243663423)) (node (lf 18143619768329) (lf 11879686289) (lf 6376104027) (lf 3309867)) (node (lf 10805829787) (lf 34638576148527) (lf 9445746396616225063072) (lf 15436144742))) (node (node (node (lf 9740061028098951421956) (lf 12214632502) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 56628540153895) (lf 114912455598217) (lf 17248936169)) (node (lf 5570207763) (lf 130303739125925) (lf 5839151123) (lf 17249067201)) (node (lf 119309428072601) (lf 3557179412) (lf 15101305037) (lf 3342663)) (node (lf 53328528744465) (lf 140200686117047) (lf 61029942616135) (lf 126454038577176))) (node (node (node (lf 1207006482650996740) (lf 13893107776) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1384489) (lf 1794255) (lf 1007715)) (node (lf 10268876947) (lf 7449468967) (lf 4353854988144777674774) (lf 3227913)) (node (lf 102815008776339) (lf 101167352037526) (lf 123710025195679) (lf 3342685)) (node (lf 123705863938193) (lf 35738289045536) (lf 57731273498697) (lf 17046929534))))) (node (node (node (node (node (lf 286739) (lf 105564391079976) (lf 286739) (lf 286739)) (lf 123708011454609) (lf 141300197744817) (lf 7047258185)) (node (node (lf 112711552868493) (lf 139650862661696) (lf 112711552868493) (lf 112711552868493)) (lf 216195324652584968) (lf 1053962173398220994) (lf 679987)) (node (lf 10537312389) (lf 16040452267) (lf 999917878962077846) (lf 3244303)) (node (lf 981886983952629915) (lf 101717107875993) (lf 140202699612319) (lf 3309923))) (node (node (node (lf 4630585349) (lf 11543371820) (lf 4630585349) (lf 4630585349)) (lf 24741763391523) (lf 1459208065542299652) (lf 16040960235)) (node (node (lf 1695889) (lf 14362001487) (lf 1695889) (lf 1695889)) (lf 8560118009301034123400) (lf 8707854109071898083468) (lf 8523833451)) (node (lf 118208171548823) (lf 97318524526761) (lf 14564384969) (lf 3326235)) (node (lf 2214846491) (lf 12550750362) (lf 123710025179345) (lf 1105972))) (node (node (node (lf 1368199) (lf 819252) (lf 1368199) (lf 1368199)) (lf 88253503491431971867082756) (lf 44535120453701) (lf 69826438291503)) (node (node (lf 10805715085) (lf 139653010145376) (lf 10805715085) (lf 10805715085)) (lf 1417261) (lf 123709085556937) (lf 572024230268092478)) (node (lf 396330512580509704) (lf 7084346957107568115856) (lf 8255168603) (lf 3211583)) (node (lf 12819095707) (lf 69823216672815) (lf 6913024035) (lf 10200973336))) (node (node (node (lf 92919001325701) (lf 109963645616186) (lf 92919001325701) (lf 92919001325701)) (lf 10847144912193109418018) (lf 8560262142083443769480) (lf 17248886961)) (node (lf 3025491222364862709779) (lf 1062946280693907596) (lf 1777813) (lf 3187075)) (node (lf 7969822186296669536392) (lf 30239992635415) (lf 69825498701915) (lf 3293515)) (node (lf 10625756967207516225552) (lf 140200551866551) (lf 4353900032388126785574) (lf 12215091254)))) (node (node (node (node (lf 1335429) (lf 13892911144) (lf 1335429) (lf 1335429)) (lf 2617548835) (lf 141300197630113) (lf 15638257865)) (node (node (lf 918828891648401540) (lf 14362894422) (lf 918828891648401540) (lf 918828891648401540)) (lf 468400752277356552) (lf 7315529805) (lf 974935)) (node (lf 47830433718291) (lf 8781505959783715651750) (lf 1777753) (lf 3178773)) (node (lf 121506840682651) (lf 101717040758936) (lf 9371954918371161129118) (lf 3211631))) (node (node (node (lf 4630814725) (lf 11543543852) (lf 4630814725) (lf 4630814725)) (lf 55528357404707) (lf 13758931077) (lf 1941613)) (node (node (lf 1695903) (lf 819279) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 778319) (lf 8255283293)) (node (lf 118209782210711) (lf 11879702697) (lf 119311441666201) (lf 3195173)) (node (lf 2080595991) (lf 35738356244511) (lf 123709622460577) (lf 1597575))) (node (node (node (lf 22541666164741) (lf 105565330604086) (lf 22541666164741) (lf 22541666164741)) (lf 92370051022980) (lf 3837319128084159971336) (lf 17114718443)) (node (lf 14027071633) (lf 216197523944275980) (lf 14027432081) (lf 140203773386943)) (node (lf 84122774184073) (lf 3557187603) (lf 122060556427418) (lf 3350935)) (node (lf 14966841503) (lf 96114251522628260181950494) (lf 59930162274341) (lf 13087473688))) (node (node (node (lf 110511187435657) (lf 123157785346106) (lf 110511187435657) (lf 110511187435657)) (lf 127005338443943) (lf 876623) (lf 1071986469257216176)) (node (lf 84672462880915) (lf 3288719403) (lf 1761367) (lf 3260675)) (node (lf 1270064574955216914) (lf 531458844581576726) (lf 69825364451415) (lf 3244369)) (node (lf 106113677910169) (lf 140200551833759) (lf 130857454854310) (lf 13423050824)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 2886000675) (lf 1153027620231053472) (lf 128108541313192)) (node (node (lf 647185) (lf 17047249022) (lf 647185) (lf 647185)) (lf 128104447402121) (lf 7315496973) (lf 8523800631)) (node (lf 47832446984211) (lf 35737416622121) (lf 5973401673) (lf 3326229)) (node (lf 121506572181645) (lf 549473243359494170) (lf 53332690051105) (lf 3342703))) (node (node (node (lf 10000375941) (lf 12482723892) (lf 10000375941) (lf 10000375941)) (lf 55528357437477) (lf 1468220762757857351) (lf 7315693613)) (node (node (lf 2214731785) (lf 17046683727) (lf 2214731785) (lf 2214731785)) (lf 102816082665643) (lf 1827023) (lf 8188166236)) (node (lf 1253401) (lf 11879686313) (lf 123709622395033) (lf 3309863)) (node (lf 6375596055) (lf 69823350956087) (lf 9445746397716005191840) (lf 14362402902))) (node (node (node (lf 40133852274697) (lf 13893025846) (lf 40133852274697) (lf 40133852274697)) (lf 56627600613411) (lf 128106595147973) (lf 17114718383)) (node (lf 1543675923) (lf 97318390292621) (lf 15101206673) (lf 1153061708313116862)) (node (lf 101715094462601) (lf 3959840787) (lf 1567305453124927564) (lf 3342661)) (node (lf 53328528793625) (lf 140200686117051) (lf 486444291670442020) (lf 117657945423896))) (node (node (node (lf 7379382255801213173892) (lf 13087801408) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6715398561535624495238) (lf 1679555) (lf 1007735)) (node (lf 1243006692703223812) (lf 4228243499) (lf 4353854988144777773126) (lf 3350935)) (node (lf 120407194837147) (lf 855785096552431766) (lf 105785658223678075989245982) (lf 3178845)) (node (lf 106113677893785) (lf 35738356162593) (lf 130857387475110) (lf 15033663584)))) (node (node (node (node (lf 1089541) (lf 102266124582956) (lf 1089541) (lf 1089541)) (lf 11476967587) (lf 1630403) (lf 7315742763)) (node (node (lf 1216014783430770704) (lf 123158724870216) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 6789194545579406164104) (lf 15906480325) (lf 1040507)) (node (lf 87421443301523) (lf 35737416572945) (lf 53332287234073) (lf 3326231)) (node (lf 990879889489084556) (lf 104466155389082) (lf 436900847076180000) (lf 10201653272))) (node (node (node (lf 13221798021) (lf 647220) (lf 13221798021) (lf 13221798021)) (lf 29140078338053) (lf 7896134315035445444742) (lf 15906480301)) (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 129205167055019) (lf 53331750395921) (lf 69826438225983)) (node (lf 48930482233367) (lf 106114751733905) (lf 6241869907) (lf 3178801)) (node (lf 10805829783) (lf 34638576148511) (lf 6913040483) (lf 17046757502))) (node (node (node (lf 9740205143287027277828) (lf 126456051843126) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 56628540137507) (lf 8560262142083443769540) (lf 17248936145)) (node (lf 1812127763) (lf 130303739076749) (lf 1522266157846519826) (lf 141304358772929)) (node (lf 119309428007049) (lf 29140413874196) (lf 15101304989) (lf 3162443)) (node (lf 53330676293657) (lf 140200686117039) (lf 61029808365639) (lf 139648178307096))) (node (node (node (lf 1207006484530044932) (lf 117660629778496) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 26940786663461) (lf 1925327) (lf 1007699)) (node (lf 10537312403) (lf 7449600047) (lf 122610110881991) (lf 3178765)) (node (lf 120407194820755) (lf 855785096552431766) (lf 140202833862871) (lf 3211615)) (node (lf 123708011454621) (lf 4362469408) (lf 57731273498665) (lf 94569274638376))))) (node (node (node (node (node (lf 141839281831940) (lf 13087604776) (lf 141839281831940) (lf 141839281831940)) (lf 8265006124671624773776) (lf 141300197744801) (lf 7047258153)) (node (node (lf 95118293049477) (lf 13423370312) (lf 95118293049477) (lf 95118293049477)) (lf 468400752277372964) (lf 1679437) (lf 549504032302579762)) (node (lf 702645114753925252) (lf 12819226791) (lf 122060287959190) (lf 3260687)) (node (lf 981886983952621714) (lf 106115288604825) (lf 140202699579551) (lf 3178861))) (node (node (node (lf 1409392645) (lf 13892943916) (lf 1409392645) (lf 1409392645)) (lf 29139809902627) (lf 1459221259950268420) (lf 15906726059)) (node (node (lf 1302663) (lf 14362992726) (lf 1302663) (lf 1302663)) (lf 8560118009301034107016) (lf 1695823) (lf 8523833435)) (node (lf 118209782161559) (lf 106114751783085) (lf 14564384921) (lf 3178785)) (node (lf 2214846487) (lf 1564735) (lf 141302345490641) (lf 12214919222))) (node (node (node (lf 1630343) (lf 15435874356) (lf 1630343) (lf 1630343)) (lf 88255274378863047984037892) (lf 40136939708425) (lf 13503516619794991923246)) (node (node (lf 10805715081) (lf 15435874404) (lf 10805715081) (lf 10805715081)) (lf 59926672416811) (lf 14027432137) (lf 572022031244836926)) (node (lf 396334361072549896) (lf 3691421747) (lf 14967087323) (lf 3244351)) (node (lf 14966579355) (lf 69823216672799) (lf 13060772241828668530722) (lf 100065759117336))) (node (node (node (lf 110511187370117) (lf 12482895930) (lf 110511187370117) (lf 110511187370117)) (lf 100616656707747) (lf 8560262142083443753096) (lf 15638077617)) (node (lf 10134659219) (lf 1062944631225090188) (lf 1810629) (lf 3195139)) (node (lf 7969822190145161576584) (lf 34638307581975) (lf 69825498701911) (lf 3342667)) (node (lf 88521357631641) (lf 140200551866543) (lf 4353927054535982366758) (lf 12483526714)))) (node (node (node (node (lf 1597573) (lf 117659019165736) (lf 1597573) (lf 1597573)) (lf 2885984291) (lf 869299194036617376) (lf 15638257833)) (node (node (lf 918828892453707908) (lf 15033983072) (lf 918828892453707908) (lf 918828892453707908)) (lf 92919941079177) (lf 6241755205) (lf 974903)) (node (lf 30238650343447) (lf 1450033) (lf 53332287348809) (lf 3195157)) (node (lf 86322065875085) (lf 105565532782744) (lf 9371950412022486253726) (lf 3244399))) (node (node (node (lf 10000343173) (lf 126455380754476) (lf 10000343173) (lf 10000343173)) (lf 55528894275619) (lf 918844288368394372) (lf 7315742821)) (node (node (lf 1695919) (lf 1695844) (lf 1695919) (lf 1695919)) (lf 10994736881380318609451) (lf 909391) (lf 8188166236)) (node (lf 6715326495144419672198) (lf 12953460911) (lf 15101272265) (lf 3326245)) (node (lf 4228112411) (lf 69823350956091) (lf 141302345441441) (lf 13422878792))) (node (node (node (lf 40133852209157) (lf 13087719478) (lf 40133852209157) (lf 40133852209157)) (lf 94569074278532) (lf 3837319128084159954952) (lf 16040943791)) (node (lf 14027202705) (lf 486415151055323172) (lf 15101206729) (lf 140754603065566)) (node (lf 101715094462613) (lf 3959873587) (lf 1810525) (lf 3178821)) (node (lf 8191210140627843104918) (lf 106115691405495) (lf 486445941139456068) (lf 109961363914776))) (node (node (node (lf 110512261177481) (lf 12483067962) (lf 110512261177481) (lf 110512261177481)) (lf 127005875314855) (lf 876635) (lf 1153052362329948336)) (node (lf 1220629) (lf 3288719399) (lf 52232641470535) (lf 3285391)) (node (lf 1270064576834289691) (lf 531454995955236886) (lf 69825364418591) (lf 3342673)) (node (lf 123705863954585) (lf 9371810785588751483038) (lf 1071984270166769830) (lf 1278031)))) (node (node (node (node (lf 1597587) (lf 139649252048936) (lf 1597587) (lf 1597587)) (lf 3422871587) (lf 9445602264933327044768) (lf 1925227)) (node (node (lf 385055) (lf 13422420040) (lf 385055) (lf 385055)) (lf 97318121808009) (lf 14027432133) (lf 7986798679)) (node (lf 47832447049751) (lf 35737416605737) (lf 48934106505241) (lf 3211543)) (node (lf 720662262378037388) (lf 549471593488007194) (lf 53332555800609) (lf 3252619))) (node (node (node (lf 11074117765) (lf 12885426228) (lf 11074117765) (lf 11074117765)) (lf 29139809902597) (lf 1468229558850879559) (lf 7315497005)) (node (node (lf 3288473609) (lf 17047347326) (lf 3288473609) (lf 3288473609)) (lf 129204361732267) (lf 1958095) (lf 884828)) (node (lf 18143619768341) (lf 106114751766673) (lf 1008925627905540248) (lf 3326247)) (node (lf 6375858207) (lf 69823350956079) (lf 9445746397716005126304) (lf 15033491552))) (node (node (node (lf 40134926016521) (lf 117659958689846) (lf 40134926016521) (lf 40134926016521)) (lf 30239724216359) (lf 110514274869385) (lf 140203773485287)) (node (lf 1812111379) (lf 130304007577771) (lf 8265082710607389065360) (lf 140203706269886)) (node (lf 119307280507017) (lf 29140480991253) (lf 15101305051) (lf 3211591)) (node (lf 53330676293663) (lf 106115691372719) (lf 486445941139210276) (lf 123155503644696))) (node (node (node (lf 7379454313395251101828) (lf 109964048269376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8486285992611741450374) (lf 1794253) (lf 974947)) (node (lf 1243022085866012676) (lf 7449468971) (lf 4353854988144777773078) (lf 3178761)) (node (lf 102814874558611) (lf 104465954168998) (lf 123710025195735) (lf 3244381)) (node (lf 123705863938201) (lf 4362584112) (lf 1908841) (lf 1278052)))) (node (node (node (node (lf 872488965) (lf 105564659515436) (lf 872488965) (lf 872488965)) (lf 11476983971) (lf 1613893) (lf 7449960547)) (node (node (lf 1187975) (lf 13422592072) (lf 1187975) (lf 1187975)) (lf 8560118009301034123428) (lf 13758931085) (lf 1007723)) (node (lf 100615582834835) (lf 11215908654132681343016) (lf 6510288921) (lf 3195163)) (node (lf 990878240020267148) (lf 12752216234) (lf 436900847076114464) (lf 1278087))) (node (node (node (lf 7231862348606289805445) (lf 1695796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894341157) (lf 8486430125394151096454) (lf 130307833036972)) (node (node (lf 5436219409) (lf 139652339056726) (lf 5436219409) (lf 5436219409)) (lf 129205167022243) (lf 53331750363153) (lf 572024230805094494)) (node (lf 18143619751945) (lf 12953460905) (lf 8255152219) (lf 3244337)) (node (lf 12819112095) (lf 69823216705591) (lf 7181475939) (lf 10470227992))) (node (node (node (lf 9740205152083120300036) (lf 139650191573046) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 56628540203047) (lf 7969930299079227113608) (lf 17248919785)) (node (lf 3422740499) (lf 792728653582860428) (lf 14832836805) (lf 17248821441)) (node (lf 6789122479188201341064) (lf 3557064724) (lf 14832738461) (lf 3195211)) (node (lf 53330676293649) (lf 140200686117023) (lf 61029808136231) (lf 11275567144))) (node (node (node (lf 86321394720901) (lf 123158187999296) (lf 86321394720901) (lf 86321394720901)) (lf 22542605918217) (lf 1794243) (lf 1007667)) (node (lf 86321931657349) (lf 12819243183) (lf 122610110881943) (lf 3195149)) (node (lf 120409073901723) (lf 104465886920854) (lf 123710025162911) (lf 3244383)) (node (lf 106113677861009) (lf 106115691389105) (lf 7047274569) (lf 11274715176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2336288851f0fa9 0x233e45c85151139 0x233c288851b1135 0x13dc342836c919f) (w 0x45c2b483b311a3 0x178c341836a91a7 0x120400d48d584b6 0x183c13782a48903)) (q (w 0x236632a86d091af 0x236e0fd81eb0161 0x1cf246ec39b05c9 0x27419087010f32) (w 0x238635186b091bf 0x1bca471c3870831 0xfda379c0070dea 0x18b435848e5861e))) (q (q (w 0x1ba43cb876091cf 0xd6a474c00708e2 0xd241ac48eb868e 0x1ba637586e891db) (w 0xf9442846eb800e 0x23be1a4834710ca 0x274373879b0e05 0x8d42e848f1800e)) (q (w 0xba247ac5bd11e7 0x23e61a088f78106 0xb0a47dc1dd07f1 0x87617482e5043a) (w 0xd6247ec34906b5 0x1ac15248ff8472 0x1a6446a49018682 0x240e111835891ab)))) (q (q (q (w 0x1052482c25b06d5 0x7e405849078672 0x242e10f82789213 0xd62486c11d01d9) (w 0x20c068490f847e 0x244e11883589223 0x1c2e04e86f50e15 0x153c35b49158eb6)) (q (w 0xdba48cc62d122f 0x246e34c85e30d06 0x228248ec1730741 0x146444d491f8c02) (w 0x248e12d85e29243 0x1afa492c1c50a99 0x159c2ce49278ac2 0x70c075812e9253))) (q (q (w 0x24b60b583949257 0x1d7a497c3b507ed 0x27423887030f36 0x24ce1df86c29263) (w 0x19aa49ac1c70305 0x1ea400d4937867e 0xe1c41b486390c6 0x1ce63cd87389273)) (q (w 0x24ee29980fb02c9 0x24f619a833f103d 0x17c238fc79b0e3d 0x86c127493f8876) (w 0x2c2127c2a7054a 0x12cc23249418656 0x9ac15249438962 0xf5c1ba49458656))))) (q (q (q (q (w 0x25260df80b0928f 0x99c1ba42ff85fe 0x251e13589469297 0xd724a6c3d30161) (w 0x1074231494f868e 0x1b424a8c01b0836 0x17e42e9495387b6 0x99c1bd49558b7a)) (q (w 0x256635186b292af 0x256e34e86350d61 0xa8a4aec43b0a11 0xfb41bc495f84de) (w 0x258e1da86c092c3 0xe824b2c3030161 0x9ac0584967874e 0xa9410d82a692d3))) (q (q (w 0xf741ef80b092d7 0xb4430e82b092db 0x4040b042b1859a 0x18d435b42d18a66) (w 0x9ac1f0837492df 0x25ce1f3839e92e3 0xf941bc4975856a 0x25e619280b092ef)) (q (w 0xe841d281bf12c9 0x1b0a4bdc1bb12cb 0xf444a6497d8ace 0x11c437a8766929b) (w 0xf8c1bc46f58e3a 0x25fe0fb81608e3b 0xff24c0c2b90749 0xefc4424983816e)))) (q (q (q (w 0x261e010835e930b 0x2c24c4c33f081d 0x10624c5c3e707d2 0x5cc0e7498d867e) (w 0x26461f0839e931f 0xe724c9c75f08e1 0x5dc07649958572 0x264615a8990932f)) (q (w 0x26660b983e30741 0x1aca4cdc9910162 0x18b4172499d8cfe 0x1a541df836c933f) (w 0x195419686709343 0x2696041899a9347 0x269e33c867f0d85 0x1b124d4c6a90725))) (q (q (w 0x1122362c6c70cea 0x1632363c44b0172 0x173a4d5c1c70a96 0x9824d6c6190c3e) (w 0x1ac24d7c27f041a 0x184421e49b18d3a 0x1e6c37349b38882 0x26de2de85d0936b)) (q (w 0x11c24dcc12712b9 0x2c2372c6e50eba 0xcbc05849bb89a6 0x9bc2f649bd8686) (w 0x19c2158462937f 0x270613785f080cf 0xfe24e1c32d0161 0x48c05849c583a2)))))) (q (q (q (q (q (w 0x27262bb8502938f 0x3d437187990e19 0x1e443a4470d800e 0x2741e689cb8e0e) (w 0xcf41c38416939b 0xf3c1d049cf83fe 0x96c301828893a3 0x17f412d828693a7)) (q (w 0x275e33d86b093ab 0xf7c48449d98ba2 0x2412484c4110832 0x49c1bd49058d32) (w 0x27761a4891293b7 0x277e35a867b0ba1 0x278602c85210289 0xb0a4f1c1c3030d))) (q (q (w 0xdaa4f2c301043e 0xba21ddc2570776 0x9442f249e78116 0x11c4377876293d3) (w 0xa323b1c7790ddf 0x99c1bb47798466 0x27b6309867293d7 0xff24f7c1510539)) (q (w 0x88c47649f183a2 0x27d6111835c93e7 0x27de093838506f1 0x6824fcc68b1195) (w 0x1640a449fb83ea 0x27fe1d3837693fb 0x278a500c12706f1 0x12414649e381d6)))) (q (q (q (w 0x281609385089407 0x217a3b0c76108e1 0x4ac1bd4a078d1e 0xd3c1d489049413) (w 0x28361d383789417 0x1c02507c26f06ed 0x130404e87690f32 0x284e0e381869423)) (q (w 0xff250ac23911d9 0x3bc1ad4a17862e 0x286e2de85e09433 0x20c2381c7030139) (w 0x4043fd4a1d85d2 0xcdc19380b0943f 0x288e21985e49443 0xdb21cec1730739))) (q (q (w 0x2322512c1130d36 0x15842854a278472 0x28ae11c894e9453 0x28b6087810b11e1) (w 0x17aa517c34706b1 0x17144744a318876 0x1c42314a338b86 0x28de33f86b4946b)) (q (w 0x287631686351439 0xdec1bc83071291 0x28e625f844c9293 0xdfa51dc34706dd) (w 0x18943384a3d84a2 0x1d9e3b38470947f 0x17aa4a3c381128d 0x1e5c37d4a418ca2))))) (q (q (q (q (w 0x290e03882a48df7 0x1d4a522c3a706d5 0x1b8c00347538f2e 0x7cc0d04a478f32) (w 0x292e4cd89a51493 0x1b0a524c0831491 0x158c27a4a4d8d3a 0x26741ad4a4f89b2)) (q (w 0xd0403782a494a3 0x9b432985ec94a7 0x295e15c822094ab 0x296612482b905bd) (w 0x141a52dc6290581 0x297e0848a5d8ac2 0x105a3d4c7a90161 0x1aca530c381067e))) (q (q (w 0x19e41ad4a638d3a 0x299e19e841894cb 0x244a534ca2f10b1 0x26741ac4a6b933a) (w 0x12dc258867094db 0x26361c3898c94df 0x141a538c06b01a1 0x2c2539c57d024e)) (q (w 0x250253ac3eb07da 0x8c45174941867a 0x247e48f880894ef 0x29e620d841d08b9) (w 0x247c30585ff1029 0x10540b989bc923f 0x17ca53dc3d50742 0x204a53ec045008e)))) (q (q (q (w 0xd6253fc23f0462 0x12cc5204a37946e 0x2a0e1e788029503 0x2a161ec83d70161) (w 0x13da493c641124d 0x1a244fc4a878212 0x2a262a3850293f3 0x2a2e1d386410d81)) (q (w 0x19cc25086250909 0x9ac1bb46258ce2 0x2a3e077835e951b 0xde41bb812312d1) (w 0x2a462a78a6292d3 0x141a549c2511489 0xe9c1cf4a958242 0x2a6615d839e952f))) (q (q (w 0x105254dc34711fd 0x19443384a9d83a2 0xe9c20a4a9f8c1a 0x189653c86249543) (w 0xdaa53cc63d0cdd 0x134c4884aa3868e 0x2a962b3886a9223 0x215a553c86d10e6)) (q (w 0xe82554c68d0d1e 0xd1c48245498a92 0x2ab611c882c9557 0x281a557c91d1379) (w 0x7e44884a078d12 0x19042f94ab18672 0xd9c27c45f384a2 0x1c1e3c887069567))))))) (q (q (q (q (q (q (w 0xf2c4e5c9cb0139 0x2ade0248160956b 0x1b42396c79b0e59 0x1e643934ab98cae) (w 0x2740f087278e02 0x2af612982189577 0x27255fc5090f69 0x194433547278e4e)) (q (w 0x25644254ac18db6 0x2b1636d84149587 0x19ba557c3d5155d 0x15b44984ac78c5a) (w 0x278c0b04ac98ade 0x2b361c684189597 0x1f62567c3d50da9 0x1b42568c7c10472))) (q (q (w 0x21a43d44ad38c9a 0x10c02283748f53 0x2b5e093850495ab 0x2b66021804506fd) (w 0x2b6e25084a305c9 0xde256ec5470da5 0xe0c2094adf825a 0x2b8e2b0850295c3)) (q (w 0x5a42518035011d 0x1e32251c06b14e2 0x11c4323875f0f36 0x2b962b086c28ebf) (w 0x5b400386e90e41 0x244603689108dd3 0xe7a573c2b9073d 0x5b41cb4ae9856a)))) (q (q (q (w 0xcec19480b095d7 0x2bb60bb83a08653 0x16c2577c1730651 0x2bc62be84cf0a52) (w 0x2bce2e8868306b9 0x1d743cc87870c71 0x1e64395475d88e2 0x1b8e00382470dc6)) (q (w 0x1aba57ac12b06f1 0x1a0c2e84af78d3a 0x2bee31e82e495f3 0x66a065c0cb05fd) (w 0x23f407782ff925a 0xa2257ec3490d46 0x16cc4554aff84b6 0x2c0e31682e09603))) (q (q (w 0x1052582c0630539 0x1b9c0034b078dbe 0x2c26136830c8dcf 0xf22585c11306dd) (w 0x8dc37549cb9396 0x1c5a586c34d0696 0x2724dac007136a 0x10ec51a47078e0e)) (q (w 0x2c3e2de85e2946b 0x2c461ed86db082d 0x2c0625a84b11601 0x26aa495c0431255) (w 0xc1452d49ab896a 0x10fe20e843e94b7 0x110221ec41d0879 0x12d42c44441883a))))) (q (q (q (q (w 0x162e25a858a8b13 0x10ba2c7c4b50b1d 0x12d42c6442f8836 0x9e602282788b1b) (w 0x9da13ac04504e9 0xc044854277808a 0x4be021812e9217 0x4c2099c0430265)) (q (w 0x12c426b41318086 0x1d6020807489af 0x1da039c04100e5 0xf9436b40778082) (w 0x29563078a549627 0x15ca261c4a90985 0x12b42b84573895a 0x15d625685748ae3))) (q (q (w 0x1302323c4af0c8d 0x12bc32444c18952 0x25161c089448c93 0x26ca4d0c34f1341) (w 0x17e44db49b3883a 0x19e2998066936f 0x23d2529c61314a5 0x2b44bd48f58bfa)) (q (w 0x1d7e257875e92f7 0x1892469c69b11a5 0xe144b4462594de 0x1bb6376800692d3) (w 0x272003c6f1000d 0x1c0404e46f18e0a 0x276384809c8e03 0x1372238c76508e1)))) (q (q (q (w 0x1dc426e47058ee6 0x171e3c285c689bb 0x1bfa380c7990e01 0x1e6c38746ff8f36) (w 0x1c3e3cd87508e13 0x264a373c79b0dcd 0x1e5c3ac47518f36 0x1c463cb87108eb3)) (q (w 0x1cca38cc7970e31 0x1e5c26e47338f2e 0x1bb63c886ec89bb 0x272003c783000d) (w 0x1e0c238409d8f06 0x1c563a6871488e3 0x1cba392c74d0e49 0x1d3439b472f8e9a))) (q (q (w 0x1d0e3a687428e6f 0x6a3a5c74d0e95 0x11d400d441b8836 0x107620e801a88eb) (w 0x6a23fc47f0035 0x222c00d474d9112 0x1dc6443801a8ecb 0x6a3b9c8210035)) (q (w 0x225400d4783900e 0x1e46448801a8f0b 0x6a3cbc7eb0035 0x223400d47999126) (w 0x1fae41c801a8f37 0x6a403c8750035 0x1f3400d4821909e 0x6e447801a8f9b)))))) (q (q (q (q (q (w 0x121200bc0170909 0x64242400f801e 0x12163d684848033 0x10da21ac4ab0869) (w 0x12ac21c44378956 0x1d963d987648873 0x10f221fc4b3087d 0x12cc220443d8966)) (q (w 0x1eb6022890a8883 0x1d3220ec0470839 0x1ecc242474d8f62 0x20e625989b2890b) (w 0x1dca3b8c7af0ee1 0x1e843c147738f46 0x1e163de87848f07 0x1e5a3c8c7b90f21))) (q (q (w 0x1eec3cc47978f3e 0x1e6e3da879a8f33 0x201a3cfc7a50fd5 0x1e9c41047a38f56) (w 0x1e763ce87cc8fd7 0x25ea00dc7b70035 0x1b6c53d47cd814e 0xaec00b87a2900f)) (q (w 0xaec007887b0572 0x3c126482190f6 0xb9416f863b0032 0x1d843198246909f) (w 0x21d652386eb0e56 0xad415c87650161 0x221e0c0847e8ecb 0x1fda444c34706d9)))) (q (q (q (w 0x22363ef888b8472 0x5a40af85270265 0x25341ce80b0911f 0x4740bd80ec873b) (w 0x1bcc2e08686823b 0x159c3b386ef0e0a 0xcdc1ce48918aca 0x18c0684893864e)) (q (w 0x242e1f2839e912b 0x25ee0b983e30745 0x264e1a5834d0dd5 0x3424d9c17913a1) (w 0x1f3a537c06d09a6 0x227253dc51f0a36 0x29ee53d87d70a42 0x2c5628a85210fa9))) (q (q (w 0x248658a89210f9d 0x2c563ee85211145 0x2c5e42885210f8d 0x14345808511114d) (w 0x231428888be9603 0x22e428c87d69633 0x147c3ce48cd919a 0x14643cd4b1b8036)) (q (w 0x147c3e94b1d8f3a 0x2a6400b4b1f9156 0x2c1e19c8b069643 0x103c510812306f1) (w 0x2c2591c3cf0706 0x4740af897100d6 0x882592c0fb023e 0x2c9e15c824904ce))))) (q (q (q (q (w 0x58a594c74d11e1 0xdbc08481610526 0x1b642dd429384a2 0x20c16f4b2b89aa) (w 0x70c0758132965b 0x230430388108267 0x2cc632b85ea965f 0xa32599c69506d5)) (q (w 0x245421c4b35846a 0x89414449158956 0x94c5164b3784a6 0x2cee089887c9673) (w 0x1b4a59ec72102d9 0x95c59c4b3f8ac2 0x6400b87969673 0x6400b88629683))) (q (q (w 0x2d1618b83f69687 0x2d1e00b80190ee5 0x2d26003873b0559 0x1e4c3234b4b8c46) (w 0x3c3d14b4d813a 0x1e7a5a7c019002e 0x2d4600c8017001e 0xa225a3c00f168d)) (q (w 0x76c0a44b53809a 0x15ac4984b5580a6 0x3c5a14b578aca 0x2d662de85e49687) (w 0x2d6e34c825b0bfa 0x2d763788759086d 0x2d5a4bec69312f9 0x25f25afc4bf0976)))) (q (q (q (w 0x5c3f54b618d52 0x2d8e42a8019001e 0x724073c0e70261 0x5125b2c37706f6) (w 0x20fc5a84b678212 0x1aa41d7897c96a3 0x16f42fe85d096d3 0xedc1dc86f096d7)) (q (w 0x2ab61188aac96db 0x2d3a5a0c00f1681 0x4241bf4b4f90f6 0x104c1ec8a2096df) (w 0x1240a44b718832 0xf0e1e186c296e7 0x100e1bd840306fd 0x3c00c80170f05))) (q (q (w 0x15ac1e14b75901a 0x12b435f43c38d52 0x1c9c0f24b77895e 0x6a40d586c283cb) (w 0x26d64da811a96f3 0xfda2b8c77d0ae1 0xfe25bdc3150756 0x2dfe0e98b7d875a)) (q (w 0x46c38b871f02d9 0x12b42d04b8181ba 0x17142f24b838952 0x2e1e02c8288970b) (w 0x2e2614380230515 0x2e2e02981d90291 0x50a51ec3a71479 0x2e3e0ea8b8d8366)))))))) (q (q (q (q (q (q (q (w 0x1d825c8c2290ba1 0xf143814b939326 0x1a3c4194b95878e 0x2e660ee83fc972f) (w 0xde25cdc30f0829 0xef41b64b9d87b6 0x2e8604584a4973f 0x2e8e146820d0515)) (q (w 0xfa5d2c1d307f1 0x8ec1464ba7810e 0x7643784ba9809a 0x2eb61a7836c9757) (w 0x2ce61b58b3906d9 0x8961128253050d 0x894375804d0ef1 0x2ebe41289308ef3))) (q (q (w 0x166a5c8c5c11721 0x11325d8c4a9095a 0x1d8c2aa4bb380b2 0x75408781468ec7) (w 0x230436c88c8976b 0xc740ec83fc976f 0x2eee3a083229773 0x1b025dec3bf0731)) (q (w 0xebc5264bbf877e 0x51a5e1c6891783 0xc8c5d14bc58236 0x1c0c04e86e70e82) (w 0x1c0c11386e69747 0x2ef61a78bbc978f 0x18345e4c2710bd9 0x2f3639c87029797)))) (q (q (q (w 0x2f3e18a83b707ed 0x1baa5e8c3670515 0xdda5e9c7610b82 0x19343674bd584a2) (w 0x2f6634085e497af 0x2e7e1a7810f173d 0x1d7a1ddc34f0775 0x6941ca4bdb85e6)) (q (w 0x2f7629d8a4c834b 0x2f7e39c878d0c8d 0x6961d681a507f1 0x23da5f0c5611499) (w 0x10ec5204be3866e 0x133c29485ba97cb 0x2f9e46288a3117e 0x1b525f4c6410d7d))) (q (q (w 0x2340d04beb874e 0x187e30f868697db 0x1d9a5f7c12b12b9 0xe5430e816d0e4a) (w 0x18d44794bf18726 0x1a4c2b386be91e7 0xed434a86c297e7 0x140a5fbc69d17eb)) (q (w 0x133453c4bf98afa 0xd4c3734a798676 0x4344784bfb86a2 0xafc1104bfd8222) (w 0x136426d88e897ff 0xde413989c69803 0x271e1c18a8506ee 0x1d82601c67f0d81))))) (q (q (q (q (w 0x2f1a602c4350eb2 0xed41b64bc7846e 0xd044e14c07868e 0x3026121835c9387) (w 0x10d2605c4c70949 0x5a2606c6e70eae 0xfe2607c0ef03a2 0x304e1d98c1183ae)) (q (w 0x113a60ac6a31095 0x7e45334c1780b2 0x30660ee83fa94cf 0x17823aac6f30ea9) (w 0x10c427d4c1b8866 0x2dae11c8b6a983b 0x144c512868509ed 0x1a9c35f4c1f8226))) (q (q (w 0x308e34085e09843 0x264a612c6a71261 0x8e44374c278846 0x1a946124c29906a) (w 0x30ae138837e984b 0x1aba616c02b0e19 0x153c3594c2f8cf6 0x30ce38c81189863)) (q (w 0x179a61ac0d50231 0x189c1614c3784a2 0x21c161c2e905be 0x2c341ad4c398496) (w 0xee44984b0d86be 0x88c5474c3b876e 0x30f611c85d6951f 0xd62617cc2f0b9d)))) (q (q (q (w 0x3c41ad4af995f2 0x1c0c37886e71326 0x31060798992987f 0x173a621c35f06b2) (w 0x7440af4c458cf6 0x31260ef83fc988f 0x77c4984c4b863a 0xff460983b1189b)) (q (w 0x7442074c4f87ee 0x9f41ac4c51874e 0x15443b04c5386d6 0x1acc358849318ab) (w 0x316635086b298af 0x4040b14c5b8aa2 0x4cc0cd4c5d83ea 0x316662c8c4e98bf))) (q (q (w 0x314e1a38c5307ed 0x31861da86951545 0x2f440a34c6384b6 0x319634284f897a3) (w 0x1422633cbfb0e05 0xdbc2f281090862 0x4be0e5812e98d3 0x31ae12b825311e1)) (q (w 0x31b62a885530ea1 0xc82637c43309f5 0x1a7c35089310c6e 0x1c0439e86b30d6e) (w 0x1a7c31886b098e3 0x1d9c63ac32118e7 0x1cf463885510aa6 0xec41d9870b0e02)))))) (q (q (q (q (q (w 0x31c610683588e7b 0x13d263bc3350cd5 0x2f6427a4c798866 0x2e405a85a098f7) (w 0x1b3c0e686d098fb 0x154c6274c7f8ca2 0x18dc62c4c818aa2 0x320435986b70d3e)) (q (w 0x1b643674c5998e6 0x31143584c818afa 0x238e0fa88e2988b 0x26ee54f8c7f1375) (w 0x258a641c5250a05 0x7a405849638d3a 0x321e33e84f6990b 0x17b2644c33513cd))) (q (q (w 0x192c5184c8b8c96 0x32160fc8c84991b 0x1baa647c23f0641 0x8e46474c91845e) (w 0xd6434185d2991f 0x325634188fe9927 0x325e137838506ed 0x326617982ef0bc5)) (q (w 0x167405f81b70de1 0x270a64dc2f10b46 0xa940b48165037a 0x59264ec38504de) (w 0x59a64fc169037a 0x2932650c3850246 0x9441504ca3876a 0x257e1c2895e994b)))) (q (q (q (w 0x329e523874f0849 0x18d41ac867f0d61 0x149c2844ca9847e 0x47c49d4cab824e) (w 0xdf6091837c995b 0xcf41958a850162 0x16fc5e94caf870e 0x18d411f8af897a7)) (q (w 0x1a7c31786b09963 0xd34078835c9967 0x12d42854cb58472 0xc1c1104cb78966) (w 0x19ec35f43078606 0x10cc34985670bc2 0x1fc63f88b409973 0x2d0600580150499))) (q (q (w 0x32ee0b1802f02cd 0x52265ec27106f5 0x13aa65fc0f3009e 0x17d2660c1010a66) (w 0x4c222cc5ed08b2 0x1aac1ca4cc38386 0x1c1c391893102da 0x83c17688f08e47)) (q (w 0x33160ef83f50726 0xa9a663c06f054d 0x12d43674cc980e2 0x15ac3614ccb896e) (w 0x333634a8b950e06 0x1d9a667c3dd11b1 0x32142074cd18e86 0xedc32286c099a7))))) (q (q (q (q (w 0x249c2814cd58d22 0x2742493c43b1462 0x334c19e80b10386 0xf3c1bc837704d6) (w 0x330e0758cc28387 0x13e2669c26f06f5 0x92c1534cd797b2 0x336e199806319b3)) (q (w 0x337614f80310549 0x337e13583eb06ed 0x3386021804506f5 0x106420883dd1909) (w 0x33961f286d099c7 0xdda673c69d0d7d 0x13d20e4c37b0392 0x33a62b3897d0cfa))) (q (q (w 0x33ae210842311d1 0x288a676ccb318ad 0x67a511c5fb0b7a 0x12fc2d04cef82ee) (w 0x12fc0ef85a299e3 0x33d6095850a99e7 0x17b25acc5fb16b1 0xcac6424cf784d2)) (q (w 0xdda67cc4110826 0x2c267dc26b07c2 0x10f256fca8515be 0x299c542443d808e) (w 0x3f43cf4a6799f2 0x15946024cf9820a 0x184449f4c058ace 0x2c1267ec26f127f)))) (q (q (q (w 0xf3c1bb4b058496 0x308e61184f899ff 0x13fe28084ff08bd 0x344252818d0305) (w 0xc416982db0742 0x3406040800b007a 0x340e2de85fb0ba1 0x1e12682c02901e9)) (q (w 0x341e45b8019002e 0x342621182430ba5 0x342e2ab855b0031 0xe92686c0210e19) (w 0x1346334d0f8576 0x87c13b4c6780a6 0x22dc0078d069a23 0xeac0ef86f09a0f))) (q (q (w 0x1e12689c3f707fa 0x6840cd808702ee 0x10fe023843e9a2b 0x20e2220c0470881) (w 0x3ec08e4839808e 0x2d0e4348b42823b 0x32325a3c827168d 0x2843e64c8d8c1a)) (q (w 0x333e36d8cce8f9b 0x3222582c3331609 0x14b44dc4c898c7a 0x252667089489a2f) (w 0x299a61cc00d1871 0xe040e14a678702 0x30162568c048387 0x2d5a611c6971845))))))) (q (q (q (q (q (q (w 0xe145924b57895a 0x2e3e28f8b8e964b 0x307a564c4ad1591 0x1a6c4684c1f8d36) (w 0x33a63498ce891a3 0x32725afc4ad16bd 0x2e0c64d4c9d8c1e 0x224625688909937)) (q (w 0x346625984b70bdd 0x57a592c0111649 0x153268dc38700d6 0x192c3154d1d82f2) (w 0x67a68fc2bb0c76 0x1a546034d2182f2 0x119c1878a02980f 0x174c316841f0ce6))) (q (q (w 0x17f42de823916d6 0x1a6412d836e9407 0x182459a4d23868e 0x295e1248a56966b) (w 0x1baa0f1c72703c5 0xfba393c237044e 0x7241bb82210606 0xd646208cec87df)) (q (w 0x15444984c4186be 0x32cc4d886b30c66 0x154c35b4d258d3a 0x17f44794d278c66) (w 0x23241da885a9a53 0x1c1c38d811a9a57 0x52406a811a9a5b 0x5e41d04d2f828e)))) (q (q (q (w 0x34ce15a82de9a63 0x34d62af855916c5 0x2bb41cf82bf0fd5 0x19ac30984d69a6f) (w 0xaf41d14d398cde 0x153c69a8ac3129a 0x2154642818d03f2 0x2a4442f4d358f4e)) (q (w 0x34ec4038ac29a77 0x34d42a787a710aa 0x34d61a4890e9587 0x1064209834312d9) (w 0x34f601b81969a77 0x51a69fc09d0f25 0x1afa6a0c1db00a6 0xba26a1c6c305fa))) (q (q (w 0x7a44de4d45810e 0x351e36d8ce31a76 0x352607788fd1065 0x20cc6a5c23f06bd) (w 0x353640d885b01de 0x216a6a7c62d1361 0xe9c5264d5192b6 0x5e469b8b629aa7)) (q (w 0xd6416486b09a6f 0x206a6aac349072e 0x355440d4d519aa2 0x212c60a816b1066) (w 0x66c42a87a7100e 0x354442f8ac31a9a 0x35266a4884a9a9b 0x1ac415482231605))))) (q (q (q (q (w 0x305419c839706b2 0x353442588330692 0x2b0c6a4819b02d6 0x18f431d8b629607) (w 0x67446e81791a93 0x1e9c42a894d0106 0x2c0c6a683391586 0xe3452c87ea9aaf)) (q (w 0x684080810501fa 0x63c4ca87ea9ab3 0x66a0c7c08701fa 0x22c043818f1a6e) (w 0x2c0c6ab840f1ab2 0x63e5618d4d0672 0x5e40c58d4905c9 0x26f46a882b50746))) (q (q (w 0x21546428ccf10be 0x26560c781e90f4e 0x2b0e338849b0cd5 0x2c0e2fb8cb110b5) (w 0x1c84375822f10b5 0xd24154839702da 0x8ac3758c569a6f 0x34dc170881b18e6)) (q (w 0xd644d882230c5a 0x3cc07885510786 0x214c1a4835b14c6 0x281c41986a90f8e) (w 0x21644258d4710be 0x21540f489bd03fa 0x34de0c781f50f4e 0xc1469c4d47932a)))) (q (q (q (w 0xe3464488e705c2 0x26f40fc8c85182a 0x7d442a87a703d2 0x63c6a3840b03fa) (w 0x13743b048e7932a 0x28cc5f98c730d0e 0x15442a980f301e2 0x281c42e8a6306b6)) (q (w 0x190432a865310be 0x214c60a8b030cd6 0x2c0e42583490f8e 0x2c0c60ac62d11c1) (w 0x206c425883310b2 0x7a44de8c8511ce 0x7f40fa88550f4e 0x63c6a3840b132a))) (q (q (w 0x88c476884a91cf 0x239e47389951066 0x34da4cac49709d5 0x7e44738401129a) (w 0x63e3d38855031e 0xe7a473c3d10745 0x2dc0a44b0387aa 0x26060bc89809a6f)) (q (w 0x232599c3bf1665 0x34e60cd819f018a 0x179c34086bd09e9 0x1a6c28a89050bca) (w 0x351e301825b0866 0x1ac26a4c0571471 0x153c51b4d4d8cea 0xb9431e884e946f)))))) (q (q (q (q (q (w 0xc1c0e280b0909f 0x4c1248b2d074a 0xb743154b2d8572 0x266c1f883070616) (w 0x25344c583a5038a 0x260404580830032 0x289216ec2b90026 0x1a744be4307868e)) (q (w 0xca4596884e9aa3 0x71416e80131302 0x2cb615c839f074a 0x17426abc55f0949) (w 0xb9416f862d0446 0x296419989789ab3 0x9a452b49798026 0xb7616e8ae694af))) (q (q (w 0x1b0a577caef0745 0x19dc1b54d5b94be 0x12840ce4d5d8d06 0x358634988409abf) (w 0x9c4615814f06ed 0xdc433c8368829f 0x231c11c884686d3 0x260431d801886e3)) (q (w 0x260419482e49303 0xae416e83a502e6 0x275442649818026 0x88c1fb88811106) (w 0xb9a6b1c30f074e 0xae416e8d630c7a 0xb7457d4d639302 0x2bba6b2c9810572)))) (q (q (q (w 0xae40098d651ac6 0x358e1948afa95df 0xae416e83a302e6 0x2bea6b2c9810026) (w 0xfdc4024d678572 0x2bbc6b3830f074e 0x2bbe6b282dd1302 0x25e417381731abd)) (q (w 0x359c0658aef0492 0x4c15c82dd1aca 0x224c57d42e79302 0x4c15c82dd05ce) (w 0x25ec6b142e79302 0xae416e898105ce 0x181c3ff42dd8026 0x33ec05842e7908a))) (q (q (w 0x26c445b49798392 0x260660a886892f7 0x1fc2577c34f1665 0x11ec23e847303ea) (w 0x2cce28588a695f7 0x26c46afcccb116d 0x346432fc65f1acb 0x18b4057827b04ea)) (q (w 0x18fc4c082b91166 0x25ea6b3c47d08e6 0x359c406860f1502 0x17aa540c8b30c5a) (w 0x22da6b3c4b70966 0x12dc25a8b131a9e 0xdba540c9811502 0x35ae1a98d698216))))) (q (q (q (q (w 0x2b3e25a84b7159d 0x1f4a32fc62d0cbd 0xa7c15084eb02ba 0x33ac3d680ef01e2) (w 0x19fc3508b1306b6 0x8bc20f88b70a9e 0x26c435b86b11966 0x12d425b89d90b9e)) (q (w 0x2dac212880d094e 0x123c35087610ea6 0x1adc3588cb30486 0x17e441f89d90b9e) (w 0x26042ec862d094e 0xb5c45785bd05b6 0x16da0aeca810cbe 0x1abc2a787f103fa))) (q (q (w 0x11f425884b508e6 0xfda16bc69d08f6 0x57431f42db874e 0x26da0aec47d08e6) (w 0x183c68c4981847e 0x12cc25b85f49503 0xfc635c83f09a33 0x1c0a6b6c223136d)) (q (w 0x35be3a883130636 0x35426b8c3a70dad 0x11cc31f4d73874e 0x9bc42a4d7588fa) (w 0xc6c4984d779166 0x35ee06a836e9af3 0x90c58986f310aa 0xd6c5a18767045e)))) (q (q (q (w 0x1a8c350855306b2 0x1ac435b8cb30cfe 0x11cc25b86d91156 0x129c23d847d096a) (w 0x944457862d12f6 0x1a2c3478d7692f7 0x25ee41f880d12f6 0x1b526bbc503114d)) (q (w 0x25ec6b24d7d87b6 0x2c4c45b497b8c5a 0x12dc351869d1686 0x11ec23e84b508e6) (w 0x35fe31686b11acb 0x2222567c6db159d 0x23ac37580d5152e 0xe7a6c0c02d045e))) (q (q (w 0x3604122825d148a 0x123c37287610e56 0x2d0c2e786b7005a 0x19fc35186a10d3e) (w 0x11f423989b70d62 0xb1431684a708f6 0x22cc2fc868b0b7a 0x35fc42a88af1502)) (q (w 0x35d40ae897b101a 0x25ee11c82888e57 0x2912540cd671165 0x2d0c42a839f04b6) (w 0x1ac433f86a31aca 0x1a2c23d847d08e6 0x291452088b2948b 0x18b42598d4f116e))))))))) (q (q (q (q (q (q (q (q (w 0x2bba0aec72b02ba 0x12dc6be472b84b6 0x4245994a45896a 0x2cce1df89a11aa2) (w 0xda20aec65f02b9 0x1a246af465f8212 0x25f4628859c9a9f 0x49c2854c518ace)) (q (w 0x103a6afc4b3096a 0x1a744be83a715f6 0x1b6c45b8d5f114e 0x359e45583830cca) (w 0x35441d38afb0825 0x291445b88ab0706 0x2bec6af88a695f7 0x2a4445b4afb9ace))) (q (q (w 0x1b7c1018a450b6e 0x2bee25884b515f6 0x22dc16b8635115d 0x1b7c19c8827148a) (w 0x57425b86df0cde 0x14646bb4a458962 0x357e25984b50a1a 0xce41468231104d)) (q (w 0x154c5c94d67861e 0x29ac4898c730aa2 0x16545314b93894e 0x1a245c98ba31a86) (w 0x359c33786db116e 0x75441f80f101e6 0x35944f08d41028e 0x1494084889900b2)))) (q (q (q (w 0x12d425b85030a16 0x57425984a70962 0x29144558d5f10f6 0x17dc43d8afb0fa6) (w 0x12dc36d8d7c9747 0x3cc1af4d67896a 0x272a6bac2311726 0x129c5aa88fd171e)) (q (w 0x2e3e25389ca96ab 0x1dac45986430ea1 0x16444c84c10c1a 0x16840a385510aa6) (w 0x2e3c0ea81110b3a 0xa323b5c567094e 0x16843a380bf0e4e 0x24402981db0792))) (q (q (w 0x1dae2b385f70ed6 0xd6430c872718ad 0x3c43b583491362 0x35446738d4316aa) (w 0x22dc2b3883f1aca 0x2e8c453868d1ace 0x1f4c6af8a451156 0x21ec253836115f6)) (q (w 0x12cc25a8b328ed7 0x22dc36d8cca948b 0x20fa522c855148a 0x34644594afb868e) (w 0x1dac42a825104b6 0x333438480f49667 0xdbc028805701aa 0x129c1a38a2b12f6))))) (q (q (q (q (w 0x183445788990d3a 0x2d5609a85f70d1e 0x1a1c279c4f30bc9 0x2d5445988af0b7a) (w 0xf1441f834706de 0x1a742fb868f12fa 0x2d5643d8acf116e 0xdbc08485270a09)) (q (w 0x1a3c25984b5068e 0x2d0c5aa88a7107e 0x11f423d8473148a 0x141643d876b10aa) (w 0x2fec14480290289 0xf141e38ccd18ce 0x129c1b783691a82 0x2e3e31a89b696ab))) (q (q (w 0x2d540848cb7114d 0x14143e98591163e 0x2d0c56788b70d3a 0x11f423d8473148a) (w 0x21ec3b588550d1e 0x2c7c5aa81130bee 0x1a7459985050fa6 0x29145a18acf116e)) (q (w 0x17dc23d847d08e6 0x1dac42a868f10f6 0xb5c45b45058b22 0x1b7c45786351996) (w 0x1b7c3378339104e 0x12c425b85051156 0x21d216bc87b02ba 0xd64343822f01b6)))) (q (q (q (w 0x33b465986b11326 0x1a2c2538cb11a12 0x20fc282c5510b7a 0xd6a3b5c69d14c6) (w 0x29162538ced1326 0x2912567c24b1a89 0x16f43b5883f1a12 0x1b7c45b88ab0d3a)) (q (w 0x22cc44c866f0db6 0x183c309833f115e 0x12dc43d82d7101a 0xb5e2fb815d0962) (w 0x22ba3b5c25b06d1 0x77c18a89310c66 0x304c25383f907ee 0x2cce0ef870a963f))) (q (q (w 0x1b5416dc30f05b5 0x12d425b86d90cde 0x16da5aac15d0962 0xc3c33283fd03a2) (w 0x22ba332c4b1096a 0x1b6445b4ba38c5e 0x24c265bc6891a9e 0x124c29d8b790176)) (q (w 0x298c1fc861905e6 0x24bc36186c11362 0x2d5445b869d076a 0x298c45b4ccb894e) (w 0x35443a4ccd96aa 0x2a8c4448b1f041a 0x21546b88029094e 0x1a7c6b288b706b2)))))) (q (q (q (q (q (w 0x1acc531899d0d42 0x12d425b8a510d6e 0x1aca58fcccd1156 0x310258fcb1f0cea) (w 0x264c1ac4ccd8472 0x8e464a8d091a33 0x1834457889919da 0x35162fb88ab094e)) (q (w 0x25546a7c02b1325 0x33b411c835906be 0x129c6a288b3115e 0x29126a2c83f1156) (w 0x22642de8d090a0a 0x183c30988af1166 0x22ac58f8d45101a 0x141616b85f7107e))) (q (q (w 0x2bb407a83a711f5 0xba4043876501a6 0x1c44627830f05c2 0x1d8442a82230052) (w 0x35941ac835b1686 0x141433f86a30d3e 0x22ac2a885530fe2 0x2b4052847d08e6)) (q (w 0x5743d984a708f6 0xb5c41f82c5163e 0x22ce5d187628a0b 0x1d82522c493094e) (w 0x148c4534ba39746 0x10942f284eb0866 0x2ee42e98261083e 0x1d3c39a86390c8e)))) (q (q (q (w 0x1c343c4878f16da 0xd344c98a47000e 0x129c1ac86830696 0x291e0778b55116e) (w 0x18e406986f30f15 0x21c10985c90eca 0xd5c17082e90d0e 0xebc5a18a470446)) (q (w 0x1fc45268d430d7e 0x2914237853d0a76 0x2b4052847d08e6 0x17dc0ae87b308f6) (w 0x153c3328591058a 0x26c4249869d1996 0x2e8a3c5cb55116e 0x33d44534a45894e))) (q (q (w 0x21c44c84330eca 0xb8417486130bca 0x8e4323880d04c2 0x18e43f88d430d7e) (w 0x1cd4522846f0a76 0x88c00387890f1e 0x1a0c1a5834d1326 0x23f41ad835f1686)) (q (w 0x11f425a84730f16 0x12cc23d80ad014a 0xb142fb815d0f66 0x332c42a854f0cca) (w 0x22dc4d884930d3a 0x148c281466596aa 0xd7a3b2c4b3096a 0x357c07981490046))))) (q (q (q (q (w 0x1e260e881f70fa6 0x32fc32381d91a7d 0x13d43e988990866 0x16cc58085310a5e) (w 0xee43b288a70f12 0x1fc45268d430d7e 0x11cc237853d0a76 0x11ec23e84b1096a)) (q (w 0x1a7465b854f094e 0x26c424986651166 0x164465b8b55116e 0x129c1628b1f0a0a) (w 0x22ba16bc2d7107e 0x14414645059952 0xb5c28288268ccb 0xc6c62442d7907e))) (q (q (w 0x1bc23c4cb6d0a0b 0x1fc23c5c05d0df6 0x11ec23e84730202 0x1acc2a7819a8f67) (w 0x35540e8816b0fe2 0x209c589886907fa 0xcfc19a887b0dc2 0x11f425a8473096e)) (q (w 0x22be6b2830f08f6 0x2e4c206801d17d9 0x2942398827068a 0x1c9a057c80d015e) (w 0x344c476818701a6 0x7440eb88690336 0x21ec37083fd1626 0x153c3f880af0672)))) (q (q (q (w 0x12d423984b70d66 0x129c23d80ad08fa 0x20346b288ab061e 0x2b641f87b3115e) (w 0x35c2057c11f06f5 0x21ea1a2c4b5096e 0x1b841a2833911ca 0x12dc33686690672)) (q (w 0xd1616b815d0962 0x22ac18784a718b1 0x12d428147b3904e 0x29ac41f48698966) (w 0x40462f8c5c915f 0x21a4457854f0fe2 0x11ce23d847d08e6 0x226457d8d471501))) (q (q (w 0x21542938533114e 0x203445b882708e6 0xcfc20684090db6 0x21541a287b310f6) (w 0xb5c334866d015a 0x2b625b84b102ba 0xff42a781d10b65 0xd1625884b514c6)) (q (w 0x14c445b887b061e 0x19b405686df0db2 0x12c40ae82d70cd2 0x10cc32340ad896e) (w 0x229c44c86bf09ea 0x14bc237853d0a76 0x1e542c885550eca 0x2de4204c70b0ef6))))))) (q (q (q (q (q (q (w 0x2f3c4d88bb90926 0x129c1a28a6307fa 0x32dc05687d3061e 0x22dc34e86df10f6) (w 0xcd440686690db2 0x12c425b82d70cda 0xcc039447382ba 0x148444c894308ba)) (q (w 0x29419a84730a1a 0x12dc16b866d0966 0x2b43e9815d0962 0xedc31b840880e7) (w 0x7640e983f71362 0x357c1a28a6307fa 0x22dc34e8073104e 0x1b7c65b86d910f6))) (q (q (w 0x19a4336830f094e 0x12dc258815d05ae 0x2e62039c0ad0fa6 0x35d441f40a5861e) (w 0x29443d833f101a 0x29645587d3104e 0x21ec3708d711831 0xc3c25a84b70672)) (q (w 0x1cc05288ab0fa6 0x57416b86690cda 0x1ce05684b70962 0x862052c10909f5) (w 0x7d420740ad8b82 0x454373415d8706 0xb5e20f85d68433 0x113a1a2c20d11e1)))) (q (q (q (w 0x1d414e4409816a 0x3c407986f280eb 0x11ee3ac843488e7 0xfe223ec3a907ed) (w 0x122c2d044a7875e 0x7ec0d044b18b3a 0x12d607886f28967 0x33e06480cf0549)) (q (w 0xa84019802f09d5 0x107c27544b78496 0x10b427545d58baa 0xec0d04765820a) (w 0x1ece04582df15b6 0x236a3e9c9ab0a0d 0x1cc058480d80e6 0x209e039894c8163))) (q (q (w 0x259241fc0731335 0x1cc484485580e6 0x21ee03989a490d3 0x292a44cc0731379) (w 0x1cc4a448a780e6 0xca603983289157 0x201a457c07312d1 0x1cc557480780e6)) (q (w 0x22de039896c9167 0x29d246dc0731315 0x1cc06548f180e6 0x24260398a848197) (w 0x624a1c0731645 0x1cc1ce401980e6 0x224e0398892873b 0x2c924a4c0731441))))) (q (q (q (q (w 0x1cc590494d80e6 0x5e039801692cb 0x2dc2007c073001d 0x1cc4e1496980e6) (w 0x262e03989c692db 0x32724cdc0731909 0x1cc4dd49a580e6 0x26f60398a669377)) (q (w 0x70a4e1c07315bd 0x1cc65741c380e6 0x28860398b2c938f 0x34ea522c0731a15) (w 0x1cc6714a4780e6 0x213e039884e9497 0x358a4a0c0731281 0x1cc16e4a6780e6))) (q (q (w 0x1ce039897885bb 0x25e62d1853b0ae9 0x1ff2097c12f0a05 0x228253aca7f155a) (w 0x2052304c6090bfa 0x182630488090bf6 0xdd2540c6510bd9 0x30fa542c251074e)) (q (w 0xe9c1fc4aaf85e2 0x2b7e0d9814695b7 0x161c57dc6550161 0x2c0647886d30da2) (w 0x2c7e02180470a11 0x1a2433c8a2706b1 0x2c8e34488171643 0x2c96215810509d5)))) (q (q (q (w 0x13aa596c0190ee1 0x333445d4b558856 0x18345f24b71914a 0x2e8e2fb8a409727) (w 0x1a3433a8b9316e1 0x22c462088c696e3 0x2dc45914b9386e2 0x2dc633a868b1726)) (q (w 0x33325c9c109028d 0x30fa5f2c89f112e 0x51c5c182270366 0xc7418a83f906b2) (w 0x3cc5f2805907fa 0x147c0ee8b7114ca 0x23025b8c6750cf2 0x19e45b88be591fe))) (q (q (w 0x2fb647f888096e3 0x33b25b8c67916e2 0x3c460ccc411922 0x204c624c35b01e6) (w 0x19e45b8880b1022 0x18343344b718cea 0x19446404c598ca2 0x19e447f88ba98bb)) (q (w 0x30c42d84c5f8d1a 0x133c62f857d0a52 0x10fa640c6750db2 0x148c2818c8598ba) (w 0x2c8c6408c5f0afa 0x317440a4c8196e2 0x1a34640880f0d16 0x1d92591cb711646)))))) (q (q (q (q (q (w 0x16644ac47658abe 0x2dc600787988b33 0x254a640c0170032 0x106a64ec6db0ca2) (w 0x3a657c0170032 0x13042cd4cb78eca 0x333664e8b229997 0x2c843478b23031e)) (q (w 0x241c56c899a99c7 0x32c441786db199e 0x217446383db0c0e 0x1a3c3458b2319c6) (w 0x33343f24ce39642 0x1fe46718b210d1e 0x227a666c68b19c6 0xd62671c60b0c0e))) (q (q (w 0x6400d4d0b911a 0x1e6a69dc017001e 0x351600780170032 0x3c00b841d0a05) (w 0x29162ad8523148a 0x20043458c9d1029 0x333440b8b230d1e 0x19e46244b238d12)) (q (w 0x1a2446488b50cea 0x822624c689118a 0x66c0cf81bd018a 0x333613580b0837b) (w 0xdfa6a3c61d072d 0x123c2244d5f87ca 0x35960bc8d3a9ac7 0x9bc6b3c60f1501)))) (q (q (q (w 0x31265918c491ae3 0xa846bac0490895 0x2c8c30789be9aef 0x306442d49bf8ca2) (w 0x214c53280f301e2 0x1a3c33a8c4910b2 0x3c460c88c69893 0x230c4588a6501e6)) (q (w 0x299634586751892 0x1f9260cc64119c9 0x1a3445e418f831e 0x11467f4c498d16) (w 0x2e020e1c3810386 0x10c46bb4b81835a 0x35344e082230b9a 0x20c4307833506b2))) (q (q (w 0x19e446486051962 0x24fc4518b1504de 0x22fc591826f026a 0x17ba49fc6890d1a) (w 0x353630789c18ca2 0x155c5224d77887a 0x24fe4df893e948b 0x20e62fa88390bd9)) (q (w 0x29944dfcc5d1551 0x189249fc93f140e 0x133c4b685b10aae 0x10fc09686d90c26) (w 0x148c2818b1f0a0e 0x27e4624857d1646 0x1a2c347885d14ca 0x160c369493f927e))))) (q (q (q (q (w 0x299607c87a293f3 0xa12591c61917b5 0x19b251ec3f7147a 0xec14e4d7d861e) (w 0x19465d81650196 0x334e1c28cd29aff 0x33126c0c06d0161 0x1840b44cc583ae)) (q (w 0x19042b086d49b07 0x10fc5024d85874e 0x338447888ae9b0f 0x362e13885f09b13) (w 0x244619d81f31221 0x235a6c4c3851b11 0x1c3c94d8d92da 0x15262a48d1c800f))) (q (q (w 0x3c00b80190f21 0x364606b870c9b1f 0x2c26c9c1f30161 0x58c0b4812500d6) (w 0x365e00b879c9b2b 0x23e426b855f1329 0x160c36748f98202 0x31de3078c76932b)) (q (w 0x2c26ccc06d02d1 0x1b5a6cdc1ff03da 0x161c0584d9d8a02 0x271e13789c69b3f) (w 0xdd26d0c4d3153d 0x205a6d1c38504de 0x281c0938b2119a6 0x24fc3ee868d117e)))) (q (q (q (w 0x49c6694a078d12 0x334e07c87fa9643 0x24fc568867906b1 0x7cc0b04da584f6) (w 0x36a607f80611b4f 0x1d7406b8d4710dd 0x154c456870d114e 0x8dc113854f0aa2)) (q (w 0x1ac43598239155a 0x2c7c1ad83591226 0x24fc33a86790202 0x2f9413d86791a16) (w 0x23fc42d4d478cf2 0x1a3c33c8d471b57 0x317a6a3cc5f1b4a 0x19e46d58a0714e6))) (q (q (w 0x29ce6a38da50d1e 0x317c53985271b49 0x3c00c8d9694e7 0x331606b8cc498bf) (w 0x1c430889f312bd 0x2d8c2c1850293e7 0x28d45988465092e 0x14b421d80710c22)) (q (w 0x2cc66cf86d2946b 0x48c6c4806b1b19 0xe145038da315aa 0x1a343ea8a73101e) (w 0x27cc6bb4b63927e 0x281c5b183e510d6 0x203c137893f0faa 0x16a4f9c68d14e6)))))))) (q (q (q (q (q (q (q (w 0x1bec5b1c44b0d8e 0x34243588ced0b9a 0x1814655843106b2 0x345c404851b1026) (w 0x1f0433b86750cf2 0x2044539880b127e 0x281a33bc9f314e6 0x19de33b826f1ace)) (q (w 0x1f9431688f90cd9 0xcd41ac86b10446 0x206c29386510c1e 0x19d433c86051962) (w 0x29cc4008a3510a2 0x281c554893f0f8e 0x19dc42d868f0cee 0x31744f946758d1e))) (q (q (w 0x19d44df8a070cea 0xdc41ac4675940e 0x1a2c33a8679102a 0x40c4ab87988cef) (w 0x10fc038893b02ca 0xe1409385271956 0x24fc3ed867711f3 0x3124345868f10ba)) (q (w 0x358442446758cea 0x26ac67a46778cea 0xe5249fc12b01da 0x26fe3548349075e) (w 0x27ce13983e106fd 0x265a503c30f05bd 0x34643784a35823e 0xfdc1fe83b903be)))) (q (q (q (w 0x29ce1188317179e 0x312607c80ff0f35 0x1afa68bcce1107d 0xd7a6a3cd430ebe) (w 0x55c6c64d618472 0x183c2f84d778392 0x23f44314d9784de 0x2da44204d9f8f3e)) (q (w 0x369641a85271b47 0x154c6d5c6191a8d 0x159c5f98dad8aa2 0x36c653189b11b5f) (w 0x36d64148db38d3a 0x1143cd8d7306fd 0x288445380430012 0xac26b9c101146a))) (q (q (w 0x2ddc0d08079179a 0xd2c0e881d703be 0x8c448983fd0cfe 0x13846b98db5062e) (w 0x17645e785270202 0x56c68b40798722 0x4045108a491a2a 0x77c17c89cc82b7)) (q (w 0x285c1fb828703ae 0x56c41883170462 0x22d4451860b09c2 0x1e61c8836100f2) (w 0x298c4d88daf101d 0x205c293815b8d3a 0x26c203cc5d900f2 0x36c442042b19b5a))))) (q (q (q (q (w 0x1e4424869d0a4e 0x165452640798bb2 0x339a270c3af094e 0x154c2708aa71b56) (w 0x1a7453189b10aa2 0x289c4764bcd8a4e 0x17645e6881710e6 0x2f346d28848979b)) (q (w 0x18643af407980f2 0x2fcc5e6c5510aa6 0x1a7453189b10fe6 0x1f7c2ec8bcf0a4e) (w 0x2d7203cc0790ff6 0x37c1ad4b5d8956 0x304206fcc350232 0x2f346734c118772))) (q (q (w 0x159c5e78a631362 0x1e62998078979b 0xa3461ac2391181 0x78c18e80571a2f) (w 0x182c454869d16f2 0x36964628bcf113a 0x6c00e899317c9 0xc744158b6d1442)) (q (w 0x36941fe8a1707f2 0x20444548135146a 0x78a5f2c101118a 0x129c0d283f70176) (w 0x21b41a486a9075e 0x2f3c454813517ca 0x14cc3fa88c51022 0x39203cc0791086)))) (q (q (q (w 0x35439340e582de 0x1ca41ad835909ee 0x350c0f0867f0cfa 0x8e444040938126) (w 0x5be05d8057051a 0x2de2049c0931575 0x5bc04981a7190e 0x24e305856710f2)) (q (w 0x1c320b7c69d1109 0xd6c1ac8237044e 0x350a0f0c68509b6 0x37c38d87070d3a) (w 0x6cc0b7897c8e53 0x12fc0f084f70e52 0x21dc2b380930b42 0x4d4293853310fa))) (q (q (w 0x20dc286887906c2 0x1e443f8885100a 0xdec6708d7680f3 0x3642049c38504de) (w 0x27fc4be416f8052 0x3543864be584de 0x19f4543837a990f 0x3fc3cf4a8797ca)) (q (w 0x1e6049807897cb 0x21f42b3826f150d 0x2a1e34e86c08127 0x9da185c30b1071) (w 0x9de1bf839f0602 0x87e1bf821f073d 0x1c1a6bbc0411b01 0x1b141fc864503be)))))) (q (q (q (q (q (w 0xc6c1fe4d819822 0x1c643c48d809b23 0x1e2660880df0e36 0x34361a5834d1a19) (w 0x8c4489835f051a 0x1f8c3f08d81862e 0x36b621987ec9b4b 0x87c13b4daf8ff2)) (q (w 0xebc05d83f6843f 0x129c5bd81a503c6 0x78a13bc6a90692 0xee41468db1816a) (w 0x2d141188a17179e 0xacc1104db5862e 0x14cc48f8da48443 0x79c0cb42b3826a))) (q (q (w 0x31cc6268a169b4b 0x159c0f08c78989b 0x313441488231b6f 0x2f3c53185510aa6) (w 0x19945394db99822 0x228441783170462 0x31f414646659b72 0x1d744988239063a)) (q (w 0x2a9a539cce70c86 0x13842a88a731ae6 0x2f3c608854f0aa6 0x36e616289b114c6) (w 0x19946dc8bcd1179 0x4d428680790a66 0x2f3665c88968ccb 0x199425788b1114a)))) (q (q (q (w 0x1e42938533123e 0xfdc17e85e68ccb 0x1c6c383831504b2 0x13e46a4856901be) (w 0x14cc451843309ea 0x232c45f860103c2 0x4d42938665116a 0x1996286807906c2)) (q (w 0x13ec62b871901bd 0x159c5f984330c86 0x149c299880f1012 0x20544058c110d3a) (w 0xd8409a8665102e 0x2db2332c0790a1a 0x352427d84db1866 0x14cc41d843309ea))) (q (q (w 0x21042b38d510772 0x211c3ff86010a4e 0x4d4332883d1092 0x199603c850d06c2) (w 0x154c2a88a730ff1 0x2f3c6088a631362 0x2f344584c338ace 0xacc1628c33095e)) (q (w 0x14cc48f85270fe6 0x1f8c3fd87df0a1a 0x78a159c0790cca 0x19961fb83f9063a) (w 0x21b44158101114d 0x22a409a82771b6a 0x204446186010f6e 0x1fd44628a630a9e))))) (q (q (q (q (w 0xace03c82b31086 0x166c5bc80bd1575 0x21da48fcd430b3a 0x149c299887d1b6e) (w 0x2214402887f1106 0x143409a82b3106e 0xc0468842b380f2 0xfe2180c39f06ee)) (q (w 0x30ce5268bcd8b2a 0x163265ccbc110e1 0x11fc6cf850b07c6 0x33841bc837b04ce) (w 0x344607780f901fe 0xfe2514ca290b39 0x33441904c47988e 0x1e2435286a70c8a))) (q (q (w 0x1b0c36283fb0962 0x159c3f187ef09ee 0x2b5466683748f13 0x33366d1883495ab) (w 0x57a668c1e71b25 0x33a26c9c06b03e6 0x252c3b8879b0866 0x19403580b107c6)) (q (w 0x311c1c289710082 0x1e243f94ce9870a 0x31ba3c4c6c30cfa 0x1dbc38c84c10232) (w 0xedc3f9870b16da 0x168425887890772 0x7440588b830166 0x44069894d023a)))) (q (q (q (w 0x1e2613d8361026a 0xe542538cc507ed 0xa41a483af0d52 0x33161a4835b06b2) (w 0x367e2b385270fe5 0x21aa6d1c5271081 0x36de33e86a909ee 0xebc4328c6f10d5)) (q (w 0x36de65c8db70d86 0x12b42b38cc51081 0x13ea6dccdb7154e 0x2b526d7c7f31b5e) (w 0x1c761c28d930e3a 0x1bd26ddc1011aa6 0x124c2a88b770c86 0x298c34e8ce701be))) (q (q (w 0x32e46668c111362 0x2fc5b646f59b6e 0x7445c185a107fa 0x252c3cb806502be) (w 0x33a61c28ce9074e 0x2fcc5bb864318ad 0x33a4077835b0cfe 0x30443f980df0e32)) (q (w 0xd8409a87e30f12 0x36bc3fc838512e2 0xd8409a86f51b76 0x21ac1d3871c81bf) (w 0x298c2ca84a707f2 0x37c2b38d9f0202 0xacc03c850d0a4e 0x24c40ef8cf08deb))))))) (q (q (q (q (q (q (w 0x30442a985510c86 0x1a745318ce719aa 0x34123c4c8a51136 0x315c1ac835b0e22) (w 0x136c25586bf0c86 0x13dc27d86850cfa 0xac467347898f12 0xac63c4869d14c6)) (q (w 0x211c41d8c6f1081 0x1d0463a42b18562 0x15ac256809d16ae 0x1e2405988ae8f13) (w 0xff41fc8cd5074e 0x1ac453184930b2a 0xac42b388bd0d3a 0x1bd40848043024e))) (q (q (w 0x1e428681350a66 0x2c237ac2b304f6 0x364c4b8871d07c6 0x2c238ec3850202) (w 0x3fc6c9815f03ce 0x94463d478980ca 0x10cc5b083a706ea 0x21f443b88610bfe)) (q (w 0x143429385330e3a 0x1e444182b3070a 0x179263ac6f50f56 0x19f434086c3150a) (w 0x31d43f44a8589ea 0x31bc43b4c758dea 0x424093887d0a66 0x1e4441850d18ea)))) (q (q (q (w 0x10fc2854c758dea 0x159c43e81270a5a 0x1e437a8c750ac2 0x31d607c801a8deb) (w 0x23f41c9820f02dd 0xebc1a488ed072a 0x1c74436816f8d52 0x982674c7b7026a)) (q (w 0x252a678c6e70e62 0x30dc1ba4d0587c6 0x1fd261bc3a70d7a 0x3fc63a4d9f99d2) (w 0x25b4481829c98eb 0x1a1434085e504a2 0x22742ff843309f2 0x22e4421850d0f6e))) (q (q (w 0x2ec18981e29b6f 0xa726ddc3f907ee 0x14cc6db4dbd92da 0x424093812302ae) (w 0xacc1c288431b3e 0x1bd443f80791186 0x367e135829c8deb 0x2b526dbc0f90f31)) (q (w 0x2ac0e88adb95b6 0x1e14032878902be 0x255c3de893f1b26 0x1fec6888385024e) (w 0x14b421f8127070a 0x7440f38ada927f 0x2b6e1c28d9302be 0xa7419283330161))))) (q (q (q (q (w 0x8342f24d118492 0x13e2519ca330e1a 0x28cc6dfc4db01aa 0x23b447e8489005a) (w 0x124439844b089a 0x22d409a8adb0e3a 0x17fc3fd84330f7a 0x36f2244c433149e)) (q (w 0x179412889030f7a 0x55c27c86850d02 0x17fc1c281090246 0x232c29988a30866) (w 0x287c244471d8a1a 0x143429988a30e3a 0xacc49f88bf1196 0x1bd444288c500f2))) (q (q (w 0xace3c6864880f3 0x1e637a80791091 0x26ac2c685470335 0x1c7625388348deb) (w 0xf840588d771b4d 0x142410f804707c6 0x2974539493f9b0e 0x298c35884930aa2)) (q (w 0x2f3c30088250d3a 0x74455b4a1f9822 0x8c450b8a3d1467 0x287e50f8a3d862e) (w 0x159c249855114e5 0x20a434e8a630d62 0x30445e78601104a 0x285c519828c94bb)))) (q (q (q (w 0x2972519c3170462 0x287e3008a33143e 0x24fc548ca911ae5 0x287e2ec8079143e) (w 0x330255bc5d9127d 0x298c3cd854f0856 0x233c4148a351442 0x28cc50f8511156e)) (q (w 0x1fca50fc0790c02 0x1a0c6854adb8a22 0xe9c1bf82510bca 0x10c42838561149a) (w 0x29ca685c6010a12 0x342c3f985670a22 0x1ac453184930aa2 0x2f3c60887ef0d3a))) (q (q (w 0x180403c8a33143e 0x28ce3138d44943f 0x2972539cd0d06bd 0x180409a8d811522) (w 0x2a466b9882894bb 0x14445318d810a9e 0x2976300813514ba 0x13da685c42b007d)) (q (w 0x1fcc2b3851103c2 0x287c084812714ba 0x312c3814a1f826a 0xd2c1a682370dce) (w 0x30441ad835f0fde 0x287c0778101179e 0x297605f85a0943f 0x190c49881df07fa)))))) (q (q (q (q (q (w 0x154466a8ce71822 0x159c2888a630aa6 0x49c55b4d0d8d3a 0x202c03c8d0d101e) (w 0x2ade50f87df143e 0x287c55b81010fbd 0x17942de8844943f 0x29341d3837f04a2)) (q (w 0x142421885070ac2 0x35166868840956f 0x180441e8079156e 0x351255bca1f0ffe) (w 0x287c41e8ab7024e 0x2ade08087e2943f 0x21bc22a84511405 0x298c2a784e109d6))) (q (q (w 0x11562ec8509087e 0x2ddc2708d0d10d5 0x1152501c69d14c6 0x115603c8a03024e) (w 0x280e0938be10a0d 0x200c68683af101e 0x1e437084551016 0x280c4204455943e)) (q (w 0x115441a83af16d2 0x1f9a22aca1f00f2 0x3bc0808a0391fa 0x115650f8455156e) (w 0x24fa50fc491194d 0x10cc2604d45824e 0x2de40d985a109f6 0x1da43a483c90122)))) (q (q (q (w 0x154c2a886e50dde 0x2fcc6a1891f0c86 0x21f42b385111aa2 0xd8409a87e91a8a) (w 0xe4443c85d900f2 0x2fb23a4c4550d3a 0x1d245f6c8610692 0x1d2622a8805106e)) (q (w 0x1d246c0c1010fd1 0x31c455445588aa 0x1d26093816502c6 0x21b2694c5bd1a51) (w 0x210c3fa8277127e 0x22a42ec8135024e 0x153c4534d879022 0x20ac6d3c7b714c6))) (q (q (w 0x22a409a87f51b6a 0x370640888430c02 0x3354361856f0cc9 0x4d445483af0d52) (w 0x361c45c8dc110da 0xb7441546659022 0x4d43fa8db518ea 0x210c30088a90bb2)) (q (w 0x115443f86651022 0x9dc42142dd80f2 0x204443f82dd10da 0xb7609a84551152) (w 0x58406187d3032d 0x27cc02380b103e6 0x2664093893f0a12 0x11560b98da48187))))) (q (q (q (q (w 0x338c332cc950ba5 0x10ec453882d14ea 0x13ac284841f008e 0x351451e8a630a9e) (w 0x2a423e9c079024e 0x153c2a88493189a 0x26c45318c11179e 0x21023e9c7d3114a)) (q (w 0x1f4e03c87d30186 0x182c6a48d250fed 0x10c421d87ed0a36 0x49c6088bcf0a12) (w 0x1f4c3fc87ef0fe6 0x36ca3e9c2dd00f2 0x35223e9c7d305ba 0x21944378d2519c6))) (q (q (w 0x298c34e84e116ee 0x2f3c6088cb91372 0x141c2b085090862 0x225c662493f824e) (w 0x26e449f851b10ca 0x49c28385611972 0x24fc5e08834927f 0x1e409385070ac2)) (q (w 0x13da49fc7d305ba 0x14440f08c4b0e52 0x2ddc2708aa710d6 0x3334608869d14c6) (w 0x1f4c1b08135127e 0x1e406187de83c3 0x1ffc4058cc51006 0x78416e815b03c2)))) (q (q (q (w 0x53c1d38c328187 0x3ec3fc879714c6 0x30c16e81010206 0x10746d480b08187) (w 0xe9c4e58c2b0346 0x182c3618d431a92 0x141c43b85610a36 0x14244dc89f30862)) (q (w 0x1eac43c8361024e 0x53e0808a350722 0x1a7440f8c731a8d 0x153c2a885531ae6) (w 0x21f42b38511123e 0x1e409a869d029e 0x2fb43f4888310f2 0x30c16e8805106e))) (q (q (w 0x20ac5978db48187 0x9dc080886d1b4e 0x204445481350fea 0x30e061887f1086) (w 0x17fc21980a51509 0x47c07c8164814b 0x255c07f841c829f 0xe140938749140a)) (q (w 0x7864b5895082b7 0x78213bc04102c9 0x1c4309896d00ce 0x1d2407c815a83c3) (w 0x27fc1fc415b870a 0x79c6a98ad485bb 0x21dc038816703e6 0xe142b38511014a)))))))))) (q (q (w 0x1ca60918d8c89c3 0x2c8443e85110125 0x24ec081841c8127 0x255c21f80710fa7) (w 0x1e40938749140a 0x22aa49dc0c3070a 0x4041c281631b26 0x33ec0f08db8927f)) (w 0xe140b481f30162 0x47c08481010882 0x4dcc93f0246 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,201762665545732),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(51,1044945627757355141),(57,56524071293054690715107462),(58,4056937535863762914958918949142660),(59,900812294115631236),(60,76775054664260659010805878),(73,38385353056550595999774754669186523200),(78,1824000733125787664),(82,3732416491514034475475223639154761),(86,3726467505962992566307),(87,828762947891437715),(88,95668115996806),(97,628941246887245574288060702838),(101,105015240040582),(103,8560230603689764896913),(111,21011472488624275281114542522001970346763181817921),(114,5719862362221961777611530613981203),(115,963857191877664917),(142,102815008759955),(151,65289927250954462520598674),(152,963857191877664914),(153,117659959255191),(167,65288783485254154289569928),(173,7969961814379067580569),(174,7121298996998213705881),(183,571992890763812888),(199,12953501750),(210,549474892626935839),(222,554663635604186041877978603668),(225,869297544702009501),(228,101167352037535),(240,4381498186133170768381593701728390),(241,29017097570010325697363984),(242,29017097651082266016989200),(268,14499532685342140456964),(270,71335257271255916770336908),(271,8486358060652213633174),(272,788225053687054499),(274,3837170491702391414819),(295,70124486732195721007661188),(314,819750800968704162),(315,7969822186296669536391),(316,1035927981531652258),(329,4381418948600595886251992049705010),(344,313095338472947026053108157423972042080278),(345,1765480330611736622),(353,56221544649715656311455884),(360,7416311779893550694536),(363,887268507200036900),(365,12819243073),(366,828762947890716704),(371,11275149364),(383,544741980111296145086623473714),(384,8486358060652280864936),(387,391847256133115929),(389,8523359637389176021158),(404,97318390186118),(418,193132550214457578549212741636),(436,34088551759894),(440,126450682634277),(446,7010591510957521100953),(462,58337570662409229239976070),(477,531457195314110505),(481,572022030372134943),(503,628931575259332240216985731235),(504,7084410011900531949695),(513,1157531219388579990),(516,31435318297265438351171601),(525,887298196832829572),(526,109412279795844),(535,112163609419908),(538,179226167279687),(539,179227241021511),(540,179227241136199),(542,14362935495),(543,15436677319),(544,15436792007),(554,6899798442230055862412),(556,1071983719471456422),(568,1824016129241759820),(569,1842001386934575125),(570,923326993851793540),(573,218258830065735),(574,35738087776304),(575,986377388634980484),(576,1058434982672908420),(578,128657491853447),(580,1557152421815971691881267684596442907898273468672815669301),(593,300845505733192607123278528083850012336273),(595,69823350923296),(600,436900846807654432),(601,8302025711408915816588),(602,15089675361768039424004),(603,574470677118281420653844545669),(608,1513254010118275088),(609,1513262256791060496),(619,1008921229187940496),(622,1787978535861379090),(624,19732413224621024047826407038367123520803666845760),(633,292185285143130405016711774231),(639,67405547480326508163293320),(642,53330676391953),(676,999919526551707805),(696,14462679751585358856222),(697,12913288357932669026334),(698,12913288357382577635358),(708,1144037465621479638),(709,1008928926708973726),(710,1144037465621479582),(711,1144036915530088606),(716,53331750248481),(739,14905446649199623692322),(746,66498889738836572392669220),(761,1044962120431427623),(772,1035937876733141093),(783,4501537039771236974642),(786,633895425966095133300089233584),(803,1648378493627318318),(804,1648386740300103726),(815,83017289097254),(818,3837377668280903606308),(826,974901),(827,17047404663),(866,69826371108926),(867,3837319124235667931153),(881,30224768984008544149979140),(882,1751958535203831884),(883,216056316706820),(884,3320567072149536391172),(885,218255339962372),(886,220454363217924),(887,1806001730732277836),(888,1783468336479453200),(889,224852409729028),(890,76775054691264662911295636),(893,3252489),(895,3219725),(896,1751943139087859728),(897,1765453937969971216),(898,1801489334743490578),(899,1805986334616305680),(900,3219733),(901,1842015131635269648),(902,153135582879563780),(903,3219781),(904,3252501),(906,3350805),(908,3252503),(910,837739354041778208),(911,3219739),(913,14955397168715014898983731820505481232),(914,3350811),(915,1787958191875989522),(916,571983915489817483382927458438),(917,572013781484757033),(918,3219749),(919,3350821),(921,3252519),(923,3350823),(924,3219755),(926,240183944073206745197961347088),(929,3350833),(932,7969961814929762885780),(933,3350847),(934,89070240825423),(936,1769972933713313868),(937,3252549),(938,178672921362436),(940,3252551),(942,32947139744651717431099436),(943,4095654622005155168302),(944,1783483732595425356),(945,3911142140323983638604),(946,118761014403205),(947,1837526928123871308),(949,463904850170945558),(952,900808995714924616),(953,774708206148550700),(956,982955825293259964260374749202),(961,756693807639068712),(962,1144003375592931454),(964,455614528965879823710009999493),(965,193140408490507962174721302532),(968,89070240825444),(971,89070912028804),(972,1035916984536039526),(973,963859390498111574),(974,729666712316706840),(975,89070240825396),(977,864780198695960640),(980,837765198806908986),(982,126456052408487),(985,61963942288379895728021637),(998,12550676639),(1001,497712046641380184698345660552),(1013,819744202422255670),(1016,128657491853468),(1027,9408708775135029731462),(1030,1013405584475791494),(1040,65893984305373307922112576),(1043,869299743993495686),(1052,1071983719269867686),(1055,6899906537417474179206),(1063,8043573144790947397772),(1066,842261651340263558),(1073,837758600931737658),(1076,633902376256387104910263689350),(1082,18112881600840248593723887170487468036),(1085,6899906537417474154630),(1091,8080516166485946712196),(1092,531458844581601302),(1093,85765464072229),(1094,92369446150181),(1095,455616946485482163241080733832),(1096,172883715516359266454637735780497504747524),(1097,58337570675921678262050950),(1098,62870636635070970534658181),(1100,106114751643782),(1107,544750141319921844904694808710),(1109,828762947555868816),(1111,7010586999660439797894),(1113,9408708775136170582150),(1115,1148524020670529670),(1126,123159664853081),(1127,123159665246297),(1128,3468384250457521315862),(1129,3579064714899979952159),(1130,4058752127206357917737),(1131,8523224525002375504008),(1132,140754602672303),(1133,1148522920890466438),(1134,71333670855769177309012108),(1135,23575861470594267242283024),(1136,884795),(1137,9445602257235738861721),(1138,11878801470),(1139,869297544165146778),(1140,32039854985043495507607556),(1141,3691421716),(1142,3959857188),(1143,9408740302525538148403),(1144,1148522920622030982),(1145,468429893160771625),(1146,486445391383207977),(1147,8707655931444088512657),(1148,8486470648442934992998),(1149,53330676531225),(1150,3959857172),(1151,55528894382121),(1152,8560118005452541993105),(1153,11073396786),(1154,463904850171019305),(1155,1153027620231028896),(1156,869299743725060230),(1157,140200283398314),(1158,716157013416116371),(1159,55528894382125),(1160,905318643394617489),(1161,29140413947945),(1162,3763523139640452431888),(1163,1810540),(1164,1941725),(1165,4058752127205888016406),(1166,104466155298973),(1167,21103969179240354177017323687147733016),(1168,117661167190105),(1169,35667370430758769427669033),(1170,999920078253711519),(1171,574474001664461016659886293110),(1172,4685909894469522219040),(1173,100065961246871),(1174,698125016612954162),(1175,69823350890544),(1176,32039854985043496313012240),(1177,4686022498754260066359),(1178,1004422574141300882),(1179,9445804952208547520681),(1180,833258850064269364),(1181,5152301559453374425771728352305270),(1182,97318120980524),(1183,7969817691493604991126),(1184,869292046204256390),(1185,58337570702943275355152518),(1186,8560158545546373832840),(1187,869295345141883030),(1188,869292046472691846),(1189,7010591510957722460310),(1190,6899906535218652323987),(1191,30240126828564),(1192,574469467638996418572978274436),(1193,1153061708312879287),(1194,56631627382820),(1195,828762948092846230),(1196,753723),(1197,8523653165),(1198,1040450275608436886),(1199,70126220757662197494259848),(1200,1148519072331456662),(1201,572022031244599351),(1202,8043699254927503499411),(1203,12550619199),(1204,77378373727311667429376134),(1205,8560118009301034098824),(1206,97318121750662),(1207,6778748973),(1208,6899911046515867852950),(1209,140200283332778),(1210,140200283332781),(1211,1148520721666203798),(1212,7099155351487940967603626408411166),(1213,3837377660033761067016),(1214,572024229395619902),(1215,68010047053911997807755400),(1216,486445391383273517),(1217,35736275525641),(1218,9371810715761507786807),(1219,29139474128901),(1220,869299194036560032),(1221,8523265057397478129798),(1222,1153027618821636249),(1223,67102393593621030745907350),(1224,102816619552941),(1225,218256615301124),(1226,1153061708313092311),(1227,842259452048605331),(1228,102816619421853),(1229,869290396399935622),(1230,753715),(1231,792728653582663789),(1232,69822948237334),(1233,9445881511201578803369),(1234,571993586896374400416123781254),(1235,69825297104947),(1236,571991241496346666),(1237,139653010940059),(1238,499958389490360388),(1239,10846928735012479344649),(1240,1040492),(1241,986394433817075869),(1242,25993897523213369436422148),(1243,59380540940324),(1244,12756480789839764370603425878051843496234268510402171571470401),(1245,77380661335255885706281094),(1246,9445602261084029558918),(1247,571992890763812890),(1248,1148545463832068262),(1249,64986884076261718455615622),(1250,10805059646),(1251,69822587350213336656715910),(1252,1013430327178879174),(1253,193137991266184148706750873616),(1254,311984466277949306299178270736),(1255,9445602264932320223377),(1256,106115422937242),(1257,3800358072196287201288),(1258,3800484172986323378212),(1259,884835),(1260,59380608049188),(1261,968375087236694169),(1262,32439150157865),(1263,486445941139406884),(1264,328785314464317460),(1265,119859250946199),(1266,128655344099495),(1267,8707786537483153735837),(1268,6161744002556537618502),(1269,855785096552456355),(1270,9445795929614049476777),(1271,455615133428830169469295992983),(1272,10805059632),(1273,1040434330542137494),(1274,90713266470932),(1275,968378385771602073),(1276,1153061707037991102),(1277,8117436673482216865932),(1278,3246955742287815188500),(1280,968378385838825625),(1281,102265050800148),(1283,779216205030457393),(1284,968375087236694163),(1285,463906499706937385),(1286,101167351906367),(1287,1040435979876753577),(1288,24483625881584896663863312),(1289,1004422576154566802),(1290,55529297059881),(1291,35737148137504),(1292,9999654962),(1293,4353927054535982620742),(1294,76773283538110211515326565),(1295,4021714505177285935108),(1296,102815948365981),(1297,4353895527688249614374),(1298,391847256133091353),(1299,1143983578141761573),(1300,64987068390532783717154848),(1301,454893802491289620),(1302,193135270555792614949463916548),(1303,3691421732),(1304,1071984270166909129),(1305,8744738593318530015318),(1306,6899906528621112754323),(1307,121503283060772),(1308,31435650374687562276151304),(1309,531454996156563478),(1311,9445800448059164459184),(1312,140203303690438),(1313,70125113957525223174881433),(1314,1053966022762799319),(1315,9445881489759491326086),(1316,8117346601489669456017),(1317,77380661164109754017226886),(1318,69826907979838),(1319,4353868500592994476102),(1320,6174449684),(1321,905324691513983121),(1322,15503581353),(1323,1040434329870999715),(1324,6899875012220888047756),(1325,131403183644834),(1326,3579091737046426058769),(1327,118761684983831),(1328,9445602264933259878560),(1329,1040476),(1330,58034416793731346417614912),(1331,7563944286425543966854),(1332,1008906378532003876),(1333,50581092016169),(1334,6174449700),(1335,7416383839136856023180),(1336,62870636635070971071570060),(1337,238718820213260297),(1338,94569274712101),(1339,30240126902313),(1340,1153052360249286801),(1341,123158725328985),(1342,130857454854279),(1343,92362533871653),(1344,140203303690406),(1345,7121303500597303394344),(1347,69826908110910),(1348,995415928669397190),(1349,1076465322825826422),(1350,855785096552505513),(1351,11074183221),(1353,860279345967980594),(1354,999917878961709203),(1355,12550750271),(1356,129205368479917),(1357,55529028624425),(1358,1153027620231053345),(1359,9445881510651823202480),(1360,1153027619291398207),(1361,531458844581601318),(1362,7896044202903877705786),(1364,14362787959),(1365,463904850171043881),(1366,94561557094437),(1367,1582183945549855294934464673742852),(1368,7416460407477615337608),(1369,292180448849484069200078495783),(1370,311984466314865314643757482000),(1371,10268876852),(1372,1153061708111863998),(1373,23576414872910430543740944),(1374,29620711947609596695445539),(1375,972886381230612566),(1376,9408902454662783312048),(1377,1153052362061488304),(1378,1148524020603682976),(1379,1153052360450637933),(1380,38387305910397901178519568),(1381,539807145985594446414204797064),(1382,77378373718300619548393624),(1383,8707655931444424056965),(1384,756688303839027224),(1385,140754603040958),(1386,57430765657765662059315344),(1387,8191327264457341984921),(1388,12752183431),(1389,117658213949529),(1390,1153061707172241598),(1391,3246910701343672049672),(1392,9445602264933259804825),(1393,118761685827679),(1394,1004372544080232510),(1395,104466155413667),(1396,104466155430061),(1397,698235057715132394369278263314),(1398,104466155282579),(1399,69822948237350),(1400,9445881507354093740233),(1401,3984965149811403948052),(1402,968378385838825619),(1403,8523710556),(1404,486445941139087396),(1405,1148549307223376006),(1406,8117288054688406003765),(1407,3837386668332527419400),(1408,9445881501854051991686),(1409,140200686084266),(1410,6789181034780523896965),(1411,1013416031782543520),(1412,71939609518613187676946601),(1413,4353823444802960932889),(1414,218256615219220),(1415,4353927054535982620710),(1416,9408708773487305949344),(1417,1148548761762881719),(1418,1144024266716463193),(1419,900819991233503286),(1420,1144037465016746073),(1421,8264871011734195830873),(1422,7895936130260004798553),(1423,14497276039),(1424,1040449723704877209),(1425,4095668132804037279793),(1426,990910678767476869),(1427,842273747243442339),(1428,3286111874179291240596150509764612),(1429,9408852908468805566609),(1430,70730204146716229030150216),(1432,77380661263192244219936902),(1433,123616244075262640916799518),(1434,3726571092053426774024),(1435,3837170490052855488520),(1436,2393517470617405200426043208499204),(1437,7896071189864206508055),(1438,1783474932475453458),(1439,140754602672223),(1440,11275640979),(1441,1053962173263855674),(1442,35738289020969),(1443,1053962173263740972),(1444,32038231518424479794610180),(1445,33549388792942766262992900),(1446,33551602663459632055566352),(1447,1053962173263904832),(1448,128657491853364),(1449,3837107435809445978117),(1450,990910678767403141),(1451,38387305919409498479771664),(1452,4353895527687310065702),(1453,463926291654434857),(1454,3763460089245669244944),(1455,38387305919409498815537198),(1456,572010484828979259),(1457,5354813653491273922465216791248900),(1458,7896035226495579521173),(1459,680091923922452488),(1460,572010484829003835),(1461,486445391383273513),(1462,14610393306415957008400),(1463,104465886920727),(1464,70730646931626592939688038),(1465,617041529609068564),(1466,1053962173263708200),(1467,69827176611919),(1468,572024230804463647),(1469,35738087710761),(1470,35738087587871),(1471,35738087579673),(1472,405371249087438871),(1473,53332220174368),(1474,4353900032386247475235),(1475,3837251552646923583513),(1476,468400752277372933),(1477,3246919713490326421521),(1478,3246910701343672049684),(1479,56631627194404),(1480,486445941138989091),(1481,680091924392255496),(1482,14462819353826146312208),(1483,12214788148),(1484,53330676416537),(1485,1153027620230922289),(1486,1148524020201087126),(1487,531457195313979417),(1488,71334740861516989100040349),(1489,140203236311145),(1490,35738288906265),(1491,59243748473242993550229637),(1492,3837377657284981891077),(1493,119686534126683053747322905),(1494,531458844850053142),(1495,425883413369146834369548369936),(1496,53332488683599),(1497,31435318297265438485454873),(1498,3579064697305511960584),(1499,141295700705376),(1500,35736879570961),(1501,14905257468874591666192),(1502,4686022466316049661978),(1503,4686022498755333808183),(1504,572022030170857531),(1505,69825297129531),(1506,5638727773255976118991888419274760),(1507,193134666092914339429807702032),(1508,1071984270166646947),(1509,1071983718397567139),(1510,436901396898914366),(1511,69823350825001),(1512,2109588495269298967992738181750792),(1513,30529029805962833669799940),(1514,104465954168871),(1515,140754603040990),(1516,4353900032387120152614),(1517,4095654622005155168305),(1518,572022030103961662),(1519,1346637318593495086),(1520,122604070289470),(1521,8707732492637753811089),(1522,5977452229146031833140),(1523,633902075020948267349203140680),(1524,1076430138118160478),(1525,1153061708313116735),(1527,8523368657784315240595),(1528,20272937941219549022894557490112086034),(1529,572024230268117079),(1530,572024229194113079),(1531,69825297129527),(1532,1148541614534877382),(1533,216057726263300),(1534,215425142586392244015402713092),(1535,1058448727910678691),(1536,32039744327098153717481476),(1537,572022031244574771),(1538,38387305919409498479984711),(1539,571992890495377430),(1540,454892702778163205),(1541,8707854107422362206348),(1542,3173164278886158188548),(1543,7969822186295729070101),(1544,69825498456095),(1545,53330676473887),(1546,1941563),(1547,31435318297265438351237145),(1548,1153061704890245231),(1549,35667370430758769427931209),(1550,7342335617775384059926),(1551,3579091736497542848537),(1552,572022031244836955),(1553,33249297426088779860983830),(1554,38387933023129164310626320),(1555,14647169698224553762867),(1556,102258474033189),(1558,310767067597021202),(1559,486445941139406916),(1560,1810554),(1562,1008859096646230053),(1563,30575955955430932866762024067392913471),(1564,56221544649715656646959237),(1565,314468809833471633321965903888),(1566,3984965149812410720297),(1567,193134666092882810383789850628),(1568,36875964177441127523450905),(1569,218256615178265),(1570,59380608049220),(1571,55616233081580814252646462),(1572,7895936133009253769302),(1573,53330676359185),(1575,262472608100391528860559532080),(1576,3914960668636651497293875316981847),(1577,4353724369459785146409),(1578,14610298741271021862988),(1579,1783492529762345038),(1580,9445881513402145833161),(1581,794715),(1582,140203236532439),(1583,1053962173263577112),(1584,571992890495377446),(1585,4685936901221664596009),(1586,4353827965996116631574),(1587,193135270740314107678650736649),(1588,4381532824272802590414346522083366),(1589,193135270371347694958948777988),(1590,1769972934183198798),(1591,35667112131297494144983062),(1592,29140413898787),(1593,876589),(1594,8264871014483444801632),(1595,9445804952208480247977),(1596,35667112131297494145056841),(1597,292185285143112391168226803750),(1598,436900846807162889),(1599,140754603008159),(1600,1053968771273293926),(1601,122060220735686),(1602,1148541614467645639),(1603,153135583013806084),(1604,923333042709495965),(1605,129208187412646),(1606,129208120172745),(1607,91882088771732427979923472),(1608,14647169687227289714692),(1609,468429891147571236),(1610,55531981414441),(1611,1040435979809530009),(1612,4353900032388126613551),(1613,119687235224578136406892576),(1614,140203236270263),(1615,7969822189595405746312),(1616,65288746528717261757423752),(1617,572022030170857527),(1618,8560081976655388672039),(1619,2804229396312455528452),(1620,6778429485),(1621,118210789040281),(1622,7416419880578258722952),(1623,8634058123378244501636),(1624,57181383073837),(1625,876645),(1626,454892702174224403),(1627,1053962174068924549),(1629,7969822190145161576581),(1630,1040432681274597526),(1631,3246955748884884955141),(1632,990902432094724249),(1633,117658147291287),(1634,4685909886771397091381),(1635,70125113957525223174865041),(1636,70125113957525223174865049),(1637,831925026319303464896424378384),(1639,17114341551),(1640,783714856385847430),(1641,1143998427992055934),(1642,572024229798092847),(1643,292185285143085369019565654038),(1644,70124486732196270763475077),(1645,8560118007651766509701),(1646,8560118009301034123397),(1647,1148519072331587753),(1648,12349530247),(1649,13422633001),(1650,1153061708312830135),(1651,69826908110942),(1652,37222095981406301959251883470505910325),(1653,262473817026211141840735059986),(1654,1783492529426800718),(1655,8117409651884117090444),(1656,16322195845417702990692356),(1657,3579082729848782200849),(1658,999917328065290387),(1659,1071984270166532259),(1660,89070979162164),(1661,842274297670394025),(1662,1040449724912951465),(1663,869297544769233062),(1664,296760788041313190439944448717391366594693),(1665,486445391383437348),(1666,56524071293054690513903766),(1667,1144042962843959422),(1668,3837377684774920298501),(1669,7416329789343385321605),(1670,38387748668289965523320897),(1671,129205167038618),(1672,455614226734465457947457683590),(1673,119687235161515096971542558),(1674,5152276789468475225108085965226110),(1675,67703683253561269877547016),(1676,218256615178244),(1677,58336906516562834594365585),(1678,999920078253678749),(1679,129208119943341),(1680,8117553783565471350924),(1681,463901001746030614),(1682,38387121451959413522022416),(1683,6778789965),(1684,56631627194409),(1685,1144014367621652543),(1686,212949262803023434589264822288),(1687,688321261383786147337877004296),(1688,120409275457693),(1689,6899875013320668119180),(1690,55529297059885),(1691,3246847650948486168593),(1692,66498447125092136012382340),(1693,1053965472738410592),(1694,6088146206586530070661),(1695,1652863947285708816),(1696,3579064689608527888401),(1697,572024230804963375),(1699,314473646569893875051563532364),(1700,31435650374687562276347921),(1701,55528894341140),(1702,1148544911861424294),(1703,1787966988774432789),(1704,69825498636350),(1706,549471593689358362),(1707,8707800064226497896588),(1708,53199119402182096639008866),(1709,65289926931165901346029591),(1710,54429986775078),(1711,1148520721598955670),(1712,55528894308372),(1713,31435502800738821360656454),(1714,70730425507637967457575008),(1715,140203236073638),(1716,4353679326865300594707),(1717,531454995149824019),(1718,90716957892709),(1719,262470492037476332242832039966),(1720,140203236188329),(1722,5054876298941074817092),(1723,905319193217540233),(1724,2150158270771006113733280138633246),(1725,4353679326865300561939),(1726,1071986469257216049),(1727,4381473423100591276289134458617989),(1728,105563385143360),(1729,65288783381669163501232261),(1730,1153061699789250623),(1732,1148518521636069520),(1733,1044962120432017571),(1734,69822255308815611099938950),(1735,128657491853412),(1736,35737148063761),(1737,55616823408919120069165201),(1738,4381532844222661455497714086346886),(1739,127006882062505),(1740,65289410679057909309145233),(1741,869290396399902854),(1742,9408911452514041708695),(1743,55617340003333672759754888),(1744,9445881510651353235601),(1745,119307279974452),(1749,2576168112700755123392741259296844),(1750,900805694293991495),(1751,569517102982024565017629360150),(1752,29017097570010325697363977),(1755,69519212080070323577323622),(1756,2832507737213681215226483874811164564388323350),(1757,29017097655594662542688280),(1758,55616823449457564566225030),(1759,4353827965996116385811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2287146,get4 s2287146 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2287146 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c40588cfb1b71 0x42409189b900d6 0xe1403c8ce1127e 0x7824dcc93b0186) (w 0x53c0b28c9f0086 0x26e4467810100e2 0x1104061838500f2 0x283452649b99276)) (q (w 0x2cc50849ff870a 0x74410385a10962 0x12ac1ad80ef02d2 0x13dc27d84430d0a) (w 0x27fc08481231b5e 0x29341db83b9070a 0x81e3f985670fc6 0x1c406f81090561))) (q (q (w 0x4d43f98567040e 0x1e449d89b915b6 0x190441c40df8186 0x298c16e859519ce) (w 0x37c590838504de 0x78443b40df8186 0x1384052811f0246 0x110443e85670a22)) (q (w 0x30c1c2807902b6 0x24c3f488830f56 0x24e061838501be 0x252c05883e110d9) (w 0x31d40f981e711fa 0xe140b2816701de 0x27140b340df8f6e 0x303c1fc4207986e)))) (q (q (q (w 0x308c34286bd06b6 0x17fc103810909f2 0x10cc6ba80a50866 0x78444e42078bfe) (w 0x47c091841f040e 0x33a445c844109d6 0x1edc1c2815b0202 0x1fd4531854f1186)) (q (w 0x81e43f80c300f2 0x1c40a78c9f03c1 0x40422088cf029f 0x1fd43db838502b6) (w 0x210c0618079040e 0xc2c4f541e18126 0x47c091801b0162 0xe14032806b06f6))) (q (q (w 0x37a103c26f0f6e 0x1fd43db83850e52 0x210c0f08b21040e 0x24e06180790126) (w 0x2f1a061c1d716f9 0xd3461640df96f6 0x7861ac835f0696 0x81e1a5834d0e19)) (q (w 0x32541ac835f1a12 0x228c30588c90472 0x287a158c093026a 0xb761a5834d0056) (w 0xd641af85d30ba2 0x181c185c239192a 0xac422188c909c3 0x212404988170126))))) (q (q (q (q (w 0x31b438142b18126 0x1ede106870c8e53 0xd642f288398052 0x1a1434084db06b6) (w 0x10cc244810909f2 0x228a244c1350bfe 0x2c642208489029e 0x1ef4465815b117e)) (q (w 0x40442488c5070a 0xe143de8d8c829f 0x295c12483ee82b7 0x20c40ad80650f0a) (w 0x47c09188c91952 0xe140a7826f127e 0x221403c82b11092 0x1e604987fb0126))) (q (q (w 0x24e34386bb0bc5 0x29720a7c4af1699 0x124c2eb415b8176 0xfbe2b38bf68563) (w 0x2992244c121132d 0x14ec5e946bb81fe 0xe421748cf8926 0x20dc54d88809277)) (q (w 0x265e0eb8b32927f 0xdaa4dcc0f90911 0x356c4d049c585f6 0x2f4c2e949ff8d52) (w 0x284612d8b0e940b 0x28f60bb8d0f002d 0x314a52ec253190d 0x7140c14a65876a)))) (q (q (q (w 0xd7c6a785d28307 0x1ac43178c5706b2 0x216c3038239192a 0x2a1653288530d3a) (w 0xed45318bcd17e9 0x2a144008a918d3a 0x2a444194a8580f2 0xdb452f8a4c954f)) (q (w 0x2a1403c8aa694bf 0x1e5425e870a950b 0x210225ec6470ebe 0x60c1d243ef87de) (w 0x28843d14183873e 0xd1c52f4adb9372 0xaec0bc8cb694bf 0x2c861cf83a115b6))) (q (q (w 0x2a14402893f1099 0x356c444493f80f2 0x180c2198c7a950b 0x299442c450f8a1e) (w 0x24fc43f881100f2 0xd6249fc93f1086 0x1c0a532c9930456 0x34ca282c6e70a0a)) (q (w 0x9243f54b2f864a 0x24f41744b338496 0x2df605f85a2969b 0x286a5e3c20d04c5) (w 0x4244444a1b8bf2 0x21c1258b4c979b 0x28bc06a8838969b 0xd1c1ad8c61180e)))))) (q (q (q (q (q (w 0x2fb611f8a2e9073 0x15445f98dab1361 0x298c2b38d0d0aa6 0x2fde42988570d3a) (w 0x20e629381351072 0x149c41c83ef1065 0x1fac01c82e887df 0x206c51083351666)) (q (w 0x122442d862d1952 0x40442584eb1362 0x298c3f28cc50a9e 0xfbc49f8a9110a6) (w 0xe603c8aa700f2 0x1e401c8a9117ed 0x13d41b38bd88073 0xfbe2ff843309f6))) (q (q (w 0x1682244c6051359 0x122425e89310812 0x21e420f88810c0a 0x220c30785ea8813) (w 0x354467383ef0c82 0x21f443b843d0ace 0x17ae28685270a66 0x207a41cca5f10f9)) (q (w 0x22043028cb11642 0x243c40f4a5f8fd2 0x92c2158ba69523 0x2a443f4807115b6) (w 0x218452f88771102 0x21f441c83a7077e 0x20e62f58d81068e 0x2fcc43b83ef0811)))) (q (q (q (w 0xf1c34e85671a86 0x106a1f7c5111aa2 0x22045488a2115da 0x218427583ef0856) (w 0xefc2a785530aa2 0x1fa46a8891f074e 0x17ac41c85670a22 0x1eac43c81351b02)) (q (w 0x24fc41b869d068e 0xe603c8039109a 0xfbe12482690541 0x2ec1798b7903c5) (w 0x4d4360892f07f2 0x216434e83b51152 0xe601c887f00f2 0x2a8c05d82ef0689))) (q (q (w 0x14121a2c3f707f2 0x15c63544098456 0xfd45be870280af 0x14163a88c4f0762) (w 0xa444480d50689 0x31cc6bc8c4e868b 0x18cc28245eb9826 0x1adc65983450d42)) (q (w 0xd6c6098a2f0d66 0x2f340b04505868e 0xfe43fd81d10202 0x247e06987849073) (w 0x10cc15086131145 0x98c3c284f900ca 0xdbc510857504a2 0x36c06a887302b6))))) (q (q (q (q (w 0x1cf4398877d01a6 0x1c341d883a9061e 0xd144188c4f0ea2 0x32cc1118243045e) (w 0xd6c6098a2f121e 0x205c1a388b5026a 0x20401f492f8ff6 0x40c125842b0162)) (q (w 0x2a542838785024a 0xe7c57389ab056a 0xe9c1d488730742 0x1c441c80710f7a) (w 0x2c6428d88311146 0x22d4282890f0a1a 0x232454d8817068e 0xafc6834505918a))) (q (q (w 0xe7c4dc81790f0a 0xe9c1d488730742 0x228c214842b07f2 0x2c6428d859709d6) (w 0x1fec49781010a1a 0x14142a785530aa2 0x217c46288c91536 0x212401c888500f2)) (q (w 0x35bc62740398072 0x123c15840799826 0x1a9c2b286c28563 0x1b9c37c805e857f) (w 0x20fc19d88f680bf 0x8e4118875c8a0b 0x24be63e81469073 0x19b249fcc731af1)))) (q (q (q (w 0xbe42f149ab8c82 0x2d5c3b78cca9373 0xc5c59a476f8e16 0x2a460e48dbc94bf) (w 0x1aba54ac25718cd 0x182c1464aa78c5e 0x4ac2834adb80b2 0x2c8630982a09633)) (q (w 0x6f60bb81bd01d9 0x26da599c1d90e05 0x3e45f24b7d8c5a 0x2f360358168974f) (w 0x184c4b68cc70161 0x4a40b880ec97b3 0x2f64135829e82e3 0xd125ecc61312da))) (q (q (w 0x1641454be5834e 0x21c0bb879e97ef 0x303e51081a10336 0x8561c9821504c5) (w 0x78a5d5c1d31755 0x5cc1944c2b8356 0x33bc0458a3c985b 0x5c0078b2c9867)) (q (w 0x2cce0e98b32965b 0x28ba406cb2f1019 0x301c1fc88eb17ca 0x30de5fd836c97cb) (w 0x3136021812d0161 0xa72630c34d06b5 0x127c49d4c6d80d6 0x2a8e33a8aa29277))))))) (q (q (q (q (q (q (w 0x346a444c6751111 0x1a5c5114c7b83fe 0x28d607e8a349447 0x28ea523c6db148d) (w 0x4c6884a3b8cea 0x28462fe8a10992b 0x34523c4c0090f11 0x33840394cb79442)) (q (w 0x32e60048d7e80e7 0x143a629c67518a5 0x3384548450f8d2e 0x12f625784bc9523) (w 0x2a12663c0a11a01 0x2ec43b74a858cea 0x284634c8a108edf 0x233a665c6a31aa9))) (q (q (w 0x11dc66348cf895a 0x24fe189893e998f 0x30aa204c23d0811 0x30ae1fc83f70176) (w 0x6c40d689a706d9 0x1aa410a8aee835b 0x300c51241b1869e 0x5dc3cc42158d2a)) (q (w 0x3336137837e9807 0x1e52674c6330b9d 0x188c0d886470e6e 0x2bbc4d486c105f6) (w 0x17e444f41b1869e 0x124c5f84d018bfe 0x34362ac8a3c97e3 0x6f60de8d118abe)))) (q (q (q (w 0x345607e81050f39 0x346e54c8d3118bd 0x360a699c68506b1 0x14402b4d458206) (w 0x353e11588e880af 0x2d526a9c03d0835 0x17cc1b44b558206 0x112a10ac113042a)) (q (w 0x18f45d045f38846 0x17342254ba18996 0x14ec26c84f49aab 0x35be26c84f69ab7) (w 0x13aa632cc651449 0x41400d4d739276 0x18f43394d7581fa 0x35fe08281a09af3))) (q (q (w 0x310c39380f11619 0x31960898c64961b 0xda26c0cb0d1755 0x1da42614d8384a2) (w 0x18c43b344c38e02 0x124c3b14d878c6e 0x26c45318c731b4b 0x36a62a88d869b4f)) (q (w 0x298c249853b1645 0x28f43cc4b239362 0x307a6d5c82f1442 0x144c4944c1f8ace) (w 0x24a625884c08a27 0xdb412f825d1459 0x325c4044daf86d6 0x17e430386051142))))) (q (q (q (q (w 0x8e41178874992f 0x199611c86649b67 0x2ddc3a885711a8d 0x8e40f086648ae3) (w 0x44004879c83c3 0x36e630986709b6b 0x36f6423843b1081 0x1afa532ca650dd5)) (q (w 0x28843cc49ab9356 0x370e1d38d309b83 0x3420bfc17f0fe1 0x371e26a8dc580de) (w 0xff25bbc69d16ed 0xabc0564d379a6e 0xabe31b86b6815b 0x2e0a49ac54b1269))) (q (q (w 0x25b46e24dc983ba 0x372e32886d69b8b 0x1b4c368858115f5 0x22944984afb8db2) (w 0x2e360d48b8c9b9b 0x35e6266833b1af1 0x162e0e3854b0b15 0xb926e7c38f06f1)) (q (w 0x1b6442c4c2d985a 0x374e1f283769ba3 0x37563788b0d11bd 0x21c43dd883f105d) (w 0x2bc636c8af09baf 0x31926ecc06f08c1 0xd244254c658d36 0x23c457d4ddb868e)))) (q (q (q (w 0x377626989ec95f7 0x236605888db11b1 0x2bea6efc2ef07ed 0x92c01f4b2b9656) (w 0x331c282406380c6 0x378e48e80b09bc3 0x37960cf80c50335 0x18aa6aac4391aa9)) (q (w 0x88c2824de78c9a 0x32461218c909bd3 0x37ae517823d187d 0x37aa6f6c52317f1) (w 0x340a6f5ca2f0456 0x23a2681c635047e 0x29926f7c6a10aa6 0x1aca6f8c35b01e2))) (q (q (w 0x310c33f87610aa2 0x264c6f84df386b2 0x1d843508c569be3 0x157c2ac8d3a9beb) (w 0x35361378d4c9bef 0x1ba2685c0691a15 0x1dfc2ba4df98a82 0x56c2d187190a76)) (q (w 0x4e605f81390236 0x82405183331871 0x92c0438d0a9873 0x34862ac8d209a17) (w 0x3026fdc1790335 0x1cf447d4dfd80aa 0x37fe0ee83fd0636 0x3cc07885511a9d)))))) (q (q (q (q (q (w 0x2e34258859d1be6 0x23f26a7c1dd036e 0x1bc44e68df101e6 0xc4c47d8c731a9e) (w 0x147c0ee83fd0636 0x29145788c849a9f 0x29162be8ded17ae 0xec4578c31307ed)) (q (w 0x1a842b984f6990b 0x14ec27b45738cfa 0x1acc3588d8709b2 0x1c1c38587810ae6) (w 0xec41d988de8ae7 0x51c1fe83f9016e 0xfe41d98dea8e0f 0x37ce1fe831b0626))) (q (q (w 0x13ea700c8a51082 0x15ce2b984ab095a 0xc6c18983f90766 0x3804089851907fa) (w 0x380655485910d72 0x22944208c851bd5 0x146464285729c07 0x74c0ec8e030226)) (q (w 0x2aa42c886b91c02 0x37c411e8c429c03 0x20cc654885a9be3 0x7643834e019c02) (w 0xec41d9820d187e 0x3cc183836f145e 0xd1c089851906b6 0x209440d88191052)))) (q (q (q (w 0x29165228aa91c02 0x1a1a554cde510a9 0x2cfc0ad4e0181b6 0x23ec5cc83a70e7a) (w 0x22a46f94b3f904a 0x2e0c39e4df39086 0x37ce1fe831b1be6 0x77442188a91bd5)) (q (w 0x32141d98df303b2 0x22a46f88baa9bd7 0x321447d83f91086 0x2cfc4154deb9bd6) (w 0x10a42334b3f9bd6 0x2c469d806f099a 0x193432a85830b0e 0x2c7c1d386d10da6))) (q (q (w 0x4f44444df38c26 0x210c6f9813d87f2 0x2cfc286851f14f6 0x364259fca45026a) (w 0x44c2b94d9183b2 0x2e0c6ff45739172 0xecc5d24df383ba 0x36446f98572974b)) (q (w 0x4d44668ba5190a 0x77438345738d1e 0x2094414882b0226 0x15ce09a88cd0ae6) (w 0x233652286b9167e 0x206c42c8d4f1065 0x291435c88cd10a6 0x12bc69f8648919b))))) (q (q (q (q (w 0x13f46e5843e948b 0x210c5f68bb6967f 0x1ae436c8deb0a3e 0x123c2e74d3f919a) (w 0x142c2928b3e9bd7 0x4240ad85610a0e 0x23ec38383a70e7a 0x20ac0ee851f07fa)) (q (w 0x233469f88250db2 0x1ae436c8572967f 0x37422b9c8cd167e 0x214c35c88331a9e) (w 0x15ce46685731036 0xa32466c1a915bd 0xec69e4b3f8472 0x10cc2ff85e49a7b))) (q (q (w 0x366c01c4d3f8d1a 0x6d44444dd18402 0xbb416388de9be7 0x1ac41c981a507ee) (w 0x18d447042c78d46 0x1b5c32d86d29bff 0x20744b7886e8cb7 0x1e42701c6b30d46)) (q (w 0x20b2702c7990bf2 0x2762703ccb318e6 0x181c704c2350c6a 0x9de02182769c17) (w 0x1acc246869f1261 0x6dc5c185a30d6e 0x12360ee851f0b3a 0x3dc06d80d90d0d)))) (q (q (q (w 0x38360a181470042 0x6f264ac2671929 0x31cc62b4e0f81fa 0x41407e87a29c23) (w 0x13d408b8b5c9c27 0xbdc3604e1589ee 0x23c270bc3c10726 0x380270cc37714a6)) (q (w 0x8bc3868e018b92 0x23b447e86b10486 0x386e33a83490d46 0x33b43588e010dd5) (w 0x266c15a88e69c03 0xaec44982e491cf 0x387e2a987609c3b 0x388e6398e218d6e))) (q (q (w 0x2ba2712cd3112c9 0xed45f24ae987a2 0x389e3028af897cb 0x24fc6a3859507f9) (w 0x1a74608868918e6 0x13ea714c5510aa6 0x2c8c1fb4e2b8ace 0x1a743448a4d0d82)) (q (w 0x3bc34185d49647 0x1f0a2eac35f06b2 0xebc5914e2d9442 0x38c626986709c5f) (w 0x20fa553c69f154d 0x208431d82e50676 0x2d32719c7ab169e 0x361427d4b4d858a)))))))) (q (q (q (q (q (q (q (w 0x36160898c651846 0x28441b782fd18cd 0x2fda3b5c25b0ed6 0x287c2e94bf78c06) (w 0x10dc27c86810ba2 0x94c12d86e70eae 0x28ac07880f306de 0x146434786070472)) (q (w 0x23b44304c678226 0x8fc49e82a69c6b 0x13f421e4e378446 0x1540ed814689fb) (w 0x38ee2b08c6e9c73 0x2efa672c65119c9 0xefc4ff4bbf8d52 0x38f60148c3e93ff))) (q (q (w 0x2a8a5e3c27f178d 0x10a46574e3f84a2 0x8345a54caf8856 0x2bbc4d486c101aa) (w 0x385c01483bf1342 0x83c06b8b489697 0x26a41ca86c10c46 0x1baa720ce170052)) (q (w 0x33a2013c02701aa 0x136c26c8c0119d6 0x1132674c6871a12 0x1c0c25d86e700a2) (w 0x14226a4cd491262 0x152c50941218242 0x27242c180389427 0x29b24e4c6750a06)))) (q (q (q (w 0x1f4c0b24a6d8a9e 0xe140938cab12ae 0x1a1a3e9c0710a4e 0x1d8c2e48e438a7a) (w 0x256465986b10926 0x391635183490cea 0x12ce43d84b3107d 0x66c04381770f45)) (q (w 0x2cfa723ca210342 0x223c0248031140e 0x21c1c4819702e6 0x343441087a31216) (w 0x157401c855f0ab2 0x181c33a827b1c8e 0xe235dca210d76 0x1aec0fb8cd112ea))) (q (q (w 0x38d4654881f0f56 0x21fa35dc2390cea 0x21346768e331742 0x199454d8993083e) (w 0x207c43c86ad06b2 0x25d611c86071952 0x21fc2918b3b04c9 0x13ac144814705de)) (q (w 0x1cc402c8adb0aa2 0x1b9c6538bd3083e 0x2e442e889b70bae 0x32d443c82b112ea) (w 0x21c0cf8179003a 0x8e43038ca9103e 0x2c42668cc684cb 0xba446e82b51042))))) (q (q (q (q (w 0x1eac3168329109e 0x9924bac179010e 0x107c35784eb0a1a 0x25d42e885d70cf6) (w 0x9ec043819f0376 0x181c11c8ca9103e 0x5dc554426583a2 0x1eac13287a312eb)) (q (w 0x996654881f1442 0xe8c4ef80cb133d 0x6342af85591042 0x1eac132854f0326) (w 0x207c51082391c26 0x65a0c9c6071952 0x277c043862d185a 0x15640de88210f46))) (q (q (w 0x391c2a7855d0abe 0x1aec3e58e130326 0x32a471a881f1442 0x64e11c86070f56) (w 0x1a1a0dec0f118c1 0x64c44042658c36 0xbf408a8d488327 0x17142e18d5d06de)) (q (w 0x293c2f385690d06 0x96c219850f1a7e 0x34b2287c60b0d1a 0x20da35dc91504b6) (w 0x2fc14641938326 0x267e0ed80530b46 0x1a2c2ff84331b09 0x33b46488c40940f)))) (q (q (q (w 0x310a59dc69d1553 0xc6c6eb4ba19922 0x2db45d580b307fa 0x21741db88b11886) (w 0x12ca616c3af076a 0x26743fc80ef0a9e 0x28541ac835f10e2 0x276442e8635105e)) (q (w 0x1eec4238371145e 0x36c21b8c8c70c0e 0xa1c14681a905f2 0x36a43584c4187ee) (w 0x34c45b84c438d66 0x28841f28a9915da 0x318607e879896e3 0x35fa686c8e70339))) (q (q (w 0x2f7c1564d2d810e 0x94c1cc86c10c46 0x1a541a7869d15de 0x15045f84399877e) (w 0x69435886b301ba 0xd3c347836d072a 0x22c406ec6a30752 0x47c6c98d8897bf)) (q (w 0x31b46c44bf1870a 0x1e62636c38504ce 0x18d46224d498f12 0x2f865f0850a9aff) (w 0x106420983d91281 0x18d435186b49b0b 0x36a619784108d6b 0x1a7443883d51195)))))) (q (q (q (q (q (w 0xbbc48a4db18d46 0x2e340d588d09c27 0x2bda719c10f0286 0x2a742d04e358c5a) (w 0x1b542b084b90cce 0x266c32a866b0cde 0x76c3854667882a 0x12f43af85530b46)) (q (w 0x191c3ca85650ad6 0x24ce3548932953b 0x1aba723c03101a1 0x3202724c6a10aa2) (w 0x392e174863d0c76 0x1eec69084550652 0x236c6984e4d8202 0x21c041808b1b56))) (q (q (w 0x39326d5c82f0f76 0x211c4178dab1206 0x240e1a389029c9f 0xd1c7278bed118d) (w 0x393e5ef8871108e 0x20bc6d58d211c95 0x88c07780f10812 0xd641ad83b1061e)) (q (w 0x393c3ed88fb1732 0x211c60983471162 0x232c3fc8bdf10e2 0x19d44588be48813) (w 0x2672204c409108e 0x211c50b89130b2e 0x375c70d88c68b2f 0x146c45088471222)))) (q (q (q (w 0x23e440a8597105e 0x102442e851f0fb6 0x165e3fc8511117a 0x6cc05b8023155d) (w 0x50c0a483f907fa 0xd6c1a5835f03ba 0x1f6c08087f891f3 0x211c45880ef11f2)) (q (w 0x1c443904aaf8b2e 0xe5c06d816d01ea 0x1d7430d861d0d0e 0x386c2a985510596) (w 0x22c435186b30d62 0xa41a481350cea 0xb2e42388fd11da 0xb2a390c3f9075a))) (q (q (w 0xb2e438872103ae 0x386c343861b0b8d 0x1406d86a30d62 0x344c04e871101ea) (w 0xfdc0eb81df0756 0x23b401482cb07fa 0x22c4438834911fa 0xb2e09a88470cea)) (q (w 0x171e4178dab1c99 0x88c2e3823f118d 0x32a446345c7908e 0x26742a788a7105e) (w 0x211c2e383590f76 0x102442e87f90596 0x37843cc42cb955e 0x284533863d099a))))) (q (q (q (q (w 0x36ac7078b711442 0xe443dd882f1bae 0xfcc2c888b11a9e 0x1f6c465885d108e) (w 0x186c467875c8b8f 0x51c09c84f10d0e 0x15446ea815b016e 0x353c4ac86b10aa6)) (q (w 0x21c41a48b7f0d46 0xe9c17887f90b8e 0x23e41fc83fd01e6 0xb2c3ed81dd037a) (w 0x19d445888cb0b2e 0x20ba09cc409108e 0x38a43168c2d1bd2 0x21743dd8a631362))) (q (q (w 0x1fe466288710812 0xe43ed88fb1162 0x16441f986b90cea 0x37a09cc139108e) (w 0xce433340df9896 0x22cc33342cb8db6 0x36c4438862d0db6 0x1acc4ac86b71196)) (q (w 0x4e444187bb14c6 0x165e6f88e108813 0xb922e3c349072d 0x266c47382b50316) (w 0x1c861e7815c8ccf 0x1eec035890902b9 0x22ce09c8883067e 0x4e4441833f02b9)))) (q (q (q (w 0x31ec3c48db6919f 0xa94467890906e6 0x1eec459894512d6 0x4e44418381067e) (w 0x33d44ab8d489167 0x1b0c45e8561024e 0x19d41d383d712fa 0x10fc0ae8381108e)) (q (w 0x232c35488b30c26 0x7d43908b1110e2 0x4e44418381067e 0x273c6c4415d8ff2) (w 0x1eec4de47218db6 0x22ce09c88830ff2 0x1a74467c1bd1551 0x1f6c45986db1196))) (q (q (w 0x211c46388b102ba 0x32020aec1391106 0x34b431e863b0ab2 0x34440cd48b3969a) (w 0x1e640bb80fd137b 0x3202459ca211166 0x239c31e863b02f2 0xcfc3dd88b30cce)) (q (w 0xefc0d848b39106 0x21c445987f88363 0x1a74487882f0362 0x220c33a86db1196) (w 0xd1c13d88c70272 0x6c6423815d10ba 0x4e4441833f11c5 0x10220d8c7f90362))))))) (q (q (q (q (q (q (w 0x1bac6768cb31bde 0xd6c121822f01e2 0x6c43ed851f06b2 0xd1c46388b10ff2) (w 0x5760ae885d108e 0x241a0d8c8b71661 0x10260fa8911104e 0x8e431a860713b1)) (q (w 0x231c0ae88151167 0xd0c4134911908e 0x1024488882e939f 0x4e444187f90f76) (w 0x10541e7838c8813 0x24461a181f90832 0x266c20989d10719 0x244441380b102e6))) (q (q (w 0x1fe43dd815d0812 0x375a554c1391106 0x231c30388471962 0x5741c6815d102a) (w 0x1044557c7f90722 0x24444138aa9065e 0x1eec0ae87f90812 0x1062204c1391106)) (q (w 0x36a2488c413139e 0x24440fc899b104e 0x7d40fc8aae9223 0x4e444187f91222) (w 0x5741c649cf8f76 0xf3c3dd87f91222 0x141a554c1391106 0x42445e85610a4e)))) (q (q (q (w 0x2aa44448d51149a 0x19d41d383cf10ba 0x273c40388cb108e 0x4e444187bb0ff2) (w 0x182465888469553 0x20bc0ae88c70812 0x4e44418aa9120e 0x23fc40a4409939e)) (q (w 0x21c41a488c702ba 0x378a204c8470812 0x2ac2304c82715d2 0x20fc018c24d0062) (w 0x174442e862d0a0a 0x8e43dd8683068e 0x21765108847102a 0x1eec304803117c5))) (q (q (w 0x20bc47688711442 0x220c11c87f91952 0x231c0ae88150272 0x239c0cd4031908e) (w 0x1abc640854f02f2 0xc4316863b0c7a 0x1eec42e835d01de 0x20bc36d88cb0d3a)) (q (w 0x23b443887f91952 0x4e444184090c0e 0x231c0ae88150472 0x149c45e4031908e) (w 0x32d427585670fb6 0x33ac2a780ef1a8e 0x2bcc20f84210b7e 0x2e442e88e490d5e))))) (q (q (q (q (w 0x1b6c465869d187a 0xc445086070cea 0x57440a82391162 0x220c2048847118e) (w 0x34b460140318272 0x3872204ca210336 0x15643cc8c81010e 0x28843dd8d110abe)) (q (w 0x34b463084088fb7 0xc431686670fb6 0xce447688711442 0x8e4654882f0ff2) (w 0x220c463815d102a 0xc642387bb0272 0x4e608280fd1b81 0x10642098337104d))) (q (q (w 0x6260c488e682bb 0xa9a3edcc910ec1 0x251a42ec071070e 0x2562441cd9b02a6) (w 0xeb61d683ab0e52 0x5a2394c06b1b11 0x3902274c4df09d2 0x1aa45a548a18d52)) (q (w 0x2bec0fd8b2a917b 0x23b472288c6939f 0x22c642380311162 0x102456789750f31) (w 0x1eec2ae81391442 0xcd43fc80311186 0x1ac43168635105e 0x102209cc8b110e2)))) (q (q (q (w 0x36ac4178223101a 0x1fe448783590aba 0x1a74465835b01de 0x230c3dd81390cfe) (w 0x22c443888470062 0xdc440a4139918e 0xc601888c30272 0xd6209cc33f0829)) (q (w 0xe821b8c3491c8a 0xe7a204c015126a 0x1b44369840914b6 0x3a60748a128813) (w 0x1c7c078810b01c9 0xf2c3a387450dd6 0x443c28d5f0f4e 0x10c02280130012))) (q (q (w 0x29c04f80a90f52 0x24008879681cb 0x36944d847458026 0x15b44be87b114c6) (w 0x1a2436086430d86 0x1ef41bf83a70d3a 0x1e6602180451abe 0x19043cc85f50f75)) (q (w 0x1a241d380470d82 0x1ef41bf869d0f6a 0x2f8402180451abe 0x1ef41bf83a70d12) (w 0x11402187a91abe 0x2a4053809f008e 0x7dc3cb47998f4e 0x1fe61ad80ef02c2)))))) (q (q (q (q (q (w 0x4c00480430022 0x1e9429883490082 0x36c132480d8f32 0x312c06f8b7b1262) (w 0x6941ad86750f62 0xb6c1ba40df8692 0x37c3d08385053a 0x1acc11184930aa2)) (q (w 0x203400d88ed0d62 0x10400980090022 0x10c3d287990d46 0x1ee206fc0450f4e) (w 0x1ec42c882659c8a 0xe9c56c42db8f32 0x23b416d801b11f6 0x36d400880090f4e))) (q (q (w 0x37c3d287990026 0x153c17f879681bf 0x1ef41ad8a6301de 0x33841d3840107b6) (w 0x24021801106fe 0x1a8c3d380450026 0x37c3d587a50692 0x7f458340df8f32)) (q (w 0x1e941a387f885b7 0x4c00480430022 0xbfe28680df0082 0x4417f85091639) (w 0x11c00980090086 0x144455f42ff8a1a 0x4428682ff0036 0x11c00980090086)))) (q (q (q (w 0x1e6606a84f685ff 0x8bc659870d1802 0x5840e884b10f72 0xd6c1ac80ef0052) (w 0x1043d880430ac2 0x4c00480110036 0xd1c58f87b5026a 0x37c34782ff0f4a)) (q (w 0xe9c32d82a08f4f 0xe241fe83f9061e 0xd8402281f50f46 0x1e9c00980090022) (w 0x3bc0b081d104ee 0xd6411180410086 0x1e5c06f87a5068e 0xd6c00980090022))) (q (q (w 0x9de06f87a5068e 0x1e5c08081f502c1 0x10402182770072 0x2400880df0d1e) (w 0x3bc47542778026 0x43c0ea81428cb7 0x1ee4648894e8f4f 0xbe437880df0f4a)) (q (w 0x234434284db06de 0x50c05a859509ee 0x1ec40898e33028a 0x38023fcc0df0d1e) (w 0x1ec447686a3041a 0x1b4a406c0df068e 0x18bc43a48158db6 0x173c0a3820d04fe))))) (q (q (q (q (w 0x68430281d1140a 0x1214214849f0f5e 0x1ea4698839f0576 0xe9c3cb8773101a) (w 0x15444878bd306de 0xc1c07980f10aa6 0x1e943dc841f068e 0x4c004801109d6)) (q (w 0x2a4053809f0f62 0x1fe407781130a9e 0x1ed417f80df0d1e 0x24008801b163e) (w 0x9fe00982771b6a 0x1ee23d4c4330061 0x12f45ae84450912 0x19f426c8bf30bbe))) (q (q (w 0x144c2cd84f703b6 0xbe42b38e2b078e 0xc1c089834706de 0x122606f868f05fe) (w 0x194402380450be9 0x9fc3d284890f0a 0x4400d82771b6a 0x3022289c0130012)) (q (w 0x3943dc87f981e6 0xbe427b85690ac6 0xd1c1b7825d060e 0x1baa072c0df0226) (w 0x1d1c0a181470042 0x1ec455a83cb03b6 0x6dc0ea859c901b 0x256407284db101a)))) (q (q (q (w 0x1224289803104ba 0xd1c183836f05f2 0x24008801b0f4a 0x44c13f868f05fe) (w 0x4c13b8db501be 0x37c1d8848c81cb 0xfec17787028913 0x2e42448369186e)) (q (w 0x16742d180210ac6 0x7744698143028e 0x6c3d8811301ca 0x9dc6da80090022) (w 0x37c34782ff0026 0x2c7c3da40b984fe 0x18443d040b98172 0x1eec5ae8a7d1a82))) (q (q (w 0xdbc5f985df0c82 0xf141e386850cfa 0x159c60f8e2b09ee 0x39622180df0226) (w 0x9de328804508b1 0x173a13fc0b90f76 0x24ba1fdc9b7005a 0x8402f445983b6)) (q (w 0x1e9202fcb8d119a 0x37c0108023129e 0x51407987a48913 0x116402f8b290912) (w 0x110c13f825b04ba 0x4400d80e50f0a 0xbe426d80130012 0x1a14512811306de))))))))) (q (q (q (q (q (q (q (q (w 0x17e06f868f05fe 0x1e140ee88150f55 0xe9c00980090022 0x9dc05c427f8ac2) (w 0x308c32086d684ef 0x13bc13b80311c0a 0x28941d3805f0ac2 0x3943c281130d0a)) (q (w 0x4c00480110036 0x17e06f868f05fe 0x9de369865d0dad 0x138c023804108c2) (w 0x11863d083a70c26 0x1182246c7131c19 0x1e143d887b90ed6 0x13dc2b4856101ca))) (q (q (w 0x2e4276853700be 0x1a3c17f8db50226 0x24008801b01be 0x372c3dd44618026) (w 0x3943c283a708c2 0x14dc02f84f70ac2 0x36d408980b909da 0x6c06f868f05fe)) (q (w 0x118600980090022 0x138e06f87b11529 0x97c3dd86111381 0x144e06f8047008a) (w 0x2ca437681db0919 0x138c3d085130912 0x19fc341835106a6 0x1184512830706d2)))) (q (q (q (w 0x13dc2b480e50f0a 0x2e4276853700be 0x1a3c17f8db50226 0x24008801b01be) (w 0xc1c3d243698026 0xda40a3827f01be 0x394089805f09ee 0x36d405c84ed0a6e)) (q (w 0x37c34782ff0036 0x17e00980090022 0x17c3da85250171 0x11342cc8ab481cb) (w 0x1ee437a86050d72 0x2ca412e89150a16 0x51407780f301e2 0x29c02387b10086))) (q (q (w 0x7740ea81db03a2 0xbe43d287b50f2e 0xdbc07287af00be 0x36d406f868f06da) (w 0x4c00480110036 0x4fc47540e585fe 0x36d406f87a501ca 0x23ac06f40e58026)) (q (w 0x4c6da80e5026e 0x384c14440e58f4a 0x4fe02c8adb13a6 0x1ee213fc05915fd) (w 0x1a7c2a987611922 0x1ec472486b10d6e 0x233c3dc4369837a 0x28a2230c7b10d5a))))) (q (q (q (q (w 0x118417f80470086 0x4400d835906d2 0x17c3da87a50012 0x17e07280131b6a) (w 0x37c02f83470f49 0x113430787a880bf 0xa8425f80b70bee 0x1043d8830f0e7a)) (q (w 0x11613d80df008a 0x36fc1b7843304c5 0x1ccc07a800501aa 0x77c38186f10e12) (w 0xa41d8804507fa 0xd6c1ac83450446 0x1ebc09a87b104f6 0x1e8c46983470a66))) (q (q (w 0x2e402f85270f6a 0xbfc06f87a50d1e 0x4c00480110036 0x2e654d87b8808b) (w 0x1e9402287a101be 0xe1c05c87a0808b 0x3bc3cb81f5111e 0xd84053804106b6)) (q (w 0x17c00980090022 0x11406f87a5068e 0xa1c05b8288808b 0x104021897e80bf) (w 0x1ec413288ec8083 0x218c3d280450b22 0x10e00980090022 0x102053c1a707f1)))) (q (q (q (w 0xaec54b40b98a62 0x1ed4242808d060e 0x27c2758b1f093e 0x66c0bc81a101be) (w 0x2e46da81fd0aba 0x3bc00480110f2e 0xe9c16d40e58026 0x39429187b5060e)) (q (w 0x1e5c05c8db50086 0x3bc00480110f56 0x4c022834706b6 0xe7a132c0df0f4a) (w 0x99404684790582 0x148c3da8307074e 0x68405c8db501ca 0x3bc054809f0aba))) (q (q (w 0xd1c1ad879703fa 0x4c02287a501be 0x10c3d580090022 0x14c408080408013) (w 0x104c198838c8023 0x2eac3834041882a 0x2a6c11f8c910762 0x1ee41838113037a)) (q (w 0x1ec400980111b6a 0xd643a28009008a 0x37c3d282ff068e 0x446f687b48023) (w 0x1ef2008c045008e 0x1e943d8801117ca 0x2600480df0d1e 0xc2008c3d50da1)))))) (q (q (q (q (q (w 0x176421f401391ae 0x1162ec84408087 0xc2023c6510061 0x17b4018408d8be2) (w 0x2a62f78030813f 0x9e205cc5f50061 0x17643d640df8bb2 0x996306803081cb)) (q (w 0xc213cc5d90c29 0x183c01842c18c22 0xbfe2f4803085b7 0xc2137c26f0061) (w 0x195c01843698c96 0x110632c8030887f 0xc2230c6530061 0x9c4018443b8876))) (q (q (w 0x9a6134803084e3 0xc2136c26d0061 0x2574018427384e6 0x12265208030890b) (w 0xc2246ca9f0061 0x2954018449f9612 0x144e5e4803089c7 0xc22b1cbcb0061)) (q (w 0x2fbc01845999582 0x17b64c580308bd3 0xc22f7cc7f0061 0x322c01845f192be) (w 0x183664680308beb 0xc2307c9a50061 0x26ec01846119462 0x192e49380308c2b)))) (q (q (q (w 0xc2328ca570061 0x33f401846539a3e 0x19665d180308caf 0xc232ecd8b0061) (w 0x317401846ed993a 0x1c1e62c80308deb 0xc23a2cab90061 0x31dc018476b9b1a)) (q (w 0x1e966d080308f43 0xc23d4c9c70061 0x27cc01847ab997a 0x87e2ec821e8f5b) (w 0xc2180c5d90601 0xfbc01845d99b2e 0x1ebe507803087df 0xc23d8ccf70061))) (q (q (w 0x85401847b5999a 0x1ee66a68030842b 0xc23ddca810061 0x35c401847bd9ace) (w 0xc66728030901b 0x20be32a83dd0da9 0x14222cbc69d0b2d 0x4be20e8523025e)) (q (w 0x211e30984d31bb1 0xd1c3f584e5139d 0x1e7c2ae80ef06b6 0x2fe458e44e58012) (w 0x1e14272879690e3 0x141454784b289cb 0x14ec52683af1686 0x1fac59d801b0ec6))))) (q (q (q (q (w 0x6f43b987970a9e 0x18cc3168a6317ca 0x1e444d8895b1966 0x1d3423f84810f3e) (w 0x12ce004868908ea 0x107428688711635 0x1fe43508db290e3 0x267435986b706b2)) (q (w 0x22c665981bd1952 0x3bc47c84e50035 0x18cc62244e58e9a 0x1dc430287630842) (w 0x13ac3a6801b0a5e 0x13943c88cb30836 0x387c004854f0966 0x1e445d08cb30e9a))) (q (q (w 0x169433748c3837a 0x11c2f786cf0652 0x1e6c3b88d5b0866 0x18b46f6852f0db2) (w 0x1a842a886b10036 0x1e4465487731186 0x12cc3c284e509d6 0x19d42a7841b083a)) (q (w 0xccc6e344b38012 0x1e0c41f887b03f6 0x120447e8d611686 0x1dcc004847508fe) (w 0x1e14077879112b6 0x1e5c2758771025e 0x148458d8b1d10e2 0x106c2a784b30a1a)))) (q (q (q (w 0x1e42097c009026a 0x1e7c097874d1162 0x15ac5bc859c825f 0x13960c7884c8967) (w 0x2c2438c42d1aad 0xba446e82b5198e 0x5cc0c689490f66 0x2424c84a1010e)) (q (w 0x38f41d58af0831b 0xd64115835b16fe 0x15046c343ab8692 0x1a8c35889591996) (w 0xeae6c883aa9187 0x2c2463c4351709 0x2441340b18012 0x20fe004883e904f))) (q (q (w 0x21a242ac00910a9 0x2443d48698012 0x2266004889890f7 0x22ba194c0090651) (w 0x2440348af8012 0x22de00488b6900f 0x23c2465c00911b5 0x2406548cf8012)) (q (w 0x234e00489088197 0xe7246bc0091285 0x2423a439d8012 0x224e004889288eb) (w 0x2542240c0090901 0x2423f48db8012 0x106e004841a88ff 0x221a478c0091291))))))) (q (q (q (q (q (q (w 0x244b448878012 0x2456004896c9213 0x266a2f6c0090bd9 0x2430749278012) (w 0x185600486148c1f 0x291a497c0091385 0x2452549358012 0x250600489409287)) (q (w 0x2c024a4c00914cd 0x243b549518012 0x25760048d948ed7 0x229a4afc0091b35) (w 0x243d448a78012 0x141600485048f53 0x37124b4c00917b1 0x2446c496d8012))) (q (q (w 0x25fe0048d5291b3 0x33424c5c0091c31 0x24657499b8012 0x239e00488e6934b) (w 0x38724bac00912e9 0x246e849bb8012 0x270e0048d0c9383 0x199a165c0090595)) (q (w 0x240d846678012 0x244600489108363 0x572304c0090c11 0x240c4415d8012) (w 0x220e00488828313 0x60a004c0091b09 0x60e00a82b91442 0x25ec17880b70f15)))) (q (q (q (w 0xdbc55581b313aa 0x1e2e12d83470cea 0x2c24bdc0551471 0x2a2c1bb49c784da) (w 0x26824e7c2710a26 0x29c1a249d58226 0xd1609180b0814f 0x8c462049f38f12)) (q (w 0xe143d74a0f87fa 0x28a61d38e3e9427 0xe1c202837d1281 0x1ec37f86f8880b) (w 0xd0c469405d80ba 0x1ee1c184130832 0x234a37cc3db0e41 0x257a37fc7af00d6))) (q (q (w 0x1c8603d841107ae 0x2d9a518c8270741 0x9bc009837b0092 0x1f4c0218caa9473) (w 0x29064af81668fa7 0x1212523c06b02cd 0xb6c0544a4b8a4a 0x295e02386ce94ab)) (q (w 0x48252dc5270e91 0x7b444c41218876 0x5cc4e14a678e42 0xb5644988f105aa) (w 0x290a53ec0470da1 0x7d420b4a43870e 0xbf43244a81870e 0x2a3e6df870c9517))))) (q (q (q (q (w 0xe0452988d30f5d 0x32a44604a5384de 0xbe4142482b9056 0x2a564938806850b) (w 0x10f254bc6351301 0xe143dc876b00e2 0x2aa62b68da6953f 0x1852555c1ff0bd9)) (q (w 0x17be66785ef1132 0x24d420881ff116d 0x2f3249ac33f0c2b 0x10c02341ff83fe) (w 0x1ef2557c5030daa 0x2a542044ab184d2 0x1bc2204c6db199e 0x1de63bc828b00a6))) (q (q (w 0x210a54ac3b51645 0x5d461c482b9056 0x34ec696819f1a42 0x2b3c16f86271bee) (w 0x5d64158087020a 0x20ac5108e0f0035 0x2ae41b8886c9573 0x22a46448175157f)) (q (w 0x20ac19a88431182 0x5d61f981350fea 0x5d41258abf1085 0x22a409a87f51182) (w 0xb8a0bac3f31056 0x184c66449e593ca 0x210c1b888c0957f 0x2b664368ac19152)))) (q (q (q (w 0x29a4578c11f12ed 0x88c124824b0036 0x1f5c01c8ad91056 0x29a633a83f302ea) (w 0x6c3c48087165d 0x28846c988cb15da 0x19400d4af39056 0xe9c1288aed053a)) (q (w 0x2bcc084888906de 0x23ac07787f51442 0xe456c882b068e 0x29a41f981750fae) (w 0x288c45c4af38cea 0x374c5008a1304a2 0x2274579885907ca 0xcd456c8a69157e))) (q (q (w 0x5d43eb80391056 0x1922500c67507e6 0x32cc1d880d5000e 0x8bc551836f0bc6) (w 0x16f4517835b0052 0x1e1a386750bf2 0xa41178c8706dd 0xd1c33a8a2f06b6)) (q (w 0x28041c2885904a2 0x29a60ba87d71182 0x1984058899b1129 0x2b3c1508455165e) (w 0x2bb400d8065010e 0xd6c07787f51442 0x20ac19a8ad914d2 0x28041c28859068e)))))) (q (q (q (q (q (w 0x11560ba87d71182 0x28bc1ad80a706d9 0xe9c053c3470cea 0xe1442c88a908aa) (w 0x5d43eb88c11402 0x28041c288591206 0x210c0ba87d71182 0x379442a819a82eb)) (q (w 0x6c0bb8d1108ab 0xdc2330c82b1442 0x29a64608a019152 0x239c31e863b1ac9) (w 0x37ea56cc82b0cce 0x18f431d8d3b1bee 0x2bce4158a211aea 0x2b3c00d81771379))) (q (q (w 0xcc456c8d7515e6 0x21b44158a2110fe 0x6c20bac1751582 0x2df43d249bd999e) (w 0x5d43fa47a59bba 0x1bfe37f801282eb 0x257c13589ef128d 0xccc19280b093df)) (q (w 0x185636d86149583 0xe9c1f2890510b1 0x3592579c1751022 0x2bee41581971376) (w 0x20c00d88271c49 0x6e4158a21010e 0x55469d849901a1 0x34c40f9833b0106)))) (q (q (q (w 0x20fc10f8a990602 0x31d40ba83e5114e 0x235a0aac82b1442 0x20ac0aa803903ea) (w 0xcee395886c82ab 0x20ac17489e70035 0xb4e16988928037 0x68469e818d15f5)) (q (w 0xec16980870cce 0xcec46242d39056 0x20443fa89431222 0xe34415833902ea) (w 0x1a19dc85902ea 0x210c19d887f18c6 0x204442c825b1182 0xac3c5400782ea))) (q (q (w 0x8e42fe8955129e 0x204422188a90677 0x1c421813502ea 0x1c82003c8c110b2) (w 0x20ac01c83390706 0x107c53684ea8ccf 0x210c390c23912aa 0x1cae0ba88110a66)) (q (w 0x1994319834b194d 0x8e465a8b6b06b2 0x1f5c55c801d1086 0x224e0ba88110bfa) (w 0x5d44088a151085 0x21b444987f4914f 0x1fd2449c443114e 0xce41e7841515b2))))) (q (q (q (q (w 0x280443648a79056 0x210c3958893114e 0x210a003c8c1000e 0x23040ba88111ac2) (w 0x1e003872b81de 0x229e4e9844716b5 0x1f5c2f08c190ccd 0x21b43458059088e)) (q (w 0x174c453885911da 0x210c11c85fd0b7a 0x20444608007113a 0x133469d466782ea) (w 0x22c2488c64d12a2 0x244446286bf0a76 0x32d447485390d42 0x10cc45c8cab0fae))) (q (q (w 0x19ac33986410bc2 0xa34144830f04aa 0x18bc45388590cce 0x34242e9862d0c66) (w 0x9e4421823916d6 0x20442fe88a90d16 0x227446085bd02ea 0x1fd2003c0070086)) (q (w 0x32ac53d415582aa 0x8e442145fd8086 0x22c60ba88110ccf 0x23b443685050fe9) (w 0x26dc316882b1086 0xb4c44945059162 0x21b43fa8a21049a 0x5d4415884311da)))) (q (q (q (w 0x141446089b70c5a 0x35a2282c8c11162 0x8ec11486e717f6 0x124402684249127) (w 0x224c4aa89b70512 0x2d6c21a87570e1e 0x1f5c282885904b6 0x110c27686010d16)) (q (w 0x14160ba88111182 0x8e4476815510d9 0x1a2c5ad88591086 0x14140ba88111182) (w 0x216419d884282ab 0x4d40aa84311956 0x22a422188c10a0a 0x25520aac1751022))) (q (q (w 0x2274333833b914e 0x5d4408885902aa 0xfe419145059182 0x26d404b8091119a) (w 0x2eac1914091828e 0xa2204bc0bb0e7e 0x1f5c02c8601186a 0x227402185051956)) (q (w 0x210c0ba881102aa 0x79405d8d168ccf 0x1b6c462869d16f2 0x210c300868b07e6) (w 0x1f5c02c866704b2 0x227402185051956 0x5d4408800702aa 0x360443f470f9152)))))))) (q (q (q (q (q (q (q (w 0x32ac3eb88a90e1e 0x9640aa80430a0a 0x210c0ba88110cce 0x1b2c1c783748e1f) (w 0x233452688c50db6 0x35428589b50ac2 0x32fc0a381490212 0x94412a88430e1e)) (q (w 0x17f43eb80590cce 0x10c28283611956 0x1a2c2768155113a 0x55600381751022) (w 0x6dc27b82831a65 0x14646ea8111119a 0xd6212ac315063a 0x2302282c28314e6))) (q (q (w 0x357c6e981590e42 0x944436885901de 0xa244768a2f06be 0x30d40ba88110c02) (w 0xfe412a87d70a0a 0x22a443f86e107fa 0x2044345882b058a 0x55445c800702ea)) (q (w 0x6c169824c82b3 0x2dac3fa862d1442 0x2044476886d1182 0x30d4415833902ea) (w 0x1b5a00dc1751022 0x162c4ce864d15e6 0x34b40cb854f1bee 0x28846ba8661010e)))) (q (q (q (w 0x5640e881551056 0x6c3708a6910da 0x1e42187f5000e 0x20ac31d863d1a75) (w 0x149c06682088037 0xca43b2887115b2 0x34843e6801b1a76 0x19846fb80871a5a)) (q (w 0x1fd4476886d0ca6 0x8e439580071056 0x5d440888c11086 0x9dc01c853682ab) (w 0x10b44388ad91816 0x162c19488dd0eca 0x67c3e6801b1a76 0x37dc0438d2d1a42))) (q (q (w 0x23b443686530cc2 0x19d411c81550fea 0x1c460872b1086 0x1e41581751022) (w 0x1a1a00dc7db0eb9 0x304449f403989e2 0x55653185510aa6 0x341a0acc4bf1bf9)) (q (w 0xcd46448acf0c76 0x12ec2a985a282eb 0x9566598e208413 0x2e0c64d855318a9) (w 0x12ac25785e084ef 0x141628a8c7885a7 0x290a2c5c5211765 0x4940e745fd867e))))) (q (q (q (q (w 0x37220e7c1730b0e 0x17e416946618a3e 0x91a333c675115a 0x91e47583590052) (w 0x199e33385bd1159 0x1c3e27a868105a5 0x162a213c755084d 0x1b64557458b8c16)) (q (w 0x214c44483a70afa 0x15f42838109024e 0x2ddc45a4721914a 0x145400387210e57) (w 0x1f44221850d0a36 0x19d425484ab0b16 0x1f5e33a8b768eab 0x153c27581010fdd))) (q (q (w 0x12b425485270b36 0x1a1447f88ac8fb7 0x19d43ed88a509ea 0x109a3fac4ab095a) (w 0x136c1ac8239044e 0x14c439084f50d0a 0x1f5c45a87f5000e 0x107c23484ad0956)) (q (w 0x113422480510cea 0x182c2c587d10eaa 0x14622184ab0952 0x201c2cc8c1510cd) (w 0x109e33382db067e 0x1f6c390c43d0911 0x109c43c86610fa2 0xb6c45a84430fde)))) (q (q (q (w 0x74433380511016 0x357a213c51b1706 0x9bc3dc8b130a02 0x13d44338853114a) (w 0x19d43428349068e 0x199c02384ad0956 0x12ac25484488eab 0x109e213841f0a36)) (q (w 0x2ddc21386051159 0x1bd439044278cea 0x199c16d87d7116a 0x1c028880b0886) (w 0x10ec0464051884e 0x5c007874c884f 0x333c49346f58032 0x14bc0034721900e))) (q (q (w 0x7f60fe80068a5f 0x1a36ec6dd000d 0x1b7c00345318a62 0x7ee0fd80068dbf) (w 0x1a0fbc1f7000d 0x1b64003455d8aba 0x131626280068db3 0x1a2adc55b000d)) (q (w 0x15f400344cb8996 0x15e62bc80068afb 0x1a2bdc57b000d 0x169c00345818b02) (w 0x16ae2d580068b4f 0x1a2bfc57f000d 0x134400344cf899e 0x16a62d4800689a3)))))) (q (q (q (q (q (w 0x1a26ac4d5000d 0x169400345ad8b5a 0x14d629a80068b4b 0x1a294c529000d) (w 0x16bc003452b8a56 0x148e29180068b5f 0x1a101c203000d 0x15dc00345578aae)) (q (w 0x7c60f880068aef 0x1a0f7c1ef000d 0x81400341eb83d6 0x8061008006840b) (w 0x1a2ddc5bb000d 0x16d400345b18b62 0x16de2db80068b6b 0x1a2d9c5b3000d))) (q (q (w 0x16442c440078b72 0x16362c8858c8b13 0x14da26bc59109ad 0x164437045378b22) (w 0x16e62998b548b23 0x20ba370c0a31381 0xe0400447d78db6 0x1f6e34a89328013)) (q (w 0x4823fac695177d 0xe1c0ff41218a5a 0x17f630985fc83ff 0x38e2403c0a112d9) (w 0x1a4c71548118a3a 0x20ae34b8c788d27 0x299a28ec51d12f5 0xf54204482f8706)))) (q (q (q (w 0x1bfe1c386fe8813 0x6b2421c38713dd 0x180c13f41ad8d2a 0x180e34b850484ff) (w 0x385a2b9c27b0ae5 0x12ac35d48598d52 0x145e28b8a068d77 0x292433c69b1c29)) (q (w 0x1a646d740a58d22 0x21b634a88bc8d23 0x21fe29a82030b75 0x2c444c84610ce1) (w 0x16ec0e082051127 0x15f4367489d8b62 0x118c24b800e914f 0x15f46e648a988ca))) (q (q (w 0x22e626786729163 0x1a5c25684ab0e1d 0x16d406685b08e1f 0x231621d8c829183) (w 0x202a387c6050e1d 0x22d402c88530f72 0x13ec5bb844d0226 0x1a3445686050e1e)) (q (w 0x22943e88897087a 0x143429185310a5e 0x12a625684ab0952 0x16c2387c0511079) (w 0x225a46ec4cb0ab6 0x1a34395470f8e1e 0xda406588a50daa 0x155c37a86250c1a))))) (q (q (q (q (w 0x99426785b1000e 0x32e25488dd0e1e 0x17e42de868b05a5 0x2dda065c8ad0196) (w 0x22c445a42d38d12 0x26404a86890d1a 0x11b423584690136 0x18344d2845c8953)) (q (w 0x133c29785770876 0x16044ad88b48deb 0x18b44ec48b1922a 0x8e45bb88b50e0e) (w 0x133c33384a90c0e 0x2092383c051112e 0x1caa412c3351162 0x1c1c4058825091a))) (q (q (w 0x1443338897099e 0x22b406584a9107a 0xb4c36c88b48197 0xb4e5d880cb8196) (w 0x12a62a78cc10fdd 0xc2423181251aed 0x109c308843b090a 0x1bb4429430984ca)) (q (w 0x32c33088790226 0x11c30888a509f6 0x22d425684ab04ca 0x12ae065851f16ee) (w 0x12ac330c6671079 0x1f4425482d28957 0x198418442d38956 0x25416985111b9a)))) (q (q (q (w 0x11ac234809b0132 0x1f4429980cb08da 0x1f42169c70f0956 0x229407e81130526) (w 0x9443a6885306de 0x1d543f7861108a6 0x12243dd8ab1101a 0x2e0c45a81d1008e)) (q (w 0x32c25684af19ce 0x14444b82650856 0x181c33240518cce 0x20f4028880b0527) (w 0x146169841f115a 0x18445bb80471169 0x225c41e866704ca 0x1442888dcd0a36))) (q (q (w 0x264234846b0196 0x14623680950136 0x14602886751079 0x1a04ac57d0a05) (w 0x8140034099899e 0x7c4058409b89a2 0xb4e04188268197 0xc2634183650bc9)) (q (w 0x1f8a03dc82f00f5 0x132c2dd445399f2 0x11ae02889cc88d3 0x21d2236c0511459) (w 0x14437844a980a2 0x12b602887608957 0x272257c0510e01 0x144381409d80a2))))))) (q (q (q (q (w 0x1986028870a8c23 0x1d42333c0510ecd 0x14437746ed80a2 0x1b9602886e48ddf) (w 0x24c2238c05108e1 0x1443b146f180a2 0x1c0e028875c8e03 0x2db2383c0511729)) (q (w 0x14459c470b80a2 0x79602881e48e1f 0x2ad2395c05117f9 0x14439e474d80a2) (w 0x1d460288c4e8e7b 0x31aa3aac051187d 0x14462b475d80a2 0x1c8e02887228ec3))) (q (q (w 0x33b23b1c05119d5 0x144692476780a2 0x78e02881e28fa3 0x2aea3f7c0511989) (w 0x1444e5480b80a2 0x20be0288996904b 0x309241ec05117a5 0x1446dd485380a2)) (q (w 0x17ae02885ea90eb 0x1e241cc0511071 0x14446f407980a2 0x225e0288c2a90f3) (w 0x2cca452c0511755 0x14402b48ad80a2 0x22c60288c3a80af 0x2812348c0510d21)))) (q (q (q (w 0x14426148b580a2 0x237e0288da68987 0x361a474c05111d1 0x144163491180a2) (w 0x24c60288e44858f 0x388a499c05119d1 0x144287493f80a2 0x23e602888f88a1f)) (q (w 0xeaa1d6c0510759 0x1442cb43ab80a2 0x25460288b3a8b2f 0x372461c0511185) (w 0x1446ea40dd80a2 0x25ee0288a9c92db 0x1e2a4cbc0511885 0x144507478b80a2))) (q (q (w 0x272e0288aa89383 0xdc23bcc0510ef1 0x144053437180a2 0x25e0288096814f) (w 0x55200dc0510035 0x1446fa415580a2 0x1460288254939b 0x2f5a0f2c0b503c9)) (q (w 0x2faa12ac57d0db2 0xc3c19483f70b02 0xc7437849d38db2 0xfdc1fc853b0356) (w 0x1ab949a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,9445732883617782431840),(4,1153027619761234080),(7,128657491853445),(8,1153061708312879291),(9,6789226074625289551974),(11,128657491853459),(12,128657491853475),(13,269902968419188923580549472274),(19,1787947745307435021),(24,1153061704890245222),(28,36876591371252581406228503),(32,77378373754332715437785240),(33,13423403111),(34,14362927207),(35,17114718310),(40,1783484832845406298),(43,22064925534484117701410825),(46,22972247011919756517253124),(47,468396903785332753),(49,59243748495756043683463301),(51,1044945627757355141),(57,6899911046515465175184),(58,4056937535863762914958918949142660),(59,900812294115631236),(60,32040113293503725050454061),(61,140750441865369),(70,127556637737062),(72,3389833063860107213990434397728939787367284740),(73,2576158204948905274243567503949862),(74,1148536666665304160),(75,14610042008051426533401),(76,9445732883617312669792),(77,77379443782593027605930080),(78,222654191878160),(79,130857454321766),(82,455617247499204227614418591817),(83,35738289102901),(84,1071984267951915110),(86,49515893028487522547644576202355933219),(87,828762947891437715),(88,11678236816),(92,130855172620390),(97,53330676506655),(101,869290396399829088),(103,8560230603689764896913),(110,4362559543),(111,819750800901554279),(114,100067035111527),(115,963857191877664917),(116,122608030015637),(142,102815008759955),(144,968384431072108646),(151,729663412841750553),(152,963857191877664914),(153,117659959255191),(156,1153027620230996128),(158,3283813213184631152665),(159,17281708413190526589696146536373886992),(167,4095654622002202001424),(170,572010483352477741),(172,29319144566479895058849804),(173,436900846807425041),(174,9445602263284059578528),(183,571992890763812888),(184,824246153520513171),(186,628939432797476824949797724286),(191,8633995063635062522011),(193,119859318202531),(196,7121285480700766822549),(198,547231461933678811951114969221),(199,12953501750),(201,105563652882473),(210,549474892626935839),(213,2576158205552999150080870182141993),(214,571991241227755547),(216,9445881501854723326096),(222,3556974611),(225,869297544702009501),(228,101167352037535),(231,631414406808953235628243525785),(240,468429890140839960),(241,3541982045879048273936),(242,3542063117819367899145),(245,88521357631584),(247,88521357598816),(248,106113677910112),(251,88521223381088),(253,88521223315552),(254,106113677893728),(255,7969862727489610219665),(256,88520954880096),(257,106113677860960),(258,106113677795424),(259,238718819407929348),(260,436897547534540832),(266,574464024742419781414476505113),(268,14499532685342140456964),(270,71335257271255916770336908),(271,7010605021756537356391),(272,788225053687054499),(274,3837170491702391414819),(291,722987208117533012649501327394),(295,70124486732195721007661188),(298,140203504885856),(306,15638012006),(308,92919941062758),(310,96218610196582),(311,100616656707686),(312,100616522457190),(313,100617059360870),(314,819750800968704162),(315,119687567288489461315674144),(316,128106527785063),(319,3800358072196287201305),(322,2324505951910792298504),(329,55529901039657),(343,6174646317),(344,468429892825489444),(345,1765480330611736622),(351,572022030372397118),(352,128106594902118),(353,56221544649715656311455884),(355,2398355985198087471120),(357,631420753780200194819241025624),(360,7416311779893550694536),(361,7121303502796663005325),(362,8117436689976502100125),(363,887268507200036900),(365,15637749862),(366,4021714505178561273877),(371,11275149364),(383,131407277514854),(384,7010605022307299950695),(387,391847256133115929),(388,35667149065308140458106903),(389,468429891416006697),(404,11879686302),(413,3800484182882397790244),(418,824254399589310608),(436,16040943718),(440,55531780137013),(446,7010591510957521100953),(460,314467599763850286837285593114),(462,7121285481251126616208),(469,292766414929240089),(470,3911146628528636125200),(477,531457195314110505),(481,572022030372134943),(503,70124191570778093102628966),(504,7084410011900531949695),(509,3984965150914137309189),(513,1157531219388579990),(514,77680605177708426292412569),(516,140200686084268),(525,108312768168068),(526,109412279795844),(531,1044953324540182630),(535,112163609419908),(538,179226167279687),(539,179227241021511),(540,179227241136199),(541,118210990497894),(542,14362935495),(543,140203773485158),(544,140203772993638),(553,10872856628),(554,990894732896059540),(556,3579091737044815364113),(560,16040452198),(564,9445723876418326364256),(565,38083487868852574695440400),(566,16624427273292065200537604),(568,222658218901580),(569,1842001386934575125),(570,112710814679172),(573,218258830065735),(574,35738087776304),(575,120407396073604),(576,129203489095812),(578,972895730502123622),(580,140203303420006),(582,9445881498006969516134),(591,71938096822548198619160678),(593,300845505733192607123278528083850012336273),(595,69823350923296),(596,2211045117288815011800500217724932),(597,217706389553168),(598,217710416576588),(599,213858098855952),(600,436900846807654432),(601,38387896309796549945917471),(602,15089675361768039424004),(603,574470677118281420653844545669),(606,274854729019146898384798203934),(608,1513254010118275088),(609,3542139695506580029456),(610,114912724066400),(613,14027432032),(615,14027399264),(616,114912455172192),(618,14026940512),(619,941364485729419361),(622,1787978535861379090),(624,55530169475113),(625,11745435750),(626,12214337590),(628,8154348190872022229128),(633,292185285143130405016711774231),(638,122610110759111),(639,67405547480326508163293320),(642,4353895523839958990921),(647,31133418919791601765507113),(649,1071984266945257574),(651,77380660758732454326886425),(654,3837359656632313913361),(657,14564384864),(660,119311441666144),(661,119311441272928),(663,14564270176),(664,14563876960),(666,119310501748832),(667,977398780306587745),(676,999919526551707805),(683,14832853088),(685,14832738400),(686,14832345184),(689,1071967224515027046),(696,21103969179243074555277377280701726750),(697,9408659227293394673689),(698,12913288357382577635358),(699,122610245099616),(700,140202699612256),(701,122610244640864),(702,140202699579488),(703,122609976205408),(704,140202699120736),(708,1144036915530088545),(709,360328107062009881),(710,1144036915529629793),(711,1144036915530088606),(712,141304291393633),(715,572010482547138585),(716,9408902454660233035878),(722,122610110832736),(723,141302211158112),(724,122609573568608),(725,141302210764896),(726,119311038685280),(727,141301808111712),(728,9445732885817342951520),(729,8191345279406278180960),(730,9445732885817342558304),(731,9445732885816805687392),(732,120959769190533),(733,9445723876418527690848),(739,549471593689333786),(746,8117540229332121067556),(748,108863933456486),(756,7969961824275611672678),(757,29319771881897334705340461),(758,869295343665283174),(759,1153061705829851238),(760,70124449807177977076711526),(761,31435797948640151952490501),(762,129208186880102),(766,905329639316308121),(769,463922444504809545),(772,869297544030822544),(774,129207046316134),(775,65288746528713412728389734),(776,215507366297616),(778,1148524020201029785),(783,4501537039771236974642),(786,633895425966095133300089233584),(803,1648378493627318318),(804,1648386740300103726),(805,574469468155680882576013049958),(808,842268249416818790),(809,129205167038566),(811,968384433085554790),(812,140201020956774),(813,9999671349),(814,1044943977483362406),(815,83017289097254),(816,224853215133712),(818,468429891147571241),(819,224307486343244),(826,974901),(827,17047404663),(840,31132127499067310207008772),(841,4685909892270431715350),(858,55531511701549),(861,1744463027303781914697658664108048),(866,69826371108926),(867,3837319124235667931153),(876,17249067104),(878,141304358510688),(879,17248559200),(880,1144002826306986102),(881,30224768984008544149979140),(882,213862125879372),(883,216056316706820),(884,3320567072149536391172),(885,218255339962372),(886,216061149134924),(887,220459195646028),(888,3911115109377417396240),(889,224852409729028),(890,8560293671129125273696),(892,1148524020133863577),(893,3252489),(895,7121267467952061620326),(896,477434343301267532),(897,4021867644610805334060),(898,1801489334743490578),(899,1765480877145907216),(900,3219733),(901,1783495275789672464),(902,153135582879563780),(903,292172589650920822259486687236),(904,3252501),(906,3350805),(908,3252503),(910,837739354041778208),(911,3219739),(912,140200686084253),(913,1825605049955148860989759367036944),(914,3350811),(915,1787958191875989522),(916,1148518521636069513),(917,26295833830209098598187012),(918,3219749),(919,3350821),(921,3252519),(923,3350823),(924,3219755),(926,29318849486141356111101968),(929,3350833),(930,1153061708111528038),(932,7969961814929762885780),(933,3350847),(934,38083524784860919274651664),(936,32040113293503725050454064),(937,3252549),(938,16019964363487499526471684),(940,3252551),(942,16624242828372074685399044),(943,4095654622005155168302),(944,217711490449505),(945,32040260867454665727688722),(946,118761014403205),(947,217711490408545),(949,6789226070776260657254),(951,21103644608691702721597055422102224912),(952,900808995714924616),(953,774708206148550700),(956,17281079596588255268336518619606491154),(961,756693807639068712),(962,1144003375592931454),(964,55617007930405251917725829),(965,17282053283478733099583598636000542724),(968,89070240825444),(971,89070912028804),(972,35666780062882019517046803),(973,963859390498111574),(974,729666712316706840),(975,89070240825396),(976,9445804952204587901030),(977,864780198695960640),(978,633902376551498977442360238116),(979,3579064697305511960596),(980,7121267468501817434214),(981,828762947690086502),(982,842273747377504358),(983,855785096552456294),(984,1071984266005733478),(985,61963942288379895728021637),(986,855784545856962662),(987,1439012684131106701316),(988,1148526768912932966),(989,140203303157862),(990,140199075299430),(998,12550676639),(1000,4685927911613991731216),(1001,968374536541249639),(1003,140202632290479),(1005,69825297080375),(1013,819744202422255670),(1015,572010483352559669),(1016,128657491853468),(1018,69826370822199),(1020,454892702778204165),(1027,7674750851107746095244),(1029,2361390425161636970512),(1030,140200014848102),(1032,436889297707253777),(1034,140202632290494),(1040,65893984305373307922112576),(1042,19345137664825822487494672),(1043,106115691405456),(1045,3800452665933491224649),(1047,1842025578270933025),(1052,32947139699608022897991717),(1054,3726688208735562776580),(1055,842273747243344016),(1057,58337423097463289532391577),(1059,905332389907341457),(1063,8043573144790947397772),(1065,4686026979260921790480),(1066,102815142985872),(1068,572022027821924399),(1070,70125113998057619821199513),(1073,837758600931737658),(1075,2069038538899434169059723526389776),(1076,77380661164109754017366173),(1078,38385571736290644273176597),(1080,8707800064223880511621),(1082,3542067630215893598232),(1084,1807988108998335512592),(1085,842273747243344013),(1087,77379369959587935748825184),(1089,8006756223334684565657),(1091,986391133604241540),(1092,34088551882774),(1093,85765464072229),(1094,92369446150181),(1095,455616946485482163241080733832),(1096,172883715516359266454637735780497504747524),(1097,77379812681441304382668902),(1098,62870636635070970534658181),(1099,3542202739855123136536),(1100,12953460894),(1102,633895425929192633554361434208),(1104,314472435577827226393774432277),(1106,1783461189653897241),(1107,1153061708313059424),(1108,579426064126848921316006887557),(1109,828762947555868816),(1110,1765446791144415257),(1111,855784545856987280),(1112,38387305887873854989656080),(1113,55528894341161),(1114,257522056869060610790890029060),(1115,140200686117008),(1116,9445795942808189010016),(1118,314472435467128747553007640597),(1120,9445732885817342435424),(1121,224304331923501),(1122,122060220735590),(1123,807172572763133256171920867363),(1125,140200551866512),(1126,396351403905458184),(1127,140200551833744),(1128,3468384250457521315862),(1129,106115691372688),(1130,4058752127206357917737),(1131,7121285486199130292377),(1132,1153061704890040464),(1133,70125667436400930001584260),(1134,1153043564894724192),(1135,69825431552045),(1136,884795),(1137,9445602257235738861721),(1138,11878801470),(1139,7121285480700766822554),(1140,3911115109376611991556),(1141,3691421716),(1142,3959857188),(1143,9408740302525538148403),(1144,106114751766686),(1145,468429893160771625),(1146,486445391383207977),(1147,8707655931444088512657),(1148,3579064702804546494484),(1149,53330676531225),(1150,3959857172),(1151,55528894382121),(1152,8560118005452541993105),(1153,11073413173),(1154,463904850171019305),(1155,1153027620231028896),(1156,9445602261634725028000),(1157,140200283398314),(1158,716157013416116371),(1159,55528894382125),(1160,224307687669805),(1161,29140413947945),(1162,11879653534),(1163,1810540),(1164,1941725),(1165,4058752127205888016406),(1166,104466155298973),(1167,1144003374653358099),(1168,117661167190105),(1169,35667370430758769427669033),(1170,999920078253711519),(1171,106114550341789),(1172,831925026319285446649355436048),(1173,100065961246871),(1174,698125016612954162),(1175,7932969247590541803664),(1176,454916342882410533),(1177,166077403320548737723493462577566722703394),(1178,9445881489759491399833),(1179,9445804952208547520681),(1180,833258850064269364),(1181,13423386765),(1182,97318120980524),(1183,1783484832576913453),(1184,106114751733918),(1185,9445881489759491457181),(1186,8560158545546373832840),(1187,869295345141883030),(1188,923333042776555660),(1189,7010591510957722460310),(1190,6899906535218652323987),(1191,30240126828564),(1192,4685927911614461452306),(1193,1153061708312879287),(1194,56631627382820),(1195,828762948092846230),(1196,753723),(1197,8523653165),(1198,534855083523274103454310801556),(1199,106114550341785),(1200,1148519072331456662),(1201,572022031244599351),(1202,8043699254927503499411),(1203,12550619199),(1204,7416419880579332604062),(1205,8560118009301034098824),(1206,16020075098002834229239824),(1207,6778748973),(1208,6899911046515867852950),(1209,140200283332778),(1210,8117409654083744333971),(1211,1148520721666203798),(1212,7099155351487940967603626408411166),(1213,2576140874392781290742434960359449),(1214,572024229395619902),(1215,108312969625746),(1216,486445391383273517),(1217,35736275525641),(1218,9371810715761507786807),(1219,29139474128901),(1220,869299194036560032),(1221,9408744802284324855974),(1222,1153027618821636249),(1223,67102393593621030745907350),(1224,102816619552941),(1225,218256615301124),(1226,1153061708313092311),(1227,224308560142381),(1228,102816619421853),(1229,95668317429913),(1230,753715),(1231,257520848017082000808675057681),(1232,69822948237334),(1233,9445881511201578803369),(1234,128657491828933),(1235,69825297104947),(1236,571991241496346666),(1237,584377823914875376269286883422),(1238,499958389490360388),(1239,10846928735012479344649),(1240,1040492),(1241,986394433817075869),(1242,25993897523213369436422148),(1243,59380540940324),(1244,35667370430758769427734575),(1245,71335294196275308827746444),(1246,1153061706769375376),(1247,571992890763812890),(1248,257520544789345295033002434584),(1249,66498041364285305107202188),(1250,4353931535042644164655),(1251,761200156850913382),(1252,66196658585723574263423029),(1253,572009935610241069),(1254,217710416633932),(1255,574459795568361208039364018278),(1256,106115422937242),(1257,9408911431621575180353),(1258,572004985391734809),(1259,884835),(1260,59380608049188),(1261,968375087236694169),(1262,32439150157865),(1263,486445941139406884),(1264,328785314464317460),(1265,119859250946199),(1266,584378427566128469632441680012),(1268,6161744002556537618502),(1269,855785096552456355),(1270,9445795929614049476777),(1272,10805059632),(1273,455617249233495442757501714565),(1274,90713266470932),(1275,968378385771602073),(1276,1153061707037991102),(1277,8117436673482216865932),(1278,3246955742287815188500),(1279,7969961783589318647863),(1281,102265050800148),(1284,968375087236694163),(1285,463906499706937385),(1286,101167351906367),(1288,495452590638030889),(1289,855784545856987238),(1290,55529297059881),(1291,35737148137504),(1292,9999654962),(1293,531485236082286662),(1294,76773283538110211515326565),(1295,4021714505177285935108),(1296,102815948365981),(1297,463926292795432998),(1298,391847256133091353),(1299,1143983578141761573),(1300,105014568083509),(1301,454893802491289620),(1303,3691421732),(1304,106115422699664),(1305,8744738593318530015318),(1306,842273746169569427),(1307,121503283060772),(1308,455617249307282388811407106068),(1309,30240126844950),(1310,8043699253277296402579),(1311,9445800448059164459184),(1312,65289115531160426537730184),(1314,4649079464410648657936),(1315,65288783422205408773849233),(1316,8117346601489669456017),(1317,118210990096486),(1318,69826907979838),(1319,4353868500592994476102),(1320,6174449684),(1321,905329640255856742),(1322,1071965574308085862),(1323,140754602934374),(1324,6899875012220888047756),(1325,968375087236587668),(1326,16624242828368776486100996),(1327,3726571101399275610120),(1328,9445602264933259878560),(1329,1040476),(1330,1787958192144269316),(1333,50581092016169),(1335,7416383839136856023180),(1336,62870636635070971071570060),(1338,94569274712101),(1339,30240126902313),(1340,1153052360249286801),(1342,140754602672230),(1343,92362533871653),(1344,77378373754329416634441881),(1345,7121303500597303394344),(1346,65289926931165897587875893),(1347,69826908110910),(1348,995415928669397190),(1349,1648386740300103743),(1350,855785096552505513),(1351,292180448849430006210723225604),(1352,6789226070776797757576),(1353,860279345967980594),(1354,69825834000439),(1355,56631627259949),(1356,129205368479917),(1357,55529028624425),(1359,77076917031147808721412198),(1360,1153027619291398207),(1361,34088551882790),(1362,7896044202903877705786),(1363,7181475932),(1365,869295344202227814),(1366,94561557094437),(1369,292180448849484069200078495783),(1371,10268876852),(1374,29620711947609596695445539),(1375,7416419876731041906841),(1376,97318390276254),(1377,1153052362061488304),(1378,1148524020603682976),(1379,1153052360450637933),(1380,38387305910397901178519568),(1381,539807145985594446414204797064),(1382,77378373718300619548393624),(1383,8707655931444424056965),(1384,756688303839027224),(1385,140754603040958),(1386,57430765657765662059315344),(1387,8191327264457341984921),(1389,328789163828871193),(1390,1153061707172241598),(1391,3246910701343672049672),(1392,9445602264933259804825),(1393,118761685827679),(1394,1004372544080232510),(1395,104466155413667),(1396,106115422871725),(1397,698235057715132394369278263314),(1398,104466155282579),(1399,69822948237350),(1400,9408681751889541537939),(1402,968378385838825619),(1403,8523710556),(1404,486445941139087396),(1406,8117288054688406003765),(1409,140200686084266),(1410,6789181034780523896965),(1413,4353823444802960932889),(1414,218256615219225),(1415,4353927054535982620710),(1418,1144024266716463193),(1419,900819991233503286),(1420,999917878961954963),(1424,7416383844085530919048),(1425,69825834000446),(1426,990910678767476869),(1427,842273747243442339),(1430,1053962173263970376),(1431,6899870508621260685452),(1434,3726571092053426774024),(1435,3837170490052855488520),(1438,1783474932475453458),(1439,3837377660034230853640),(1440,11275640979),(1441,1053962173263855674),(1442,35738289020969),(1443,1053962173263740972),(1444,32038231518424479794610180),(1447,1053962173263904832),(1448,128657491853364),(1449,3837107435809445978117),(1451,38387305919409498479771664),(1452,4353895527687310065702),(1453,463926291654434857),(1454,3763460089245669244944),(1455,38387305919409498815537198),(1456,572010484828979259),(1457,5354813653491273922465216791248900),(1458,7896035226495579521173),(1460,572010484829003835),(1461,486445391383273513),(1463,104465886920727),(1465,617041529609068564),(1466,1053962173263708200),(1468,572024230804463647),(1469,35738087710761),(1471,35738087579673),(1472,405371249087438871),(1475,3837251552646923583513),(1476,468400752277372933),(1477,3246919713490326421521),(1478,396351403905458196),(1479,56631627194404),(1481,680091924392255496),(1483,12214788148),(1484,53330676416537),(1485,1153027620230922289),(1486,1148524020201087126),(1487,531457195313979417),(1488,1787984580960264210),(1490,35737819144217),(1491,729669461565677620),(1492,3837377657284981891077),(1494,531458844850053142),(1495,425883413369146834369548369936),(1498,3579064697305511960584),(1499,141295700705376),(1500,35736879570961),(1501,14905257468874591666192),(1502,4686022466316049661978),(1504,572022030170857531),(1505,69825297129531),(1506,5638727773255976118991888419274760),(1507,10847144907794593128457),(1510,65288783422205408773832849),(1511,69823350825001),(1512,2109588495269298967992738181750792),(1514,104465954168871),(1515,140754603040990),(1517,4095654622005155168305),(1518,572022030103961662),(1521,8707732492637753811089),(1523,633902075020948267349203140680),(1524,1076430138118160478),(1526,55529028624429),(1528,77075773269958246540673171),(1529,572024230268117079),(1530,572024229194113079),(1531,3800358068347996520473),(1533,216057726263300),(1535,1058448727910678691),(1538,38387305919409498479984711),(1539,571992890495377430),(1541,8707854107422362206348),(1542,3173164278886158188548),(1543,66497819940298878983766068),(1544,69825498456095),(1545,53330676473887),(1547,31435318297265438351237145),(1549,35667370430758769427931209),(1550,7342335617775384059926),(1551,4685909891718998056985),(1552,572022031244836955),(1553,33249297426088779860983830),(1555,14647169698224553762867),(1556,102258474033189),(1559,486445941139406916),(1560,1810554),(1561,66498963701488990584733843),(1563,14499672300780288917508),(1571,55616233081580814252646462),(1572,7895936133009253769302),(1573,53330676359185),(1574,968374536876777616),(1576,3914960668636651497293875316981847),(1577,292768064330965033),(1581,794715),(1583,1053962173263577112),(1586,3247018808627530489881),(1587,250090184728802307448267677721),(1588,4381532824272802590414346522083366),(1590,77075773301490041740353689),(1591,35667112131297494144983062),(1592,29140413898787),(1593,876589),(1598,436900846807162889),(1601,122060220735686),(1602,35737819275309),(1604,923333042709495965),(1607,91882088771732427979923472),(1608,1787984580960362514),(1609,468429891147571236),(1610,55617339989819574940057736),(1611,7379553414028603498597),(1612,4353900032388126613551),(1615,7969822189595405746312),(1616,65288746528717261757423752),(1617,572022030170857527),(1618,8560081976655388672039),(1619,2804229396312455528452),(1620,6778429485),(1621,118210789040281),(1622,7416419880578258722952),(1624,57181383073837),(1625,876645),(1626,454892702174224403),(1627,628940037776913478527738871934),(1628,534847829968333896031388483717),(1629,7969822190145161576581),(1631,3246955748884884955141),(1632,990902432094724249),(1633,117658147291287),(1635,4219248810406530747288944932692101),(1637,32439150157850),(1639,17114341551),(1641,1143998427992055934),(1642,572024229798092847),(1643,292185285143085369019565654038),(1644,70124486732196270763475077),(1645,8560118007651766509701),(1646,8560118009301034123397),(1647,1148519072331587753),(1649,13422633001),(1651,69826908110942),(1655,8117409651884117090444),(1656,16322195845417702990692356),(1657,3579082729848782200849),(1658,999917328065290387),(1660,89070979162164),(1661,842274297670394025),(1663,869297544769233062),(1664,13422633063),(1665,463926291855745069),(1666,56524071293054690513903766),(1667,1144042962843959422),(1668,3837377684774920298501),(1669,7416370333286044696709),(1671,129205167038618),(1672,995398333597196435),(1674,729669461498568728),(1676,218256615178244),(1677,61662227405362346151051288),(1678,999920078253678749),(1680,986391133268639884),(1681,463901001746030614),(1683,6778789965),(1684,56631627194409),(1685,1144014367621652543),(1686,990887036516016261),(1687,688321261383786147337877004296),(1688,120409275457693),(1690,55529297059885),(1691,3246919708542524096529),(1692,66498447125092136012382340),(1695,463924643527991334),(1697,572024230804963375),(1698,7969822190145161535621),(1699,314473646569893875051563532364),(1701,55528894341140),(1704,69825498636350),(1706,54168251868404479359304285120224337928),(1708,53199119402182096639008866),(1709,4353850486194484994118),(1710,54429986775078),(1711,1148520721598955670),(1713,31435502800738821360656454),(1717,531454995149824019),(1718,90716957892709),(1719,4353854989794112364566),(1721,990910678700294285),(1723,905319193217540233),(1724,1153049061714403473),(1725,4353679326865300561939),(1726,1071986469257216049),(1727,57181383196717),(1729,91813382119446),(1732,1148518521636069520),(1735,128657491853412),(1737,55616823408919120069165201),(1740,65289410679057909309145233),(1742,9408911452514041708695),(1743,55617340003333672759754888),(1745,119307279974452),(1750,900805694293991495),(1756,9445804936813304217769),(1758,905332933354242100),(1759,4353827965996116385811),(1761,120409073885247),(1767,7084405508850257690774),(1769,1148520721666203814),(1773,102266795630643),(1775,35738289037351),(1779,140203572158634),(1781,3984965149814424313933),(1784,218256615251993),(1785,427876053152079903),(1788,3431247536591793700868),(1791,6778478637),(1793,12483657820),(1795,1409131),(1796,57181383008297),(1797,6778363945),(1805,55529297059864),(1811,486444289992597540),(1814,6899816456628497383448),(1815,69825834000443),(1816,9445804950007443751057),(1818,15905841244),(1819,574459795051730762488013561893),(1821,67401968339036117913903126),(1825,4501537032623471943730),(1827,62870636617056572025176197),(1828,7248552027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2287146 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x279e21287530959 0xd0c20a49ef8aa6 0x99437a4a01840a 0x1fea37ac43b1906) (w 0x155c6834a058aba 0x7c44494a078ab6 0x1632449c6df040a 0x5e422a4a0f8a96)) (q (w 0x124c30c870288ab 0x290e3c78646945b 0xd3434380db06b5 0x299e33a8c910b92) (w 0x5742088205104d 0x19cc364866c94d3 0x29b603782a08d93 0xe4c0d780d70dd1))) (q (q (w 0x89c41c861d0b8e 0x13c45c040d78052 0x29ce2be86d289e3 0xb1a45cc6131171) (w 0x11f623e83f90176 0x11b253dc1fd0829 0x2cdc11983110632 0x96c02c827f17ee)) (q (w 0xc4626a800684ff 0x4f254ec4cf08c9 0x15dc2d84aa9876a 0x7c410280b0955f) (w 0x2ac6194866e83e3 0x2a2255ac6891499 0x11c3374ab98876 0xe9c45b890509aa)))) (q (q (q (w 0x2b6602387a09577 0x1b4a4f6c33513d9 0x221f6c3ed0b02 0x174a579c8d3040a) (w 0x29257dc2410846 0x1a4257fc5150ace 0x1892580c3a70166 0x268a312c613067e)) (q (w 0x234c2084b078c26 0x1f5c06580069613 0x26e267857d0136 0x18fc26a88b70e89) (w 0x16640238ac30ce2 0x1666413839e8197 0x246a04dc5290135 0x2d452286110432))) (q (q (w 0x2e241128c730766 0xff45a28c850516 0x2d618b860104b6 0x29a10cc1fb0161) (w 0x160455842258752 0x306a294c64d17ae 0x1354467463f8bfe 0xa43754b118da2)) (q (w 0x6f4176820f114a 0xfdc1fc88ed11fa 0xfda589c3490726 0x312c25583150762) (w 0x8fc6494b1b9826 0xb4015835e963b 0x364c0b880b0963f 0xaca594c11f01f2))))) (q (q (q (q (w 0xbec52242b38dda 0xb6c13785f49657 0x184c26784669663 0x234c546892e9667) (w 0x2a362198a8e925f 0x186e30d86190c7d 0x341a547c06b0ed5 0x2ce64e185590abe)) (q (w 0x1ecc6834b3b910a 0xe6c0bb81790f0a 0x249c1e988f11676 0x2214413808307a2) (w 0x18ec4dd43d19442 0x183e038860e87a7 0x127a4ddc0711145 0x14d42dd4b4b88c2))) (q (q (w 0x2d4a5a6c4cf03ee 0x2bb43c24b538476 0x2d5651082e9010e 0x28840bb818d0f09) (w 0x2ce20c6c1791a0e 0xf440c683a305b2 0xce45aa42d987e6 0xb6616c8be3104e)) (q (w 0x6341f981951675 0x15241698196832b 0x12846838547032a 0x6360c688e705b2) (w 0x5e415a89491a0d 0x239c0dd89270316 0x2c20cac18d196e 0xba415a849b01a2)))) (q (q (q (w 0x1e1401d87b3005e 0x22c0ce817702e6 0x20c518402f9442 0xbc68381791386) (w 0x63416a81950312 0x1e1404383d2805f 0xbc23c8483147a 0xd4455e402f9442)) (q (w 0x626375883d0452 0xdac08582530dcd 0x3da0c6cbfb186e 0x35408d87170e12) (w 0x11b43ac88c68237 0x656089810f0956 0x389a0ddc6df126d 0x2732169c23f0c6a))) (q (q (w 0x18bc1ac8c93184e 0x7940a242d593b2 0x1b7c57941e58286 0xf4636f841085b3) (w 0xb661c0833f05b2 0x56a1e9c3b5014d 0x80c20b446d8ace 0x1864358449b8dbe)) (q (w 0x113c247875e8a93 0x10dc3ac8a428f67 0x1b1433e86a509ea 0x231e2b3851112fa) (w 0x1eca473c0bd0b35 0x2a42fb88c718fa 0x166c12886410862 0x19f427a85df097a)))))) (q (q (q (q (q (w 0x45c4d3836b05f6 0x1a9c36286a511a2 0x159c347851112fa 0x16c00182628f67) (w 0x1cd4247844f00ae 0x27443388530dee 0x17dc2cd87b3095e 0x10c42ef80a9097a)) (q (w 0xdac27a825105f6 0x19f435386a50c82 0x1b144d38117022a 0x144434788d112fa) (w 0x5a202bcc1f0ace 0x2fca02dc0710a66 0x24a25ec67b0bba 0x12f427a409389e6))) (q (q (w 0xdba25ec5670d02 0xd8c27b40938126 0x2cdc37343638d0a 0x8ce14183230466) (w 0x2a2141c6190c8d 0xc8e1288367183a 0x16742cd80bd1015 0x1776473859c89e7)) (q (w 0x1dba352c9391311 0x2a9c57b85dd0c66 0x1a4c089880a8d4f 0x190c26084370b42) (w 0x198437887690eb6 0x2692260c567095e 0x1f14660810108aa 0x994191836f0226)))) (q (q (q (w 0x19041b186170c86 0x13ea191c3bf106a 0x17e404983670bbe 0x159c02b8363097a) (w 0x1d7a362c68f0a22 0x1f8c36283c50646 0x1a9c2a785510aa6 0x159c288868f17e6)) (q (w 0x1a7402b83c5078e 0x257a191c443108a 0x35bc378432b8656 0x186440584bb0226) (w 0x2bdc2ce85dd0b36 0xed42b385110d1e 0x12ee02b83c5078e 0xf1c2a4c5490de1))) (q (q (w 0x2112353c69d078a 0x303c3ff8819166a 0x76c3e281010d4a 0x7443538c7d08da) (w 0x20dc1df8835074e 0x153c3f18567076a 0x15c25d85530aa2 0x20ec288869d17e6)) (q (w 0x12fc2a446a58646 0x15442b386a50b42 0xf1c1e284bb0aa6 0x144434e8bf300ae) (w 0x24a191c3231076 0x2d7425e85db0bbe 0x159c1b183c5078e 0x44c22c84fb0127))))) (q (q (q (q (w 0x1d6425643638ace 0x64e0c987e8897b 0x1f243df8e2d1a29 0x176e32d83228a93) (w 0x10cc12884310171 0x44c1b18a3b09f6 0x159c673864100ae 0xd8e34785110646)) (q (w 0x202c52784b10981 0xf1c1da85670126 0x243c3e14093878a 0x2cc258c6090fb2) (w 0x159c67383470126 0x1f241da87cb0d1e 0xd8c3df8057077e 0x682049c3230a22))) (q (q (w 0x13ac258893b03f2 0x110c25d85370a9e 0x1f2c3e487bf0126 0xed427685db06c6) (w 0x339c1a38057077e 0x24e191868f0ace 0x1e621b1c3871311 0x199c38a80f501b6)) (q (w 0xd6c4d880290c32 0x45427b44b186b2 0x1544258411589b6 0xf1c1e284f30aa6) (w 0x4d46738057076a 0x159c19183470126 0x19a2049c68f0a22 0x2a6c3fb4323899e)))) (q (q (q (w 0x26a416488a08963 0xefc47688fd11c2 0x1fda164c3470fce 0x7fc41344bb97da) (w 0x1f84198840f0a62 0xd1c1ad80ef0976 0xe1c101868f0592 0xb241e987e88593)) (q (w 0x1f8c04984b10fbe 0x1f8436f80408593 0xd840e887f7121e 0x301c1d387e9068e) (w 0x1efc08987e31112 0x2c8225dc0930592 0x1fdc48787e10662 0x51c02480550fda))) (q (q (w 0x1fa41a387df0976 0x3cc3aa822304a2 0x24c28c8c0703ca 0x83444483c7078a) (w 0x1efc08987e31476 0xb263f184b10592 0xd6209cc6df0271 0xb263f183470592)) (q (w 0x14bc258c4cf0b75 0x13060df80b08977 0x109a0d3c1a710f1 0xbbc43c426984d2) (w 0x14de4658a7289e7 0x2c22edc4d10161 0x7bc05845df8402 0x148c04a46098402))))))) (q (q (q (q (q (q (w 0xb545338760812b 0x18142a986b10c5e 0x1ea437f465b8d66 0x1dc457f87848cd3) (w 0x2afa352c0fb0f36 0x1a92353c385067e 0xd4352c0431956 0xdcc331815f14e2)) (q (w 0x1ac14e82a704ce 0xcfc1b1861511a6 0x1a9c3348883070a 0x2bfc36f40358dbe) (w 0x1856469840e86c7 0x210c14e866380d6 0x58a202c385080a 0x257c1c281ff068a))) (q (q (w 0x1b1662487f28d4f 0x9ac3538267024e 0x1b1237bc035080a 0x1bdc0b3806b125e) (w 0x1a9c4af8267070a 0x1bde01a840504d6 0xe1437b83630cd1 0x1dc407c87ec86c7)) (q (w 0x59c65d807106c6 0x1a9c4af8267070a 0xd8e01a840504d6 0x11420d88470ee1) (w 0x99c334810309da 0xd4353811f0dee 0x9ac1b181230162 0x145466b46ff880a)))) (q (q (q (w 0xa9c2fb86ff0866 0x424091814d1282 0x9441c286f706c6 0xd4202826b0d4e) (w 0x335a1b1c6690d16 0x145421985ff0d16 0x1ac46988ae8d4f 0xe14353810902ce)) (q (w 0x1014135895f04a2 0x59a37bc669006a 0x1bfe1c28b9d1376 0x48c1b98941081d) (w 0x257c1c286f70dfe 0xd8c01a840504d6 0x49c523892e8def 0x1b6c45f46ff870a))) (q (q (w 0x257c37f83630dee 0xd601a840504d6 0xd4004832b1085 0x1ac46983748013) (w 0xd60048385051e 0xe144a3895f02bd 0xcae4a38a40851f 0x92c1b1c95b1045)) (q (w 0x1be4451889f080b 0x2d8429846f78012 0x1dc412483628dff 0xa441c280af0dee) (w 0x1be4451889f0012 0x47c07d828e86c7 0x80c29881688def 0x22ec4ad88288eb7))))) (q (q (q (q (w 0x32ac1c28aff0ed3 0x19a4004824b0086 0x335c5958c228f33 0x232468188308f53) (w 0x2437c824b0f32 0x2bfc42447998cd2 0x1be43ad87991082 0xd8c00483850076)) (q (w 0x1e6633480431956 0x19a43d9c38515fd 0x210e25185ba9017 0x126c36f88d309aa) (w 0x2414c83850492 0xc4446948538406 0x163c101849b0dbe 0x3284080885308fe))) (q (q (w 0x202c10185310eb6 0x32ac0048299070a 0x1ae437b86690086 0x1e6c12487688533) (w 0x32ac1b180090532 0x1e6437b86690086 0x232468188488533 0x2412486f91062)) (q (w 0x1be43c2447f8cd2 0x1bdc3cc829908fe 0xe14195429986c6 0xa6630982988657) (w 0x328446d894112d5 0x257c1c2853300ce 0x1f4c02286f7128a 0x94435343638cd2)))) (q (q (q (w 0x25ac15287710f36 0xcac65081091282 0x1f4c4a2895f070a 0xcae1b186f70cd2) (w 0x42414786f90d49 0x1e6c3b883850d4e 0x94437b86690fa6 0xcac2988385054a)) (q (w 0xdf2195c33f06c6 0x86c4b5894107b2 0x103a10dc009070a 0x48c4a082a506e6) (w 0xe14195803b051e 0x86c4a2895f0012 0x544331403b8532 0xec14b8385006a))) (q (q (w 0x1e243f640098012 0x21941d3891c806b 0x208c3f68d3507ee 0x287a01dc30f066a) (w 0x26da10dc34b01b2 0x352c58e835905ba 0x19466c428f847e 0x99c124829e852f)) (q (w 0xa3c41182970ee2 0x340444f83850076 0x219201dc00910ee 0xa7c11188ed19f6) (w 0xec48a80b104d6 0x2a5c411403b870a 0x25ac3b8824b113e 0xec0358341054e)))))) (q (q (q (q (q (w 0xd6201dc83b070a 0xa3e1c2837711de 0x1244653834d06b1 0x352c4db89550056) (w 0x88c10582491046 0x101414788a2852f 0x88c14882970ee2 0xee41d803b113e)) (q (w 0x5a2147cd011961 0x14440818c9f0bbe 0x1f4c44d42978a1a 0xa5e0328385052e) (w 0xd61c281270069 0x13dc26d84d90951 0x26b411786d70ac2 0xfc20f8c930b9e))) (q (q (w 0x48c1b980b10102 0x208c00e85bd0212 0xa66081889b0c82 0xa644bb8e1b10c9) (w 0x16f42f1813504f6 0x340414b803504a2 0xcd414e826b0d16 0xe14032828f1046)) (q (w 0xa3e45088fc806b 0x243c58e821b136d 0x1fb210dc23f1a96 0xcd44d8862d159e) (w 0xd4451821b1046 0x20ec44f8d01003a 0xa3c47640358076 0x228c1a483af0437)))) (q (q (q (w 0xcd45938c6d10ca 0x21dc3458a971046 0xd046c4428f8012 0xa3c3b8429798da) (w 0x227c41d803b006a 0xee1928d9e806b 0x57c0e88a0d07f1 0x5ec4b880b0851f)) (q (w 0x21944a686e10533 0x21dc1c286b9137e 0x47c076816b0012 0xe9c62342dd81f6) (w 0x228c6c4837900d6 0x47c1c280fb05ba 0xd400488771076 0x3e450140358d16))) (q (q (w 0xe1414742dd81de 0xe1457882dd023e 0x334c0af428f80d6 0x47c1c2828f0dc2) (w 0x230a147c68b00d6 0x23b4014822b0de6 0x3b216ec0d311fa 0xb7443982998532)) (q (w 0xa3c6c4811f070a 0xb761478d8919a6 0x34fc51185c50dc5 0x276c1358b28864b) (w 0x1edc192432b870a 0x1fec19588bf064b 0x21cc47e88ed0052 0x362416e8cd30532))))) (q (q (q (q (w 0x9ec069811f051e 0xa3e01a8385026a 0x1e6a14cc2fb19e1 0x364c3c480b11a0a) (w 0xe144b88a350202 0x13a401f42dd8fe6 0x1e6c043824b1a5a 0x55c65888291442)) (q (w 0x21ac16e8a3502a6 0x14c444d87ef0c0a 0x40442083850a66 0x1fcc004887d117e) (w 0xb7c6908a3282a7 0x21c3b2824b159e 0x2884091879b1582 0x55e08082dd146a))) (q (q (w 0x21ac0ab8cb11051 0x22fc09a884102de 0x54c3f9800910fa 0x17e4307889a82af) (w 0x4040a981570c0a 0x27ca0a9c8bb0fe6 0x31245f84157870a 0xcae147884085bb)) (q (w 0x9ba1b1c8ed1081 0x36244c58847008a 0x2a7a1b9c153070a 0xdf60a98d890142) (w 0x4d46a5820706b1 0x88c42082079176 0xe1400e8915054e 0x93a202c06b0142)))) (q (q (q (w 0x28448a806b070a 0x20a420281531b12 0x1e6a127c1531b12 0x93c64a8cdb0656) (w 0x3624050806b06fa 0x2443e838506e6 0x54a127c1530d72 0x1fc0ab42dd85ba)) (q (w 0xa3c3cd87f3007e 0xa5414886c51082 0x2443e826b04ce 0x81a03fc1530d72) (w 0x744208207847e 0xd8c43542959176 0x54c14b8dd30446 0xa543cd432b870a))) (q (q (w 0x184c03f80af0656 0x1fe1c2824f05b6 0xa5a14ac53109d5 0x18c0ab42978492) (w 0x1fcc01d8c49010e 0xe1414787290f36 0x54c35c800910fa 0xa3e0a982971082)) (q (w 0xa4412580af0f35 0x1fc4148297051e 0xe1412782db0c26 0x23dc0ab407f82a6) (w 0x1fcc19a83850076 0x34042de85cf0c5a 0xe1419a8013157e 0x1ca403f841f1176)))))))) (q (q (q (q (q (q (q (w 0x25fc20d882902a6 0x2144f2401380fe 0x10ba0abc479093a 0x1b22127c00b195a) (w 0x127424b81570522 0xde40358333049e 0x47c57880af1b12 0x54c1c288290026)) (q (w 0x3ec076401380fe 0x1ac1278477030a 0x2bc416e8d8912c2 0x1fc0a98385023e) (w 0x210410388ba82af 0x55c20d801d0026 0x88c1b1401380fe 0x1ca46e9886b1522))) (q (q (w 0x54c1c2801304ce 0x1f8c5d38d928027 0x283c4bb8184803b 0x3b467a81c50a96) (w 0x1d2429581271652 0x1e243f4407f870a 0x3b60048127070a 0x57c07680a31155)) (q (w 0x28e093838500ca 0x9bc296804300fd 0x282457a874904d6 0x255c00480a30f46) (w 0x1fa203fc385024e 0x4c03f800901f2 0x1e8c07f87e88147 0x255c004807f0146)))) (q (q (q (w 0x1fe0098385024e 0x59a051c9f70025 0x2b5a076c06b0402 0x9bc05881cd0086) (w 0x1c403589db04d6 0x4c093838502ce 0xfe403f40f98146 0x28c07c81d1074e)) (q (w 0x20d2009c0130a4e 0x1b8405883e10dfe 0x2124081815f037e 0xe9c00984ed0cee) (w 0x1fe1c28cb900ca 0x3403f801d119d 0xe14057407f870a 0x3e44ab879e81f3))) (q (q (w 0x1e7a03fc07f070a 0x5c43cf40af815e 0x743c48cf90162 0x99c00ec3850fc6) (w 0x7203fc07f04d6 0x1fc4a5837504d6 0x18646b6401d870a 0x2cc03587a9053a)) (q (w 0x308c27d85691b12 0x2454511843304a2 0x13b41c2883b153e 0x211400e81230212) (w 0x144434685f70d72 0x33a03fc6130026 0x19c232879f04ce 0x3e603583850a66))))) (q (q (q (q (w 0x288c12883410549 0xe1402280f91076 0x4c00e811f09da 0x2a7c07cc06b108a) (w 0x4c00e812309da 0xa9203fcd8900fe 0x3fe1358385122a 0x20ec3cf8aff0cb9)) (q (w 0x3fc0388065087a 0x3fe00984ed070a 0x284c57f86131075 0x2da441a83e102a7) (w 0x48c08f838501fe 0x4c03f8849003a 0x1b0c1d3815281ff 0x4241c284f70cfa))) (q (q (w 0x159c288868d003a 0x1fe009807f1092 0x1ac03f80f90ed5 0x48c1c280ff0162) (w 0x14d454e401d803a 0x245414e407f80e2 0x5a410080b104d6 0xe1400e8531193e)) (q (w 0x153c35a883481f3 0x92c275881919f6 0x211400680f912fe 0x8040588165023e) (w 0x742988c9f02d2 0x256c42440f9870a 0x3fe64a8d891032 0x47c10080f90f3e)))) (q (q (q (w 0xe140b28c9f02d2 0x3e600e8531108a 0x21120a9c38519bd 0x20640a9884912b6) (w 0x9ac124822082a7 0xe141358153015e 0x58a057c0f900ca 0x2bc058812303de)) (q (w 0x14c41c280f900d6 0x1cdc33340af803a 0x190c210826101f3 0x2d642f0844b0c8a) (w 0x10cc28a80a50ada 0x19dc42485bd0bf6 0x53441d8d890f56 0x9ec024807100d6))) (q (q (w 0x4c276838506c2 0x3ec3cf820b108a 0x59a0a6c0af0206 0x14c41c280ed1156) (w 0x3fa076c14d003a 0x3ec3cf80ed0246 0x5341c280af0206 0x88c16b40ff908a)) (q (w 0x11dc365858e82a7 0x128c421808f0b66 0x1354298834101a2 0x52c64a80ff13d6) (w 0x1e7c0a680ed0246 0x2bc08180fb0202 0x7400984ed070a 0x23e62586f0803b)))))) (q (q (q (q (q (w 0x994057c43d0171 0x2afa076c7bb008e 0x184c03f40ff866a 0x40e291850880ff) (w 0x10a0a5c4d3100d 0x44c26e414d8a4a 0x72c2c6415781c2 0x59621d84850a06)) (q (w 0x29ca0b3c6d914f9 0xb0413441718db2 0x6fe1f2821e830b 0x7161388265084d) (w 0x11aa0f7c56d0e01 0xbc402c831d119a 0x82e5b78146840f 0x154c2a88e070ccd))) (q (q (w 0x8bc1ad86b308e6 0xdc4416421f86b2 0x87c4164221903a 0x20741a486a30442) (w 0x88c4b4421f9032 0xd6c0778c9f11da 0x20641a480710a66 0xdc2110c81d070a)) (q (w 0x92640e86a30cb6 0x206412482211045 0x1ff410f87c3105a 0x1ac472829c843f) (w 0x9bc5098073074e 0x1ff41c2821f103e 0x18fc6df82988443 0x8842de8a230866)))) (q (q (q (w 0xd640148223045e 0x4c28a836106b6 0x88640c86750ffa 0x92651182990c7d) (w 0x9bc03981c9151d 0xd2c1a68d090492 0x87c1b082210d06 0x1ff40098605070a)) (q (w 0x19a0e4c8190cea 0x11413387730c26 0xe14656801309da 0x107c649406780e2) (w 0x88615184630446 0xd2c1a68b1f143d 0x93e1ac8c9315f2 0x14cc03386130441))) (q (q (w 0xe1440c85f9008a 0x208c038801309da 0x1ca033c7fd0392 0x19c13782c11202) (w 0xe1410f81c91046 0x31c2033c82d0ffa 0x1ce0de8cf10696 0x1cc40e4c2fb04c1)) (q (w 0x90c37385e10bca 0x6f4127834b0862 0x16f4309835b08ba 0x13ac07786570bf2) (w 0x2d1c4d2855b098a 0x1ff440c867506c2 0x208c28f850d105a 0x1f0c28c88290a42))))) (q (q (q (q (w 0x88c5ff422180ce 0x1794127812f04a2 0x1a421887e101fa 0x19d42758b3308ba) (w 0x133c309850d103e 0x208c37a85bd0bf2 0x1464414851f0a42 0x17840e485e484cf)) (q (w 0x1cc4134c4350393 0x8bc0de86e70eae 0x146433a89550486 0xa3e2de85f90a42) (w 0x1ff437a8267083e 0x208c28c88290a3e 0x87c40c83610a42 0x88403387c3105a))) (q (q (w 0x99e2ae87e08443 0x34743f042918a3e 0x20a414882210aee 0x1f0c10f851f0a32) (w 0xbe46ef422180ce 0xbcc1fb429184c2 0x133c336429785fa 0x26c44a8830f0c5a)) (q (w 0xa5c452864907fa 0x1cc414885e30c82 0x93c121822f0dce 0x32cc22185f90b7a) (w 0x19d40de8ba10f1e 0xe9c05b820a8523 0x22941fe83f90642 0x88403387c3103e)))) (q (q (q (w 0x1b64246420b8e7e 0x2c8c26788310533 0xa7618782f111f6 0xe9c1db81671061) (w 0x82c14e83f71732 0x6f45d0829104de 0x207c40c83610c26 0x20b403387c30ffa)) (q (w 0x1a1c1a580908523 0x20ac1fe8cbf016e 0x191c452870b0b7a 0x14f435f8d43149a) (w 0x254431985550a76 0x32cc34e89b114c6 0x2e843c787770e7e 0x1922048c675037a))) (q (q (w 0x2c3c137429d852e 0xbe41fb42a384a2 0xb5e2de85e31932 0x1ee40238d9d0879) (w 0xa8c6af820b05ae 0x32cc30287fd053a 0x19d40de8ba10f1e 0x208c048883107ca)) (q (w 0x1f0c41682210522 0xd8440f881900ce 0x2b7c1fc4067843e 0x264c18a80970eaa) (w 0x148402c8adb0696 0x2ee41278359163e 0x207c30382390cca 0x782048c81900ce))))))) (q (q (q (q (q (q (w 0x2064033820b8c0e 0x2ee43aa40678122 0x19e033882c8123 0x39c0058d390fc1) (w 0xddc1bf83830262 0x17e42de85e304a2 0x16142a58641105a 0x1b4c53e89530b06)) (q (w 0xf6c33a847715ba 0x6a073c0670db6 0x36c47689590a7a 0xd6c358862f0d0e) (w 0x207435183490cea 0x1b6c53e85bd0e42 0x19345a387e1090e 0x1b6c1ed8953105a))) (q (q (w 0x1c843f0413180ce 0x88644c8414843f 0x20c2073c0e70261 0x20b2098c0e71362) (w 0x157425d42918c0e 0x1f0a151c6df03fa 0x29ec03d830f15b6 0x1a7432d80670dbe)) (q (w 0x596292816485bb 0x29d43f082dd049d 0x20c43fe8291105a 0x2de45d7429181ce) (w 0x1684249855103b6 0x191433684b90b36 0x2fcc2b386410c32 0xb7628c862d0d3a)))) (q (q (q (w 0x20b2195c6df1171 0x1dcc47680691c6e 0x2bd40e189eb103a 0xcac3f082dd1052) (w 0x1f0c31686750c26 0x24f41c087af0012 0x20b20e1c06707e6 0x19c1c083d10cb6)) (q (w 0xa4449e81c31046 0x19c1f9869d0262 0x86a098c0e71062 0xe9c41883490cea) (w 0x4c403383cf103a 0x2e1a033c81901ce 0x1b7c20c40e78c16 0x1a3c30089228263))) (q (q (w 0x86e2b085b28387 0x1f82148c8991541 0x1a8c40e42dd83ee 0xd061a98d7a8667) (w 0x8601080290511 0xd8e34f86a10959 0x29f21b9c86d11d9 0x34fc4144375874e)) (q (w 0xa7c065838a86fb 0x4d42b9893d05b6 0x83406a870d14ea 0x206c551888904a2) (w 0x1b64014822300ce 0x2a32065c6d906ea 0x1a3c53988290a2e 0x1f0a1e8c0671036))))) (q (q (q (q (w 0xa8c5a6881f0ae6 0x101636c855d00ce 0x8341098a7306f9 0x29d21bec02907a2) (w 0x145c41443d1880a 0x42406a81030e1a 0xe9c5518889041a 0xf44411804306fa)) (q (w 0x19c40d86d90196 0x36fc19240cb8052 0x1a3c28b84330a1e 0xc9601480671036) (w 0x178a1bec22f1059 0x273435885c30c32 0x1bac09b820906c6 0xa41a08a3b0e1a))) (q (q (w 0x17fc1a3868f06b2 0x196c39083328413 0x3c42b986e3103e 0x10163fe802900ce) (w 0x1ab4333882f0b39 0x1a1c35085cf0c66 0x2a0440f85bd08c7 0x4942b083a7122a)) (q (w 0x22244168e07083e 0x36c27585090a06 0x1f0c386852701aa 0x96c12f87fd080a) (w 0xc94414837d0412 0xa407780430bfe 0x1a3c1a383590196 0x82641180671036)))) (q (q (q (w 0x2a8a192c7bd14e9 0x824192825106ea 0x19c40d834706b2 0xa4202870c8413) (w 0x19c40d834706b6 0x1a842548050864b 0x381c117865b1922 0xa41a0882d155a)) (q (w 0x206c1a3868f06b6 0x15f421e405180ce 0x11c16d86d50912 0x40c414437d8db2) (w 0x4241be80431446 0x110c5518a3b074e 0x29d402880671036 0x2d1c2af820880a3))) (q (q (w 0x1b4c28d858306b6 0xd1c368864d14e6 0x40e22180671036 0x107c2e6891709d5) (w 0x149c281856108c6 0x101406d869f0f86 0x207c28d832501de 0x1b6c36c88eb0cb6)) (q (w 0x206c1a386750206 0x8bc11c860500ce 0x40e2de84430086 0x136c47583250195) (w 0x20a4219851509f2 0x19c40d86750206 0x29d43de822f0472 0x23744ca8b468197)))))) (q (q (q (q (q (w 0x15f436c8bd7008e 0xc962ab8b468207 0x15f428180430205 0x20a428d850d0886) (w 0x146c13341038a2a 0x101608087e084cf 0xed423cc6df103d 0x20c434e8819150a)) (q (w 0x1434033881b0206 0x11fe28a88290a36 0x1ff453a833b0171 0xaf41c3850104ea) (w 0xcc1cf888f02c2 0x10bc320800b001a 0x15fc24b86bf168e 0x16d42dd85610aee))) (q (q (w 0xe9c1da881f0406 0x20b44ff8a85103a 0x1a7420284eb1032 0x206c34781031062) (w 0x146c286844300ce 0x145441485210f86 0x207a133c26708fe 0x15f410188311946)) (q (w 0x1a3c2d885bb0ac2 0x11e213ac0671036 0x15f4418869d17ea 0x11e6033881b0ac2) (w 0x9d423c82dd0b65 0xb7602386d684eb 0x11e62c889fb0fc1 0x10c44483a705b9)))) (q (q (q (w 0x110c28385030212 0x118a16ec0671036 0x19ec33e80a705f2 0x32cc32d8051103e) (w 0xb742b086db1926 0x20641a3868f08f2 0x99c4168605080a 0xb76033881b0a4e)) (q (w 0xf4c3f082091061 0x206c1a3881f06b6 0x7fc3fe446380ce 0x161c6678a9b0162) (w 0x1f820ffc0671036 0x16340f681c70332 0x19ca0e3c46303fe 0x10c44c866f05fe))) (q (q (w 0x71c2838503024a 0x206413a82dd08c6 0x24ec24e8497080a 0x99c4168527083e) (w 0x13aa0e3c4770886 0x71e29381c7080a 0xc344ff82bd1039 0x9441d3832f0c9e)) (q (w 0x2c44188463168e 0x169c2bb8a3b1112 0x140c08481250afa 0x135422484310a12) (w 0x1a3c40c82750972 0x13ac20f80671036 0x20b430281c7080a 0x7b6221852704ce))))) (q (q (q (q (w 0x42409282911111 0x496033881b02c2 0x118c09281f50fc1 0x10bc01981ed05ba) (w 0x1014275841f1276 0x149c22181c71032 0x1724499412584ce 0x181434e89b11966)) (q (w 0x8243f041c7845e 0x23ac22186d903db 0x99c1ac81c71062 0x20a44168819068e) (w 0x19c40d868f024a 0xe9c1d880ca83ff 0x1c8406a881f1112 0x1a8c40e87e10e1a))) (q (q (w 0x14412881ff0cb6 0xa411781c71062 0x20641a388eb06b2 0x19c40d868f105a) (w 0x1460928829026a 0x1aca065c11318dd 0x12aa092c6870a7a 0x199a0e3cbc70e66)) (q (w 0x7fe55386af0c66 0x1bac3b1804f0895 0x35ac1b5843906a2 0x12b417d86450eb2) (w 0x2d5c1e285650d82 0x146c302868f0126 0x9d6351865a8413 0x57e0af81091111)))) (q (q (q (w 0x93a15ec43f0dad 0x240c40d42dd8c0e 0x37440d42ff80ce 0x940a4432f80ce) (w 0x6e2012c4250056 0x6b608781ad0ad6 0x1ce43738c910159 0x2a8c0d986110956)) (q (w 0xdb2056c3471476 0xec44e241b38766 0x1016310861e8373 0x1b644d186090975) (w 0xc942d84449899e 0x1b642be825511ba 0x69a192c525099e 0xfdc1fc82ef0176))) (q (q (w 0x206454d8aa31112 0x19c40d81a7905a 0x21e454d88188897 0x112c1d883b3105a) (w 0xd0223bc0671036 0x28bc64882ff194a 0x1c413b881911d6 0x14441186130892)) (q (w 0xc3c3478e07105a 0x1ff42b987c307ea 0xed44188477063a 0xbfe033881b0896) (w 0xbfc2a785a30ab9 0x1f841fa8477017e 0x14441142ff8896 0x1b642ae87c3169a))))))))) (q (q (q (q (q (q (q (q (w 0x18cc3768751115a 0x20b435986b70d42 0xed441883b10fc2 0xbfc1fe8e070896) (w 0x2062028c0671036 0xfcc36c84bb08c6 0x74422583b51062 0x19c40d82ff07fa)) (q (w 0x1d42224c0510a9e 0x14422485530aa2 0x19c40d8e0705fe 0x16ec36585b280a3) (w 0x11261d3844a85ff 0x14408183251045 0x1f0c36c8b4c864b 0x157419288290a32))) (q (q (w 0x14408188230fc2 0x24544cd81ce864b 0xd0412882a1065a 0x8bc30980710e1a) (w 0x28bc014822314ea 0x19c40d868f11d6 0x14444148449105a 0xc9440c851f0f86)) (q (w 0x1f8402881031046 0x69a028c32f103a 0x206c0288831076a 0x390c256405180ce) (w 0xd645318a670b92 0x1a744d8862f0c66 0x69e1a3868f0207 0x73e41680671036)))) (q (q (q (w 0x20c44ac821f1039 0x153c028881f039e 0x14440f86db03da 0x99c47581cf1062) (w 0x7b6033881b1046 0x1c841e883330ec1 0x1f0c07887e11922 0x29d449e861310ba)) (q (w 0x14440f882d1c0e 0xd6c0f681cf1062 0x206c1a383590446 0x184c335405180ce) (w 0x16042ed4067927a 0x73e0f885b50b76 0x652028c0511031 0xbf4114836f00be))) (q (q (w 0x1d5c0c686e717f6 0x28445ad8d6b086a 0x17e303868f04b6 0x6360ea83c70359) (w 0x1ba20cac6dd0135 0x1aac2e38393035e 0x6b61a4846f0556 0xd2435483bf0729)) (q (w 0x9c42b180ae835f 0x7b60f58218815f 0x299433f823d06b1 0x27fa10cc93f0d62) (w 0xbe4130421f8a46 0x9c617e89b884cf 0x16f430286350b9d 0x13e40da85048557))))) (q (q (q (q (w 0x33c439a84db013a 0x10cc2f082fb0392 0x381c15941b58d16 0xb1431a895b1c92) (w 0x75c0ef8610864b 0xcbe29d85a0865b 0xcce3c7870b0c91 0xc9615584210649)) (q (w 0x166a1c9c5651841 0x9821e3c5450a7e 0x166a10bc21717f6 0x1bb21e8c5430a7a) (w 0x1bb21e3c3c70d3e 0x85c34383d118e6 0x111c52f85e30846 0xc942f08445078e))) (q (q (w 0x18142de82ab0842 0x168a10bc51b0d16 0x77c255432f865e 0x31cc333832f03ae) (w 0x108410b87330e6e 0x16f419285e1088a 0x1a2c302851b0556 0x17ac1168260842f)) (q (w 0xcb4197863513b2 0x111c52f82170e62 0xc942f085e3088a 0x16f4302868b0a36) (w 0xfda10bc2ab0842 0x85c18985bd04e2 0x1bb210bc68b0c0a 0x181457d4261880a)))) (q (q (q (w 0xc9629187d48557 0xf1e4ad82d31091 0xf1a1e8c5230a05 0x5c61d3821702e2) (w 0xfe40b88d031081 0x2e3c11681b482e3 0x145430283fd0636 0x5c41558a171446)) (q (w 0x44437841718b7a 0x10cc41584fb09b2 0x113405e8146842f 0x3f43c240bd80aa) (w 0xaae1c38934845b 0x1dba1e3c47b0955 0x142222c5dd1a86 0xca442744499af2))) (q (q (w 0x2c4431d85288897 0xce402844638c9a 0x11de48480508673 0x11e66a185dd0c21) (w 0x25d4275842b025d 0x11ee5108cf9181e 0x11fe28f855d0fc5 0x148441d850d08f5)) (q (w 0x11ec4ad805088f7 0x11ee23f88450fc6 0x11fe0fd84d10b65 0x1b52242c8cb0dad) (w 0x37441988cf0db2 0x190423f8485106a 0x21142fc85bd0bc2 0x15f428184310aba)))))) (q (q (q (q (q (w 0x140c6de87e30d16 0x20ec28f850d0afa 0x11fe28c88410a42 0x6ac1d7847b1069) (w 0x18bc3198bcf0d66 0x1a7434487ff1362 0x6ae422847f1092 0x1c04336853b17d1)) (q (w 0x1acc26783350c26 0x26c4316862f0c66 0x1a740d5895b00a2 0x147c290883b108a) (w 0x6ae23f88490d12 0x20ec28f82a30fc5 0x11ee0d588370a42 0x11fe333874b0791))) (q (q (w 0x1a84242c5530bd5 0x1adc42486b10afa 0x1444ad8635190a 0x18fc34086028913) (w 0x15cc3e2807f1076 0x11405a86410ffe 0x1b644208a7d0da2 0x1a3c1b082c50afa)) (q (w 0xaba05ac6b90ac2 0x32142f582af8aa6 0x121435b448d98b6 0x211431a8c851c92) (w 0x1b644608536890b 0x212429188350a9e 0x12244ad88e10d6e 0x211424282c50c6a)))) (q (q (q (w 0x14c417f4489906e 0x289426a81d10f8a 0xbfe1d388cb07f2 0x1b6417f80b50da5) (w 0x212441a854f0cfe 0x256c47086b70d62 0x122442088450c6a 0x20ea05ac837090a)) (q (w 0x86a17fc8450c0a 0x2acc69f448583a2 0x1454347867b0cfa 0x6a42d044898866) (w 0x1b7420b41a98ad2 0x2c2248c3870406 0x1a64634449b931e 0x7c24a805c893b))) (q (q (w 0x346200fc2cd059e 0x312c11884ab130e 0x17618b83fd03ae 0x8c4143860b003d) (w 0x312c1fb82f905ea 0x7e02e83171732 0xfdc4ee8a7708d5 0xc5c1fe81d71896)) (q (w 0x3c00b841c80bb 0x133c43f41d78032 0xb3636d85ee8463 0x181c1408a2f1089) (w 0xb3e57489268503 0xbd608280fd0f21 0x20ca235c0dd1069 0x1a2c50d4495803a))))) (q (q (q (q (w 0x131629d87008947 0x136e62f85590f7d 0x2c8a26ec95b0fb1 0xede34e8cd5076e) (w 0x13a634488970d85 0x6843b285ad10e1 0x1154619808b0f3a 0x1f242a48d1b1442)) (q (w 0x1efc27483a7075e 0x26c42a7862d076e 0x1374028869d0d66 0x265c41783fc89bb) (w 0x5561db869d02aa 0x1654458861919cd 0x1a241fb83fd03be 0x165436144e98aa6))) (q (q (w 0x20fa280c68907ea 0x11d40d08871019a 0x34c468d8c330116 0x1f1c3e485491442) (w 0xfe41d383b5075e 0x55402884e90a02 0x26c43df854f0c5a 0x1a7426e8c5b0d66)) (q (w 0x1b642be8a56819b 0x13a653c805089bb 0x35a280c4330945 0xbb443c40d78aa6) (w 0xd3c1d4847c85db 0x133c132889288fb 0x145e2bb85b48a0b 0x184c3d2822314d9)))) (q (q (q (w 0x14ae06687ca8a53 0x1c3229ac3410e19 0x3540e180210b8a 0x96c3008d2306b6) (w 0x14fe3e28537868e 0x150e5fb8b891819 0x14ec04a86bf1191 0x170c33d87030aa2)) (q (w 0xc641e345458926 0x150c178854504fe 0x10c435986b11176 0x19ec2e28113021e) (w 0x284446a891b0bce 0x18043478d6b0386 0x2b1a0e1c53f04b6 0x107c4d285cf0c9e))) (q (q (w 0x14fe04e8bba878f 0x70c09a85371089 0xad424d41c39422 0x14de178853e8937) (w 0x1e2a2a1c9790b41 0x26122a2c2390042 0x44c3f945a78752 0x23c453d85ad8f7e)) (q (w 0x1b7436a857d0b02 0x148c2be85068b87 0x1efa2e3c87d0b8b 0x1b542c0889914f6) (w 0x29122edc7cb0dba 0x14463987790632 0x35ac08985c70b86 0xeec50586410bb6))))))) (q (q (q (q (q (q (w 0x24141de83a715de 0x96c1a7836f0212 0x241c13f80508633 0x7f408986df17ce) (w 0x169c3fd86010aba 0x70c30083190fba 0xe9c12d836f15de 0x9fe347834f120a)) (q (w 0x23b411b82270a69 0x2bbc424831991fa 0x1da2d3c1350a6b 0x58422d80c90066) (w 0x157408085bb09d6 0x80c3f180338a62 0x1b6401940778dba 0xc6403b87e903ee))) (q (q (w 0xd3c1b7810904f6 0x9fc2d38033826a 0x1de347825b1416 0x9fe029815b17a1) (w 0x169e50586db0325 0x11bc355862315d5 0x9fc3088a450e3e 0x8ca13fc3bd069e)) (q (w 0x184414582890e82 0x8ce0ed813b013a 0x169c36a856104fe 0x70c3208d6b0a3e) (w 0xdbc57783bb1416 0xd3c48283bd074e 0x1a3c300825b00ee 0x171e1c689428b4f)))) (q (q (q (w 0x96c34783190f89 0x180411945a78b4e 0x55c130423384b6 0xcbc3bf877d0aa6) (w 0x98608985430b46 0x291402980bf17a1 0x9842c986af0c32 0x147c351823304fe)) (q (w 0x70c2d387dd1ad6 0xdbc57783bb1416 0x1dc1a78905077a 0x14e347860104b6) (w 0x4d4347825b0a69 0x282c0c9423380a6 0x9fe18c884084c3 0x12742de83191089))) (q (q (w 0x9fc09a825b069e 0x1f8a197c13504b6 0x144419743bd8632 0x127634786010a1a) (w 0x4d4347825b0779 0xc3c0fa8ac4877b 0x42416880490516 0xdbc48283a703ea)) (q (w 0x20ea145c25b069e 0x149c13f42d18632 0xa2c168850f065e 0x1a3c300825b077a) (w 0x8cc130849d026a 0x1f12029c07700a6 0xa44361407788f6 0x8ce36f85610afe))))) (q (q (q (q (w 0x98642680131009 0x28aa13fc2df00a1 0x3d2145c25b0a8a 0x17e412742918e2a) (w 0x1a8415984a285a3 0x1d64533825f086a 0x1c3408189cd0682 0x8bc1a385110c66)) (q (w 0x147c1688cb30486 0x27ba159c6750a36 0xacc35b85cf1c92 0x90c2fc85bd1966) (w 0x37ca159c51b05a2 0xbf455141b7836e 0xad402842d185f6 0xb7e1ea8410856b))) (q (q (w 0x230c115823d0969 0x86218cc35911fa 0x8ac07884731222 0xd1c1ac8c5b06b6) (w 0xc661a48318865f 0x141a067c251019d 0x29941b143bd8a46 0x10c410a449d8c6e)) (q (w 0xcdc02844b598ca 0xcd619a8050866f 0x142125c24b00a1 0x18ec028450f8c7a) (w 0xba617480508a6b 0x142170c2e100a1 0x2240284085810a 0x22e04580508113)))) (q (q (q (w 0x142172c2e500a1 0x87402842e385c6 0xcc61988050843b 0x14215cc2b900a1) (w 0xaec0284087810e 0xc9e19380508577 0x14215bc2b700a1 0x20c02840818102)) (q (w 0x151641f80508107 0x1422d3c99100a1 0x292402845db90f6 0x179e54c80508bbf) (w 0x142194c32900a1 0x235c02845eb94b2 0x17ee59380508bdf 0x1422ffc8f100a1))) (q (q (w 0x2084028460f92ca 0x187e48380508c33 0x142161c2c300a1 0x336c02846219912) (w 0x18f658280508c77 0x142324ccc700a1 0x32dc028464f95ce 0x198e6ac80508cbb)) (q (w 0x142332c84f00a1 0x288402844b7896e 0x19ae4a480508cd3 0x14233bcacf00a1) (w 0x344402846819a1e 0x1a9659780508d33 0x15ca031c06300a1 0x32540284573858a)))))) (q (q (q (q (q (w 0x1aae1628e028d4f 0x14235acae900a1 0x57402842cb8596 0x1b16696805082bb) (w 0x142020c04100a1 0x194c02846c98f42 0x194632880508ca7 0x1421f7c3ef00a1)) (q (w 0x60c02846cb9582 0x5d60ba80508307 0x142162c2c50811 0x274c028440995b2) (w 0x1bce61980508dc3 0x14237bcd0b00a1 0x29a402846f993da 0x1c5655880508dff))) (q (q (w 0x142017c02f00a1 0xec02840ff81fe 0x112e22580508077 0x142231c46300a1) (w 0x126c02842cf859e 0x1462e180508937 0x1e7222ac4550de5 0x170e00b800f025e)) (q (w 0x2ec16380a71095 0x232c1fb83f91bb6 0x13543688463074e 0x193437085350cde) (w 0xd1c2448932858f 0x1f942de85f90cea 0x170a244c7ed0fe6 0x2ee435d45c38032)))) (q (q (q (w 0x1cc1fc8147119a 0x128c2f188ad088e 0xa74290863f05ae 0x1b9c3c7870d049e) (w 0x2c7c1a580d91326 0x28bc4aa835f06b2 0x19d42fc8cb30b7a 0x2a2c13385e281b3)) (q (w 0x326405d8c8e85af 0xb5c35dc3f707f2 0x1b9c39f878f0e62 0x17e433a834d1326) (w 0x8e411782430b7a 0x17e42de86ba8de7 0x123c1b146bb8cea 0x16f42e786b70d62))) (q (q (w 0x36c382471f8bf2 0x1c1611182e881b7 0x6fa390c1131475 0x2c20dfc3a11986) (w 0x1b4c2e186550b0a 0x1e22c2cad30da2 0xaec1714079855e 0x215a157c3290a6a)) (q (w 0x45c0d942e38026 0x1d9c69383628367 0xfcc1a384e48e53 0x1d065d087288e73) (w 0x1d262f38d310b85 0x23823a0c1bd0e81 0x23b447e895901ae 0x316c1a4875b8d46))))) (q (q (q (q (w 0x19fc2e686b08ecf 0x364475835b051e 0x146445f86f51192 0x1b7c4428135162a) (w 0x289c1af47698a3e 0x25d420d47698ed2 0x24c4439865d0cd2 0x2a5c06c84eb0856)) (q (w 0x3bc3fd88c90aba 0x143436f88850ed2 0x4d458a851f0dea 0xf1a3b4c519117e) (w 0xff40f68577061e 0x221425d85b109d6 0x3bc3fd82a30aba 0x17e43b484cf0a1a))) (q (q (w 0x146445f86f50b7a 0xf1e09a8b150a3e 0x22141af8cb30de5 0x23ac1ad87fb0546) (w 0x146445f86f51192 0xf1c09a8b150a3e 0x281427543c79192 0x1aec442476b81de)) (q (w 0x1cfc398832b05ae 0x14d419a81130f2a 0x205c23986eb0dce 0x8fc0de8149028e) (w 0x185c11c822f0486 0x12420f89a512aa 0x17e42de846508ba 0x133c1e38675008a)))) (q (q (q (w 0xcae45f88c90a5e 0x2be4143862d1af9 0x9bc40b86070472 0x17d4128872110be) (w 0xa1e46484cf06d2 0x2694233876b16e5 0x133c1e3832b050e 0x21ca143c8bf0a5e)) (q (w 0x22141b883f91b86 0xa1c46487fb0546 0x184c1858816850f 0xe2a185c4430bee) (w 0xd84338829f0dbe 0x17940e4864104a2 0x1d5c39884350bc2 0x8fc40b86e7066a))) (q (q (w 0x88c11c822f0486 0x17e42de81bd049e 0xc2c14384ed0dea 0x4d422184cf1192) (w 0x107c3b542878cea 0x2dc22781490617 0xfe41788321017e 0x8fc11c860507fa)) (q (w 0xc860de8c910e7e 0x143c5038aaf1a0d 0xcae29186730a6a 0x7c4281804309c5) (w 0x148c2ab85770b6a 0x18a417044658dbe 0x119468385350376 0x221436f832b0996)))))))) (q (q (q (q (q (q (w 0x8fc40b83350642 0x228c1e382230472 0xd7a0ddc523050e 0x217a185cc930616) (w 0x173a195c8eb05b2 0x1dac20f893b143a 0x221416d85bd0656 0xc840dd8817066a)) (q (w 0xc2c1118239047e 0x228c30283c70a46 0x7f40d041bb850e 0x2e3402a88788617) (w 0xc8617889fd0292 0x170c15a808b0cd5 0x179c69881eb03da 0x15741b888730cba))) (q (q (w 0x4d419080ef0ff6 0x176440b4321874e 0x2fb450b885f02e2 0xf1c1fe83f90642) (w 0xa1c0dd843d1146 0x21cc1d38afc8377 0x15740fe802f0c3e 0x221436f82d30ff6)) (q (w 0x232414388a30376 0x256406b88ec8377 0x35e1a488e10d46 0x31cc532849d0ec1) (w 0x299413b42198432 0x1d04464427798e6 0x2d4a0ddc8490376 0x17e303805f04b6)))) (q (q (q (w 0xa1e19f83811471 0x197433486c50459 0x1fec1b888731952 0x6ec0e88849140a) (w 0x23b4439422d9192 0x32a4394802f1922 0x7744428849037a 0x23240dd822d0ff6)) (q (w 0x376c633805e8377 0xe3416f883510de 0x1b6c1b0827b026a 0x8b602983390376) (w 0x19c456180b309ad 0x9e45da82f30a7e 0x9ec221805917ee 0x70c116864104b6))) (q (q (w 0x6ec36d83f30a3e 0x74430f422d8672 0x2cb2179c3a717a2 0x26543a282cb0a1e) (w 0x2894059889b116e 0xd3c28f868f0e1e 0x1b6c00882cd10ca 0x8ec3f68375008e)) (q (w 0xb2e16686db113e 0xfcc179815b0a6d 0xe9c36a8561176a 0x29f2179c0470db6) (w 0xe3443443218db6 0xcae36d833904f6 0x8ec3f3834f0e1d 0xf74059832b0fee))))) (q (q (q (q (w 0x1641798321116e 0x1a3c1b081350596 0x11c36d80110a3e 0x14fa165c2cd19c6) (w 0x1f9c56d8b9f0776 0xbce34780b30fda 0xeec190c15b0a7d 0x1fb43f38adb173e)) (q (w 0xbcc45b86d50ac2 0x441f9851f0d1e 0x171c16680470db6 0x1b6c19c822d0596) (w 0xd8413d81bb026a 0x1a7c41c8358845b 0xb2e359899d0d6e 0xafc2b28d431049))) (q (q (w 0xbce55585ee859b 0xde172803705c1 0x11e2195c5271509 0x147c25986ed1122) (w 0xdd625689930cea 0x1e4c056825d0c8d 0x177404e86e7104a 0x15941c982fd08f2)) (q (w 0x147c2598375057e 0xbbc29f40ad8cea 0xbf625f80e715b6 0xdd6109883d0dc5) (w 0x1fc21e3c38106f1 0x1b7c11844738af2 0x127619a88b88463 0x12fe3fd86d90061)))) (q (q (q (w 0x127e23082b5093d 0x1c40c2812111b5 0x11cc52b41218582 0x23e62d808e830b) (w 0x14ec3c986470d7d 0x298c1dc88b1013a 0x27634e8689076e 0x11ce35483af1625)) (q (w 0x5ba26bc53b0d7d 0x222c3f1453788e6 0x324413183408a7f 0x135c25445c78e66) (w 0xedc4d88a630c8e 0x1d0425f86750d3a 0x1e3c121822f1966 0xe143df81bd1922))) (q (q (w 0x88c16d8335053e 0x1ca225fc7df04de 0xec411781670b8e 0x29c3fd87f7074e) (w 0x23ac29f8675152a 0x1fea26bc7e30fd2 0x12fc40687e71c5e 0x1f7c3fb84d70fca)) (q (w 0x12fe3f487e30a7e 0x2cfc5dc831512d9 0x176422381110fbe 0x1fcc21e84f509ee) (w 0x14ec27585210a46 0x34243b1841f0e1a 0x93c64984430cb6 0x1a0c33f8cb30cea)))))) (q (q (q (q (w 0x1f941a6834b0d0a 0x153c1af80ef145e 0x7ba223c359133a 0x1fcc32086bf17e6) (w 0x9bc32b87fb013e 0x18143ef87ed101a 0x124c22385f70c0e 0x19fc4ce87e50d62)) (q (w 0x1fdc6598359145e 0x1fa43f18675097e 0x1f8c65487f683df 0x12aa0f7c1ef088f) (w 0x78e0f184bf9be2 0x356c380848b1ac5 0x1b2c04282e88917 0x6040bd80b10c1e))) (q (q (w 0x5ee1cf83a1056a 0x2420c0c00501e9 0x8dc1138b7b16fe 0x145427c422791da) (w 0x8de34587ed1b5a 0x1b0455a853b1459 0x34da26bc9b10d3a 0x8e414784f5914a)) (q (w 0x1c2c1db86b10b9a 0xd34648873f0d76 0xd6c659867f0de6 0x1fdc3f488eb06be) (w 0x1fc11b44f983de 0x13e43df81190146 0x7241d383b90862 0x1d8438b87310d76)))) (q (q (w 0x324437386f30e7e 0xd3444682390486 0x1f9433f86850696 0x23ac1ad835f1966) (w 0x7bc2de85f90d16 0x3bc051c7e90fee 0x13ac29187f28233 0x2554127841f0c06)) (w 0x14ec29e868706ae 0x1a2c35086b30a9e 0x1fdc0f785bd0bf2 0x4f98146))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,9445732883617782431840),(4,106115154387097),(7,128657491853445),(8,1153061708312879291),(9,100616656592982),(11,128657491853459),(12,128657491853475),(13,269902968419188923580549472274),(14,824251650809536564),(15,3578961113415510466569),(16,468396903785209861),(18,97926238358055094761816089),(19,1787947745307435021),(23,9371815286987409047596),(24,1153061704890245222),(25,5172393294250051026227196533743654),(26,7379521881134630494280),(27,1062946280492277804),(28,36876591371252581406228503),(29,55617339998826774261727276),(32,77378373754332714565304364),(33,13423403111),(34,14362927207),(35,17114718310),(40,5172603766727557042871191980048407),(41,56628808704041),(43,572010484828979255),(45,7416419872882147139732),(46,38084742278974234580852777),(47,31133566484728744641896473),(49,59243600827226212229226540),(51,77380034168475377247715372),(57,16322454126856882780053508),(58,4056937535863762914958918949142660),(59,10201276468),(60,3911146642272665657389),(61,140750441865369),(63,905332388095271008),(64,79724056453164),(65,86321394720812),(66,112709673787436),(67,86321126219820),(68,112709405286444),(69,112710479093804),(70,127556637737062),(71,32040113230447281678131230),(72,160948225071494450633163087876),(73,69825498636343),(74,140202162569312),(75,14610042008051426533401),(76,9445732883617312669792),(77,9445881501855260352608),(78,38387305941917050518102032),(79,130857454321766),(81,105563585683476),(82,455617247499204227614418591817),(83,35738289102901),(84,1071984267951915110),(86,95043827597866265205142410061897157710224954306478084),(87,1071974371340607590),(88,11678236816),(90,105556807680045),(92,130855172620390),(94,31435318265738588806365201),(97,53330676506655),(101,292184982579589072035701514265),(102,83571407069208),(103,8560230603689764724775),(107,3579073706705266483221),(108,4649043432866125881380),(109,1801489334743490581),(110,4362559543),(111,819750800901554279),(114,100067035111527),(115,328785315336847385),(116,122608030015637),(118,140202095198310),(124,162185079373900),(127,7416419872882415575084),(129,572022030640521266),(138,4353854988144777551891),(140,105563586469941),(141,25993897604278162729115652),(142,102815008759955),(144,65289927264458114644082790),(146,549504032302653490),(151,729663412841750553),(152,869295894964732000),(153,117659959255191),(156,869299193029853280),(158,3283813213184631152665),(159,17281708413190526589696146536373886992),(165,905316444572622988),(166,119311441649767),(167,4095654622002202001424),(169,887299843549888613),(170,69825498456109),(171,14647120164125271072791),(172,29319144566479895058849804),(173,436900846807425041),(174,9445602263284059471916),(175,455610297135174820400791478325),(178,9371927892374208692321),(179,140200484061280),(183,571992890763812888),(184,31133566426178101128306720),(186,628939432649880350512083091500),(189,71333633962277180995166252),(191,8633995063635062522011),(192,1243012740218527748),(193,119859318120492),(194,77380661348768332513067104),(196,8052366703741283899272020667547652),(198,572010482681241625),(199,12953501750),(201,12885426217),(202,1148536115969925216),(210,549474892626935839),(211,69825766809653),(212,3579064714900986650655),(213,48932629938201),(214,32340942629207549694590980),(215,571989591960494106),(216,9445881501854723326096),(217,4353823450300854714399),(218,1159778962943591845840776774877580736732463108),(219,52230493741087),(220,4353931536691911606319),(221,17046683673),(222,3556974611),(223,631414104577498344615937507431),(225,60480052191273),(226,968384433085505638),(227,30829305676288553679716361),(228,5963320608758734235036160794886178),(231,633902377252655413823825887328),(235,128657491853511),(240,468429890140839960),(241,29016175232813237490925584),(242,237711086272214958134509355028),(245,88521357631584),(246,95668317429856),(247,12886179942),(248,106114550341728),(251,88521223381088),(253,88521223315552),(254,106113677893728),(255,1837535724955205722),(256,88520954880096),(257,106113677860960),(258,106113677795424),(259,20937125966416439450017518172783321113),(260,172883715272957970601425144729415633281040),(261,55528894308376),(266,574464024742419781414476505113),(267,160630891546948053393114602613965475487760),(268,3579073703406194540548),(269,8117540284311662231647),(270,71335257271255916770066476),(271,7932671973725412220983),(272,1153027620230922398),(274,35738087776309),(275,292766414929207321),(278,58335319812791835864408089),(280,990902431893364832),(281,552186244405247747142592675936),(283,7379400247656378417174),(291,722987208117533012649501327394),(292,160630393045894718059925143045566850285572),(293,92919806599212),(295,468429891416006692),(298,140203504885856),(304,7084238822330750910504),(306,15638012006),(307,10846969271807239315490),(308,443777057987330707907093976387748037460002),(310,96218610196582),(311,100616656707686),(312,4353900032388126728239),(313,100617059360870),(314,454916893577797685),(315,1967611628043663492554611235110916),(316,128106527785063),(319,792727003912568876),(320,57728051781671),(321,1648378493828644910),(322,2324505951910792298504),(323,58337423065901253399879700),(325,257522661737780766182893494296),(327,255046176753560325601213349913),(328,1841985443143499780),(329,55529901039657),(330,990899680429899872),(331,7449616431),(332,9408776336827094974560),(334,1648386740300103745),(337,110513871888480),(341,1153061705292783769),(343,8670811977944365367340),(344,468429892825489444),(345,31133566534277686391906325),(346,102816082649132),(347,129204361715756),(348,102815814148140),(349,129205167022124),(350,1148547112495464550),(351,572022030372397118),(352,128106594902118),(353,56221544649710708374732844),(354,140200686084141),(355,633902377805517229303640981544),(356,85770430505015),(357,414380648842043433),(358,21103969179240354066210741961038741520),(359,869297543225516076),(360,61026586763311),(361,55530236583981),(362,31435797989174198067961892),(363,4081436564332337578954449468059242113125384226),(364,106115154387040),(365,15637749862),(366,454903148340125732),(367,9445881489759692849328),(368,1062946280492531756),(369,963863239258193974),(370,1062946280492335148),(371,11275149364),(372,1062946280089681964),(374,1807979101249324957712),(377,7121285486197787639852),(378,89070979162212),(382,1967594299905833852116760302698521),(383,13422633012),(384,7010605022307299950695),(387,391847256133115929),(388,35667149065308140458106903),(389,8117436673481881256032),(392,9445732883614561083488),(396,32439150157849),(400,240188780625039931406190739486),(401,9445804952208547586144),(402,977364688466264088),(403,106114751782956),(404,11879563308),(405,64985408079997100309798965),(406,1765464384605634593),(407,436879403981840409),(408,106114751733804),(409,119687751796449950673780752),(410,11879653420),(411,106114751537196),(412,12953460780),(413,3800484182882397790244),(416,531454995149791251),(418,824254399589310608),(433,26576117836),(436,16040943718),(440,55531780137013),(441,38385571736292293943328789),(442,245139331413549903166629363716),(446,9408740301982292295776),(457,572022031244861531),(460,314467599763850286837285593114),(462,7121285481251126616208),(469,292766414929240089),(470,3911146628528636125200),(475,8523358255),(477,531457195314110505),(478,122060220317792),(481,572022030372134943),(483,869299193969451158),(488,122060220711008),(489,69823350890549),(502,1153061704621613152),(503,70124191552760394246045740),(504,7084410011900531949695),(509,3984965150914137309189),(513,1157531219388579990),(514,531485786106380338),(516,9445881513397984215084),(525,108312768168068),(526,109412279795844),(531,1044953324540182630),(535,112163609419908),(538,179226167279687),(539,179227241021511),(540,179227241136199),(541,118210990497894),(542,14362935495),(543,140203773485158),(544,140203772993638),(546,172883715516359265245601222197226005659678),(547,1277997),(548,1153049061714173996),(549,8043546120443598569516),(553,10872856628),(554,8117409651884117090348),(556,3579091737044815364113),(560,16040452198),(561,9445881512849167876140),(562,8080642288168784437344),(564,9445723876418326364256),(565,102258943909940),(566,4685909892270431543313),(568,222658218901580),(569,571992890763812889),(570,112710814679172),(571,9445602261634724921388),(572,7951019038278024659525579240570910),(573,5973114905),(574,35738087776296),(575,2150158270166100473065945606504478),(576,129203489095812),(578,8117540284307367256097),(580,35560905819824556252278688831460778018),(581,2393586807954839114369714738503750),(582,53330676473901),(584,77076142299425759340732512),(586,761192454027657268),(589,4503165405749190852740136146436140),(590,9445795925763610640428),(591,57430876306708206197719084),(593,60480052568134),(595,69823350923296),(596,2211045117288815011800500217724932),(597,217706389553168),(598,217710416576588),(599,213858098855952),(600,9445723876418057928800),(601,38387896309796549945917471),(602,574442565386721367666364702745),(603,574470677118281418454619693100),(605,1153042464376094816),(606,179777265418316),(607,1955562062137096609808),(608,105015038714000),(609,3542139695506580029456),(610,477434343435509836),(613,14027432032),(615,14027399264),(616,114912455172192),(618,14026940512),(619,4686004474460078850092),(621,1053963822531018776),(622,140202161782880),(624,55530169475113),(625,11745435750),(626,12214337590),(628,1153052360249057324),(632,3505286743604634804247),(633,1807979099599990407184),(634,119686903061564527401402385),(636,7084252367216641269813),(638,122610110759111),(639,67405547480326508163293320),(640,495452590638293065),(642,905329638778912864),(647,15906480172),(649,1071984266945257574),(651,77379370009135779463561312),(654,3837359656632313913361),(657,14564384864),(660,633902376551498977443769884773),(661,105563317854232),(663,14564270176),(664,14563876960),(666,15906725932),(667,69823350923317),(673,866596112242148767599620784158),(674,842273746169495596),(676,684629060869259288),(683,14832853088),(685,14832738400),(686,14832345184),(689,1071967224515027046),(696,21103969179243074555277377280701726750),(697,9408659225637147746329),(698,12913288357382577635358),(699,122610245099616),(700,140202699612256),(701,122610244640864),(702,140202699579488),(703,122609976205408),(704,140202699120736),(706,77380661213652646842466369),(708,1144036915530088545),(709,360328107062009881),(710,1144036915529629793),(711,1144036915530088606),(712,141304291393633),(715,572010482547138585),(716,106115422830736),(722,122610110832736),(723,102816619552812),(724,122609573568608),(725,141302210764896),(726,963856092365250583),(727,141301808111712),(728,9445732885817342951520),(729,8191345279406278180960),(730,9445732885817342558304),(731,9445732885816805687392),(732,120959769190533),(733,9445723876418527690848),(737,1053962173263577153),(738,140202162176096),(746,8117540229332121067556),(748,108863933456486),(749,842273746169471020),(750,436900847076179985),(751,8117274541696272703532),(755,129205368479788),(756,7969961824275611672678),(757,6899875010021461950508),(758,869295343665283174),(759,7121285486198257819692),(760,70124449807177977076711526),(761,31435797948640151952490501),(762,129208186880102),(765,842273746974957612),(766,905329639316308121),(767,106114751643692),(772,95668317397088),(774,129207046316134),(775,8043699254927503286316),(776,215507366297616),(778,7121271975400449507472),(780,65893984305373307787018284),(781,4353922552585622577225),(783,1153027620230922284),(784,923330843350638636),(786,633892101309401717029830402217),(797,8560118005451132543020),(798,6789163018731337588780),(799,4353927053985891147849),(803,1648378493627318318),(804,4219248810406530738278445800792108),(805,574469468155680882576013049958),(807,104466155331628),(808,842266049990410284),(809,129205166456876),(812,140201020956774),(813,549494686386561077),(814,628940037776854930082711453740),(815,83017289097254),(816,224853215133712),(817,53199008586589874149933100),(818,8043573143141545508908),(819,224307486343244),(820,102815277228076),(826,974901),(827,8707655929244595298348),(832,129205166882860),(840,31132127499067310207008772),(841,4685909892270431715350),(844,995398332523372588),(850,6899870506421901688876),(851,55617339971801877559967788),(853,12483002413),(858,106115422871596),(861,91882162774890302098808869),(866,990879889488912428),(867,3837319124235667931153),(868,9445804952204318916652),(869,97318121750572),(876,17249067104),(878,141304358510688),(879,17248559200),(880,9408911431616407543852),(881,30224768984008544149979140),(882,213862125879372),(883,216056316706820),(884,3320567072149536391172),(885,218255339962372),(886,216061149134924),(887,220459195646028),(888,3911115109377417396240),(889,2555846084482005364178889004703781),(890,118210989703264),(891,7416352312289861345324),(892,9445795929614049419308),(893,3252489),(895,77378373740823016268103724),(896,477434343301267532),(897,4021867644610805334060),(898,1062946278478282789),(899,1765480877145907216),(900,3219733),(901,1783495275789672464),(902,153135582879563780),(904,3252501),(906,9445804952206936621100),(908,3252503),(910,837739354041778208),(911,217710550900837),(913,1825605049955148860989759367036944),(914,3350811),(915,1787958191875989522),(916,26575937633),(917,26295833830209098598187012),(918,3219749),(919,3350821),(921,3252519),(923,3350823),(924,106115086327859),(926,29318849486141356111101968),(928,55531847196697),(929,3350833),(932,61662227405353549721772076),(933,3350847),(934,38083524784860919274651664),(936,32040113293503725050454064),(937,3252549),(938,16019964363487499526471684),(940,3252551),(941,3579073706705266556969),(942,16624242828372074685399044),(943,4095654622005155168302),(946,118761014403205),(947,53330273804329),(948,9482770437467267309593),(952,900808995714924616),(961,756693807639068712),(962,1144003375592931454),(968,89070240825444),(971,89070912028804),(974,729666712316706840),(975,89070240825396),(977,864780198695960640),(979,3579064697305511960596),(981,828762947690086502),(982,842273747377504358),(983,855785096552456294),(984,1071984266005733478),(985,453137137139603599034868752457),(986,855784545856962662),(990,140199075299430),(998,12550676639),(1000,4685927911613991731216),(1003,140202632290479),(1005,69825297080375),(1013,819744202422255670),(1015,572010483352559669),(1016,128657491853468),(1018,69826370822199),(1020,454892702778204165),(1032,436889297707253777),(1034,140202632290494),(1042,19345137664825822487494672),(1043,106115691405456),(1045,3800452665933491224649),(1047,1842025578270933025),(1054,3726688208735562776580),(1066,102815142985872),(1068,572022027821924399),(1073,837758600931737658),(1082,3542067630215893598232),(1084,1807988108998335512592),(1091,986391133604241540),(1092,34088551882774),(1094,92369446150181),(1095,455616946485482163241080733832),(1096,172883715516359266454637735780497504747524),(1098,62870636635070970534658181),(1099,3542202739855123136536),(1100,12953460894),(1102,633895425929192633554361434208),(1106,1783461189653897241),(1107,1153061708313059424),(1108,579426064126848921316006887557),(1111,855784545856987280),(1112,38387305887873854989656080),(1113,55528894341161),(1114,257522056869060610790890029060),(1115,140200686117008),(1118,314472435467128747553007640597),(1120,9445732885817342435424),(1122,122060220735590),(1126,396351403905458184),(1129,106115691372688),(1132,1153061704890040464),(1133,70125667436400930001584260),(1134,1153043564894724192),(1135,69825431552045),(1136,884795),(1137,9445602257235738861721),(1140,3911115109376611991556),(1141,3691421716),(1142,3959857188),(1145,468429893160771625),(1146,486445391383207977),(1148,3579064702804546494484),(1149,53330676531225),(1150,3959857172),(1151,55528894382121),(1154,463904850171019305),(1157,140200283398314),(1158,716157013416116371),(1159,55528894382125),(1161,29140413947945),(1162,11879653534),(1164,1941725),(1167,1144003374653358099),(1168,117661167190105),(1170,999920078253711519),(1172,831925026319285446649355436048),(1173,100065961246871),(1174,698125016612954162),(1181,13423386765),(1182,97318120980524),(1184,106114751733918),(1191,30240126828564),(1194,56631627382820),(1196,753723),(1197,8523653165),(1198,534855083523274103454310801556),(1201,572022031244599351),(1203,12550619199),(1204,7416419880579332604062),(1205,8560118009301034098824),(1206,16020075098002834229239824),(1207,6778748973),(1209,140200283332778),(1213,2576140874392781290742434960359449),(1215,108312969625746),(1216,486445391383273517),(1217,35736275525641),(1220,869299194036560032),(1222,1153027618821636249),(1225,218256615301124),(1226,1153061708313092311),(1228,102816619421853),(1230,753715),(1231,257520848017082000808675057681),(1232,69822948237334),(1233,9445881511201578803369),(1234,128657491828933),(1236,571991241496346666),(1237,584377823914875376269286883422),(1239,10846928735012479344649),(1240,1040492),(1241,986394433817075869),(1242,25993897523213369436422148),(1243,59380540940324),(1246,1153061706769375376),(1247,571992890763812890),(1248,257520544789345295033002434584),(1250,4353931535042644164655),(1251,761200156850913382),(1252,66196658585723574263423029),(1253,572009935610241069),(1254,217710416633932),(1255,574459795568361208039364018278),(1256,106115422937242),(1258,572004985391734809),(1259,884835),(1260,59380608049188),(1262,32439150157865),(1263,486445941139406884),(1264,328785314464317460),(1265,119859250946199),(1267,3911115109379162546180),(1268,6161744002556537618502),(1272,10805059632),(1274,90713266470932),(1276,1153061707037991102),(1278,3246955742287815188500),(1280,1153027620230799456),(1288,495452590638030889),(1289,855784545856987238),(1290,55529297059881),(1291,35737148137504),(1292,9999654962),(1297,463926292795432998),(1298,391847256133091353),(1300,105014568083509),(1302,4095668131704727093292),(1303,3691421732),(1304,106115422699664),(1306,842273746169569427),(1307,121503283060772),(1309,30240126844950),(1311,9445800448059164459184),(1315,65288783422205408773849233),(1317,118210990096486),(1318,69826907979838),(1320,6174449684),(1321,905329640255856742),(1322,1071965574308085862),(1325,968375087236587668),(1326,16624242828368776486100996),(1328,9445602264933259878560),(1329,1040476),(1330,1787958192144269316),(1331,14647264293610085326885),(1333,50581092016169),(1335,7416383839136856023180),(1337,1153061706769350752),(1339,30240126902313),(1342,140754602672230),(1343,92362533871653),(1345,7121303500597303394344),(1346,65289926931165897587875893),(1347,69826908110910),(1348,995415928669397190),(1349,1648386740300103743),(1353,860279345967980594),(1355,56631627259949),(1357,55529028624425),(1360,1153027619291398207),(1361,34088551882790),(1362,7896044202903877705786),(1363,7181475932),(1364,4685873850826881409049),(1370,8523595838),(1371,10268876852),(1372,8154447287659701805158),(1373,42540468463932275369824750559830622249),(1375,7416419876731041906841),(1377,1153052362061488304),(1380,38387305910397901178519568),(1381,539807145985594446414204797064),(1382,77378373718300619548393624),(1384,756688303839027224),(1385,140754603040958),(1386,57430765657765662059315344),(1389,328789163828871193),(1392,9445602264933259804825),(1393,118761685827679),(1394,1004372544080232510),(1398,104466155282579),(1399,69822948237350),(1403,8523710556),(1404,486445941139087396),(1408,57731557906280920406761476),(1409,140200686084266),(1411,9445881498006969508009),(1412,9445602261634725052560),(1413,4353823444802960932889),(1414,218256615219225),(1419,900819991233503286),(1420,999917878961954963),(1421,1783478783115190313),(1425,69825834000446),(1426,990910678767476869),(1430,1053962173263970376),(1432,129204898570342),(1433,7969898771131109802080),(1438,1783474932475453458),(1440,11275640979),(1441,1053962173263855674),(1442,35738289020969),(1444,32038231518424479794610180),(1445,7010555477762724143206),(1447,1053962173263904832),(1448,128657491853364),(1449,3837377653436489867269),(1453,463926291654434857),(1454,3763460089245669244944),(1455,38387305919409498815537198),(1457,5354813653491273922465216791248900),(1458,7896035226495579521173),(1461,486445391383273513),(1466,1053962173263708200),(1468,572024230804463647),(1469,35738087710761),(1471,35738087579673),(1476,468400752277372933),(1477,3246919713490326421521),(1479,56631627194404),(1481,680091924392255496),(1483,12214788148),(1484,53330676416537),(1485,1153027620230922289),(1487,531457195313979417),(1488,1787984580960264210),(1490,35737819144217),(1492,3837377657284981891077),(1494,531458844850053142),(1499,141295700705376),(1500,35736879570961),(1502,4686022466316049661978),(1504,572022030170857531),(1505,69825297129531),(1506,5638727773255976118991888419274760),(1510,65288783422205408773832849),(1511,69823350825001),(1514,104465954168871),(1517,4095654622005155168305),(1518,572022030103961662),(1524,1076430138118160478),(1526,55529028624429),(1529,572024230268117079),(1530,572024229194113079),(1538,38387305919409498479984711),(1541,8707854107422362206348),(1544,69825498456095),(1545,53330676473887),(1547,31435318297265438351237145),(1553,33249297426088779860983830),(1556,102258474033189),(1559,486445941139406916),(1560,1810554),(1573,53330676359185),(1574,968374536876777616),(1576,3914960668636651497293875316981847),(1577,292768064330965033),(1581,794715),(1583,1053962173263577112),(1586,3247018808627530489881),(1593,876589),(1601,122060220735686),(1602,35737819275309),(1608,1787984580960362514),(1609,468429891147571236),(1611,7379553414028603498597),(1612,4353900032388126613551),(1620,6778429485),(1622,7416419880578258722952),(1624,57181383073837),(1625,876645),(1626,454892702174224403),(1633,117658147291287),(1637,32439150157850),(1639,17114341551),(1642,572024229798092847),(1643,292185285143085369019565654038),(1646,8560118009301034123397),(1649,13422633001),(1651,69826908110942),(1655,8117409651884117090444),(1656,16322195845417702990692356),(1657,3579082729848782200849),(1661,842274297670394025),(1663,869297544769233062),(1664,13422633063),(1668,3837377684774920298501),(1680,986391133268639884),(1681,463901001746030614),(1683,6778789965),(1684,56631627194409),(1685,1144014367621652543),(1687,688321261383786147337877004296),(1688,120409275457693),(1697,572024230804963375),(1698,7969822190145161535621),(1699,314473646569893875051563532364),(1701,55528894341140),(1704,69825498636350),(1706,54168251868404479359304285120224337928),(1710,54429986775078),(1711,1148520721598955670),(1717,531454995149824019),(1721,990910678700294285),(1723,905319193217540233),(1727,57181383196717),(1729,91813382119446),(1735,128657491853412),(1740,65289410679057909309145233),(1745,119307279974452),(1750,900805694293991495),(1756,9445804936813304217769),(1759,4353827965996116385811),(1767,7084405508850257690774),(1773,102266795630643),(1779,140203572158634),(1781,3984965149814424313933),(1784,218256615251993),(1788,3431247536591793700868),(1791,6778478637),(1796,57181383008297),(1797,6778363945),(1805,55529297059864),(1811,486444289992597540),(1815,69825834000443),(1816,9445804950007443751057),(1818,15905841244),(1819,574459795051730762488013561893),(1821,67401968339036117913903126),(1825,4501537032623471943730),(1827,62870636617056572025176197),(1828,7248552027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2287146 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29cc24e83610911 0x1b6411783a705ae 0x1fec06c87df0d76 0xb2c39b87430f1a) (w 0x1c0433386ed14c6 0x17e4345862d0c66 0x1fa465981ef0b7a 0x1f8c08c84f90fee)) (q (w 0x122624787008597 0x13e416585cf0d6e 0x4640f785bd0bf2 0xb2e3fb87e31966) (w 0x110c29382370fe5 0x279c33e80d509d6 0x173c3588c91083e 0x16f42fc85d107f6))) (q (q (w 0x1fdc65980a303de 0x13e6533824e846f 0x153c11b86ad0cb6 0x316c39481ef0bf2) (w 0x1fdc3a087bf1a4e 0x168c05f873c846f 0xb5c41787510566 0x8e411786bb04e2)) (q (w 0x8dc531899d06b2 0x199c37687430f1a 0x1ca462d8d270e66 0x4640518cb30596) (w 0x17e434587e90fc6 0x28e3fb81ef0b7a 0x46605186350fed 0x1fdc0f789810fc5)))) (q (q (q (w 0x1fea051c1190146 0x28c1d383d5149a 0x7be2918b188233 0x26e04a809b0085) (w 0x160436a8d29008d 0xce419f88990fbe 0x28c1ed86db0fee 0x1b6c0f88414846f)) (q (w 0x333c051823707b6 0x2a4c07642378146 0x1a3c694816709ba 0x3b63fb82370fca) (w 0x241428785350309 0x28c36d83a71576 0x61607682370fca 0x1904019805106dd))) (q (q (w 0x6140b381c304b6 0x28c1f9834f01da 0xce11b87e50d1e 0x34a40f882b51605) (w 0x1fdc1ea8167082a 0x1f9a028c0a30db6 0x1b52019c0510066 0x34a445b8581008e)) (q (w 0xcc19c83431132 0xce05186db0fee 0x1fcc6d6852f0131 0x190402384a30136) (w 0x1fdc3eb86d503e2 0x73a028c0a30db6 0x14bc2678b070c4a 0x36b41be40998db6))))) (q (q (q (q (w 0x16b428c84fb0132 0x15842bc857d0fe6 0x1a3c24887bf00a2 0x1f7c19f82370fca) (w 0x291a028c0a30066 0x16b204cc531070e 0xdb408480990b8a 0x22dc3f381f1069e)) (q (w 0x1441d383d507ba 0x1f9434780330fbe 0x1ef2019c0a3046e 0x141c28585250086) (w 0x1a4468487e280a3 0x1fb43028a550b7a 0x9443fb852509fa 0x38c204cc68f06d6))) (q (q (w 0x17d43f8409b8c26 0x28c19f82db1586 0x149c04c87be81db 0x26c07680430a12) (w 0x94402885830d9a 0x1f941a7868f06d6 0x22dc1ed87e70166 0xcfc36d83a707aa)) (q (w 0x9d43f140518146 0x28c00887e70133 0x2643fb409b8fee 0x1f8a0c2c0330133) (w 0xd941b386910ff2 0x6143f38d5f0fca 0x178c05882510166 0x1efc04d86410caa)))) (q (q (q (w 0x1fb402185090a4e 0x1b6c08485870066 0x16f42fc868b0146 0x1bc058409b8fee) (w 0x269426389a308ce 0x2b0a0e7c6130a4a 0x73c04d804705b6 0xcfc2c185870fe2)) (q (w 0x1b6c084805115a6 0x534023409b8146 0x26c36a85070a16 0x28c36d810900a2) (w 0x26e40a80a280a3 0xf6c3f38bad0fc9 0x53605183a707aa 0xba211bc2c50145))) (q (q (w 0x143c22480850536 0x6143f3823705be 0x26c2c189bd0fe2 0x1b6c345814d15a6) (w 0x26e02880a3067e 0x29f43f2868f0299 0x11c4ca80ed04de 0x3b602880a30db6)) (q (w 0x73c05580a10361 0x1fb456989f90fe2 0x3b4345809b029a 0x14605186db00a2) (w 0x149422f80c70c3d 0x107c33982791a52 0x22345b589550c5a 0x13341a180510fbe)))))) (q (q (q (q (q (w 0x2b4c4fc87f1137a 0x1b4432084a30862 0x1fdc05186db14fa 0x2643f6409b8fc6) (w 0x53448281091496 0x1f9c3f2868f069e 0x26c1d383d507b6 0xcc05180510fbe)) (q (w 0x28c36d801080a3 0x1ac453387288023 0x1f9c04cc8ed0d46 0xcc3fb80110137) (w 0x3c437540118fc6 0xf2c0ed87470286 0x14a405881a30e9a 0x1efc2d68a250ff2))) (q (q (w 0x9743ef833f0bfa 0xfcc1a38a1104be 0x144405186db0d72 0x128c6d686550066) (w 0x1a342de85e304a2 0x17e432080510fe6 0x1f8c3fb8011008e 0xe0c1c081be8157)) (q (w 0xf5405587e519fe 0x178c12880a30722 0x1443f9868d0b7a 0x4402385f90c82) (w 0xcc3f1809b0fee 0xd2408140118fee 0x1fec3f180338d12 0x1fda028c7f70022)))) (q (q (q (w 0xe9c36082d10fa2 0x1a2408c81b70d3a 0xf3c3f280110ff6 0x1f9c05188270166) (w 0x814188409b80a2 0x1fcc04d86df0a46 0x4643f285610592 0x1a2405183cf104e)) (q (w 0x443fd80510fce 0x1ce407583c68137 0x88c12583590f2e 0x26c32783a10146) (w 0x1443f384470fc6 0x2240bf80b08157 0xba40bd87970102 0x28c35a83390156))) (q (q (w 0xe7c15d864f0742 0x1f9c22387e30136 0x1a74358862d00a2 0x187a044c0110ff6) (w 0x31e36f80ab83e2 0x196c3ef888d05b9 0x1fec34e87f70112 0x1f8c04d80c70022)) (q (w 0x1443f384470d6a 0x11c33840118146 0x1462fb85f909aa 0x11a044c3870ffd) (w 0x6ec3ee409b8bf2 0x3b60fe80108147 0x46629785050961 0x4d4424820b1191))))) (q (q (q (q (w 0x1ac1a2414d8146 0x5ee304816902c6 0x5fe46483711091 0x420c2c1f70021) (w 0x157432e41a38aba 0x32a400881f70363 0x3bc0bf88731192 0x40432e417f9092)) (q (w 0x21246a5801103ee 0xd242a788731192 0x5fc424835b14a2 0x17ec3c2417f8146) (w 0x32a408088730dee 0x32b446480111c36 0x1f741c2884900e2 0x53440b885f0376))) (q (q (w 0x351426f8062836f 0x1e140f980830bbe 0x21cc2fd8a350a8a 0x228c1c282751952) (w 0x217c0a68817036e 0x1f74080884902fe 0x53600888c90376 0x34840ba417f891a)) (q (w 0xe9c5768785010e 0x28bc05386690446 0x2124008827510e6 0x19a448f4175829a) (w 0x90c11788730e1a 0xd1c517835b01ba 0x1bdc0a688490022 0x4d408081751146)))) (q (q (q (w 0x5d60bf88c90022 0x18144398cb1005d 0x7d402d88a304ea 0x4040ba8885070e) (w 0xbe42488c90022 0x42035c06b02bd 0x6c4439415f8202 0x3bc5f682250022)) (q (w 0x5d6424814d11d6 0xbc4c688851192 0x22120bfc02f030a 0x440fb86df02ea) (w 0xbe464817f005e 0x205c0a68a9b1191 0xbe0518849005e 0x28e2a7815f09d5))) (q (q (w 0x5364048a9b10a1 0x2d220bac0650839 0x16f42ec417f8c3a 0x4844e488a88363) (w 0x1c4309860d0876 0x133c14c41218a5a 0x6ee2198cd6836f 0x11520dfc8270745)) (q (w 0x92c35241cf8d32 0x7f60c9880483ef 0x20ca105c675172d 0x1a544194225816a) (w 0x157414a42378cea 0x187a080c41b0202 0x7b4008425d904e 0x2dd420e807e84e3))))))) (q (q (q (q (q (q (w 0x6400780170b86 0x17e43008812801f 0xa5623082708033 0x373a0f5c1eb0021) (w 0x7ec00842998f6a 0x6d408680bc8537 0x10cc51186050492 0x9262bd8924836b)) (q (w 0x7ee26a81fb0b75 0x6f41af80f314c9 0xade15b862a858b 0xb2626a83430cdd) (w 0xb2e15a81f10081 0x2484151c2a30021 0x654168c51f026a 0x10fc45341958a3e))) (q (q (w 0x7c422086d485bb 0x1b7446085b5116e 0x155c2ad8b2c85bf 0x25402182dd05be) (w 0x1b74168857d032a 0x656290851f0a1a 0x190433685f7049d 0x143c34e86890d7e)) (q (w 0x173414742d192b6 0x26ac11c82db0d62 0x132c16882391012 0x256c55483290a1e) (w 0x1a242bf8561113e 0x24842be802f0d3a 0x4d403b851f026a 0x1b7c07685ba85a3)))) (q (q (q (w 0x143428f855b0996 0x19a4253886485bb 0x21440f783d1083a 0x1da40e8895b1552) (w 0x132c46e85b30db2 0x156c008876500ee 0x4d4490851f113e 0xb7443b82d10a1a)) (q (w 0xe9c2f3886485a3 0x1a7436188fd1952 0x15f42bb802f165a 0x2484168851f0ac2) (w 0x4d403b8675113e 0x41400842dd81de 0xb740f78771020b 0x7be09a89210a3e))) (q (q (w 0xbc18589bf10ed 0x440bc886509ba 0x15341e8816b0086 0x1dc490851f0aee) (w 0x7bc275893b026a 0x266415742dd8a1a 0x227c4ad803310ca 0xf449d813500ee)) (q (w 0x14340f784eb085e 0xf616882dd165a 0x4d4490851f04a9 0xbc01e801083df) (w 0xb4416e8b2d03de 0x32a43348864807b 0x13ac077810711fa 0x4d4168850d085e))))) (q (q (q (q (w 0x227c01e800d002a 0x1da006c13500ee 0x2cb415e83a7027a 0x21dc021892b0a9a) (w 0x6542be8095077a 0x2c5c16889210a3e 0x87a01ec135001a 0x40c44f40958d1e)) (q (w 0x3458b868f068e 0x1dc01e802f026a 0x3628f81a3026a 0xf61a3837311f9) (w 0x17b2083c1f50021 0x216a0cac3831a8a 0x2c9400841ef8c0e 0x17a40b287911572))) (q (q (w 0x227c29281c50dea 0x59630086070c16 0x22ea0e2c5590021 0x22ea0b2c60702ca) (w 0x197c52542558c0e 0xa041da8255113e 0x1804305816503de 0xb9a0b2c02f0c0e)) (q (w 0x9ec42d8d2b18a6 0x1a745f941ef8c0e 0xa06717802e84ab 0x176c17a8cef0f21) (w 0x14bc2ae8669164a 0x2fa42b142af8022 0x2c9434e8a350202 0x406008855d0a5e)))) (q (q (q (w 0x74c0ec83b703c5 0x158450b81010fb2 0x442ae89f10b66 0xa0443782af062e) (w 0xbc344852f099e 0x28b44d84281908a 0x55453182af98b6 0x227c017828104aa)) (q (w 0x1804303816503de 0x149432541658c16 0x1a2430085f7005e 0x181c34e860b113e) (w 0x47c3c841ef805e 0x14cc0fa8163032a 0x24a208fc2f50706 0x1d640ea81a90eda))) (q (q (w 0x1a4c22c843716ba 0xa0c47041958ace 0x6a63a3878f0792 0x2cc2c4849b0739) (w 0x20944d982cf0f5a 0x6a439388ed10de 0x6540848111021a 0xbc08f87d90b2e)) (q (w 0x216c45d8881113e 0x144c6a88d43074e 0x95442d86410022 0x22ec28880930ace) (w 0x182c2fb869d03de 0x181c0b286890c02 0xa8c13d82e7005e 0x182c0b2889f1102)))))) (q (q (q (q (q (w 0xc54378410d8c0e 0x684008411f8ea2 0x656099816082cb 0xb220d0c24d0585) (w 0x153c3208af70c5a 0x8cc1d385b70d82 0x1b7c26a82051402 0x21120d4c69d0d12)) (q (w 0x1b6c15541d594ee 0xcac45d41ef805e 0x238c1d386df00ae 0x216c1c3833f1312) (w 0x21140fa869d0012 0xba02bc01103de 0x260c0a341ef8afa 0x3cc5d08755114a))) (q (q (w 0x8bc5d2835b01e2 0x22241d8834706b2 0x188436c858483eb 0xbc41d384ab0166) (w 0x203c1fe83f91742 0x88c0fa8113026e 0xd6c0788ba506b2 0x7d61a381351536)) (q (w 0x18cc2e48e430e01 0x8ce65986b30d62 0x93611782390951 0x7d4432854510a1) (w 0x137436c81b700a2 0x18142fc809b0dc2 0x1adc380848f0b9e 0x1a74350802f049a)))) (q (q (q (w 0xd643fc82330cf6 0x32cc65481bd06e2 0x132c5ba40518cea 0x102416386e10cde) (w 0x1ae436c86f3008e 0x18b41a38cb31952 0x26e33f86b10472 0xedc55a84f50e15)) (q (w 0x14e429d809b005e 0x90c1ab8ba10952 0x32cc65481bd0472 0x19fc358899d0696) (w 0x51c0da89b48137 0xff42fc80b7049e 0x1d543c788a50506 0xd7c07981bd1742))) (q (q (w 0xee40488675076e 0x1ac41db8ab50d7e 0x24633a835f01e6 0x170c23186531bb5) (w 0x11c370866f0996 0x24401780d90db2 0x26c38085390a76 0x2674358862d0c66)) (q (w 0x19fc341834b068e 0x2466598ca9026a 0x14604880510021 0x33c429d85e30ae1) (w 0x1b0453186bf0772 0xbc34e83b71552 0x127433686d90c82 0x8fc28c83350c26))))) (q (q (q (q (w 0x133c11782430472 0x18b40288521001a 0x6f42e4862f0c66 0x492048c6750b96) (w 0x6c1478363068e 0x24440786f51742 0x18bc2e485cd037a 0x148400686750c66)) (q (w 0x8e411f80510a32 0x3c45d0871e8123 0x26e358867f06b6 0x215a06cc2970c8d) (w 0x21ac1d383e5027a 0x1a8c01784dd02ce 0x14428c86b10d3a 0xba04dc7410136))) (q (q (w 0xff435f830f036e 0x5042fc80d90a76 0x26743c78363095a 0x2e841af8359049e) (w 0x2443178633037a 0x144290800d0136 0x25b2028c6750e82 0x11bc31c4091897e)) (q (w 0x1b64017409b8aaa 0x49615d862a81b3 0x131209ec54f0b45 0x1c2c1fc41418b2a) (w 0xedc5dc8b0d114a 0x135c0e981e2836b 0x1a7434486b307f2 0x1dd43c3809a836f)))) (q (q (q (w 0xee438584af1be2 0x1ac43598493036e 0x92c01f409b8d3a 0x2dec061808e807f) (w 0x23e47086330c5e 0xba0dbc2b512e5 0xc5c4e04047808e 0x78e698801083a7)) (q (w 0xcb20fac02f07ca 0xba126c36b05de 0x92c17442819bce 0x28605086cb0102) (w 0x214252815305d1 0x349c62d811e810b 0x1b140fb81ec823f 0xbd40e78791010e))) (q (q (w 0xba0a9c86f0cd2 0x6d4409815308e6 0x54e01780110aba 0x204c31686770f21) (w 0xbd40da89b1039e 0xff4437830f0cd2 0x440a981dd0fde 0x7b20a9c051005e)) (q (w 0x51a0dac6c5036e 0x56c1cb868709e2 0x2441078213016e 0x89c47683a90dc6) (w 0x316c35180c30692 0x7741fe88fb05e2 0x147c47c80f3037a 0x363a048c67500a2)))))))) (q (q (q (q (q (q (q (w 0x9fc17486270a1e 0x134c32440c3810e 0x15144858749113e 0x28bc409885b040e) (w 0x1e4406182230496 0x21bc3348aed1a62 0xff41d3830f0122 0x4d40ee851f11f6)) (q (w 0x54c02886b90022 0x73c0da87908123 0x30e2ae866905ea 0x15540b687250ef5) (w 0x124c10783970a82 0x256447080f30dc6 0x2dfc47e822711da 0x30c43786a30692))) (q (q (w 0x54c0288091037a 0x15fc28340918022 0xeac04840c3825a 0xfb40fd88d882a7) (w 0xbc5db885b02db 0x764452870b190a 0x446f8855d07fa 0xfdc0a9886f0122)) (q (w 0xc4c18d809a836b 0x15ca04dc091036a 0x26c0178bb702da 0x2440da83171026) (w 0x442ae815310de 0x5b624586b28137 0x340431f84330cf6 0xe9c183885a836b)))) (q (q (q (w 0xa740da81670062 0x227c0a9886f0db2 0x31cc29188bb0a5e 0x14340488df10f1e) (w 0xc635c86750136 0xfe435f831b0665 0x237c452853b07fa 0xbc1db869d14c6)) (q (w 0x2446f88c730062 0x3cc13b40318cea 0xff41fc81bd11f2 0x24401881dd0a3e) (w 0x15e4017403180a2 0x24607e801080a3 0x26e6598c13023d 0x3207ec2bb0745))) (q (q (w 0x204031400d8a42 0x45634d811480c7 0x27f2086c6590219 0x19e4184411f8a42) (w 0x59e288846c82a7 0x6ca0bdc38502f5 0x147c3d341b38d36 0x6de34b863e836b)) (q (w 0x6ea0e7c68d0c35 0x1a2435f41bb8d2e 0x29628a80a483db 0x74a0fdc5bd07f5) (w 0x182c09f41d38062 0x81e1a38246827f 0x11e2081c6890205 0x149428342138966))))) (q (q (q (q (w 0x91e36d802e844f 0xba13bc3e5005d 0x1934017427f8d9a 0xa3e32a802e8507) (w 0xba14bc3db005d 0x161c017429d87aa 0xaf62c1802e8557 0xba163c3eb005d)) (q (w 0xf7c01742c987ba 0xb461f4802e859f 0xba16ec3e7005d 0x160401742df8dba) (w 0xbd636a802e85cf 0xba184c6d1005d 0x1b3c017430b8da6 0xbe36b802e8627))) (q (q (w 0x163218ac6b90b1d 0x1ae42c8432b8d72 0x5de0bb80108667 0x420c5c18b0021) (w 0x644008417382e6 0x5e60bc80108323 0x421a1c55f0021 0x7cc008408b8116)) (q (w 0x7e60fc801083e7 0x42043c0870021 0x7a400840838106 0x79e0f3801083d3) (w 0x420cdc19b0021 0x664008419f833e 0x6760ce80108333 0x2152008c1970021)))) (q (q (q (w 0x6dc43e41978536 0x9e613c8046868b 0x14448a8a3f1349 0x12ec30985b10382) (w 0xa3c2604357899e 0xc4c460830b0b6a 0xd964db804686c7 0xd9e3208501008d)) (q (w 0x169433782790ce5 0xa3c18442798a5e 0x21dc280887c86e7 0x14bc2918641008e) (w 0x155c02883630626 0xd1443b43639102 0x16f446e852f0a46 0x19041418047169e))) (q (q (w 0xd161b188810626 0x36e21b1c5350e29 0x1344068437d922a 0x21c0fb80b10536) (w 0x1b2c0c187a300d2 0x1a60b9817702f2 0x153412483f100a1 0x65c0ce42498aae)) (q (w 0x92430c808b0ab6 0x1a41d083a50606 0x34604180d080d3 0x66a0cbc2770601) (w 0x5dc340424982f2 0xc0e15c87a28603 0x14240e5c1cb0655 0xe760b983a28657)))))) (q (q (q (q (q (w 0xae40c181790749 0x57c0d184ea874b 0xeae13b83088753 0xc8a1dbc93b02c9) (w 0x20c0b2432384ca 0x676041819c877b 0xf1e29181ef0a0d 0x19421e4c04714a9)) (q (w 0xe043d743cb92b6 0x9961328e3087ab 0x441748b41030d 0xe1c083841887b7) (w 0x292c0e588c487bb 0x8de11b86c08397 0x7041efc1f90161 0x5c0be890c8383))) (q (q (w 0x5f62e18b4e802f 0xf9616d826f053d 0xf9e16782c90161 0xc4a1e8c1ef07a1) (w 0xb1c18443e983de 0xfb60ea885a87d7 0xfee17a82e71131 0x9fa204c2db0be9)) (q (w 0x1c3378547062a 0x5dc0cd40079232 0x20d42708802886f 0xed414c88328877) (w 0xea214cc3f3074e 0x2ec17643b7876e 0xfdc0d2890f1352 0xd2435483af094e)))) (q (q (q (w 0x10fe3418d0885db 0x103a0f0c03103c1 0x59219ec33d03f2 0x5dc1d044419ae6) (w 0x112615a839e888f 0x115602382470611 0x128424c8e4705d1 0xc442040818102)) (q (w 0x11c184445f90fa 0x119e06e885a88c7 0x1d72189c0470625 0x44c144813f0be6) (w 0x43e02c810b021e 0x146c1fe815b10f1 0xa261f38454827f 0xc22236c2830611))) (q (q (w 0x159425e446f852e 0x11ce2c5859b0872 0x7fa222c4b30889 0x2b2433086331bd6) (w 0x20d223cc56f0ada 0x234c413883313aa 0x14c426a88410f8a 0x15842da85b70a46)) (q (w 0x124634483a7149a 0x1f1224cc1730741 0x7bc2988841144a 0x20cc2db85bb069e) (w 0xa7414b84d5106a 0x211224dc3a707ce 0x128641d84330946 0xcc654865310c1))))) (q (q (q (q (w 0x2cc442544a79102 0xa4c176880307a6 0x4940af84eb083e 0x26c4316836912b6) (w 0x15fa149ca630a9e 0x204c28380b11896 0x49c1bf82730166 0x216c1d3809d0026)) (q (w 0x124c14983d31646 0x26c42958a630a4e 0x185c27684a70062 0xc54094816084e7) (w 0x16e42d984570902 0x120c0d1815f0752 0x351c7178aa48253 0xa4c329853118b6))) (q (q (w 0x1a7433a861712b6 0xa4e53189b10926 0x338c08684510251 0x74c29883a9030a) (w 0x2cc405788131896 0xf4c42d40af86d2 0x21bc04e8653015e 0x124c14985371646)) (q (w 0x9cc4d8852b14c6 0x2be30b84a70062 0x36443a83a70611 0xc41a3848d0366) (w 0x7c142805c821b 0x1c0a00fcb45062e 0xaa424983970a82 0x25641a488e10d46)))) (q (q (q (w 0x194c29a886f0c56 0x7a02ec3690c2e 0x284c06c881314fe 0x21bc42d83ab04ee) (w 0x1f640238349068e 0x1e442d41298062 0x34c3c880650be2 0xc43ec8c5b0432)) (q (w 0x43445d407998e6 0x1ec403c80d907d2 0x88c53f82db008e 0x4a41ac835b0052) (w 0x216c1f5817a821b 0x1e429880d9021a 0x88c53f82db0f62 0xd6c1ac80ef0052))) (q (q (w 0xc43ec80470252 0x43604180b080f3 0x314c55184f307ed 0xc40c082068253) (w 0x1c244758a2f0052 0x304c1d886110e5a 0x5e41a181d68303 0xe840e881650172)) (q (w 0x1e4402383fd010e 0x348c128827d00ba 0x34c06a83410c9e 0x314c393886f074e) (w 0xf4c33a8b1b01ba 0x17647580ef145e 0x184c15e860f11b5 0x193c21480710b72))))))) (q (q (q (q (q (q (w 0x153c051889f1176 0x167c286851b0a22 0x2fc0ef856102b6 0xa3c24c80b08367) (w 0x77c1fe81b3005e 0x1f641d381810166 0x11f443788130062 0x4a202ec3d300ba)) (q (w 0x1741fb83f90176 0x153c0b2405d9826 0x2c4531808302be 0x2ee1f1827707c2) (w 0x363c3c882bb006d 0x112201bc17902ee 0xb4424c418185ba 0x77e13b83788367))) (q (q (w 0x1044209832703e1 0x1ad43e683de83e3 0x7e42ff8b08840f 0x338a10cc47703d2) (w 0xa2208cc6010232 0x9ce023867109aa 0x220213ec68f1615 0x5cc05842858dbe)) (q (w 0x21c3c842939462 0x7945bc81428553 0xc00280f683cb 0xd0c045816481ef) (w 0x5cc0768220862b 0x19040e180468443 0xc5e2d4866e8387 0x1b7c193c0ed0829)))) (q (q (q (w 0x16dc48c866e86d3 0x1e00385ba86f3 0x5dc08281830f21 0x20c0ce816502f2) (w 0x3b40d1825d07d3 0x24b40ce425d9102 0x2114351834907ce 0x57c1db43eb874e)) (q (w 0x22ea1dbc1a30a62 0xedc3ec8307043e 0xe9c42286750976 0x97443781a307d6) (w 0x59210fc88101da 0x216c46980831432 0x68c4228349043e 0x2204076825d10de))) (q (q (w 0x87e44080ed0c3e 0xaa212ec36108cd 0xaa60cd816502ee 0x9744374449874a) (w 0x6140d1815f0892 0x211410f80310fb2 0x324565819884bb 0x14416380b10106)) (q (w 0x216c29b81cd030a 0x21bc2da85bb04ba 0x68c0af85310892 0x87c01887d9030a) (w 0x11b46c741cd908a 0x21bc0e6853700a2 0x16d42dd84970892 0x68c298815f0752))))) (q (q (q (q (w 0x87c01887d9030a 0xfa441341cd908a 0x9760af8448843f 0xaa404881050f21) (w 0xcc41c0840e8553 0xa1614281cc87d3 0x1f640c281a304b9 0x97642282850062)) (q (w 0x11261c28bcd115d 0x21bc29b8bb70399 0x736422828504ba 0x104c12ec2cf0bfd) (w 0x363c0b980fc850b 0xaa40e283430bfe 0x2c207ec881082a 0x7e40f484138302))) (q (q (w 0x220414e864f01fa 0x1a8c61883ea88a3 0x220430f888110de 0x83c0bf43eb88a2) (w 0xb84182830882ff 0xd6411188e10c5a 0x2114228886f0692 0x7a405885ff07ce)) (q (w 0x91c44083eb03f2 0xae41ce420f9102 0x220420a80fd0bfe 0xaec71a82e481fb) (w 0x7141a18d8f0106 0x87c41383ff0a9e 0x83c440815d01fa 0x216c45e88ec81fb)))) (q (q (q (w 0x21141a4867500f6 0xd24107888106b6 0x5fc1cb415d908a 0x21644d8819b02d6) (w 0x153c07780f101e6 0x1f641ac8a6306b6 0x3f4437834902ba 0x83c34e88450cea)) (q (w 0x7dc2f5879081e7 0x5dc0c5844b01fb 0x209c15a83a302f2 0x7e40f480b10bfe) (w 0x204a079c88101e6 0x216c10c838101ae 0xd641ad8c5b117a 0x19d4079886f0692))) (q (q (w 0x83c44081cd108a 0xdc04181be81e7 0xaec29a818305ca 0x92201bc3391b1e) (w 0x220418a8037038a 0x4141d28790806f 0x199201bc0370122 0x5e40bb818b01fa)) (q (w 0x7a405882b50746 0xdc203840d03f2 0x204a01bc0f31102 0x216c46983e90eb6) (w 0x66c041816b035e 0x153c422834902ca 0xdc43789590aa2 0x28640e68881041e)))))) (q (q (q (q (q (w 0x211401b886f0692 0x25a468085e281fb 0x1cc1ba8a2d07ca 0x35c470885b1026) (w 0x154c01488bd01e2 0x1acc1ad8c5b0446 0x1f6405882eb06b2 0x102c20681f903d2)) (q (w 0x21bc1a480fd020e 0x211433a80f3006e 0x83c34e8881039a 0x1ce13b85e6806f) (w 0x363c039805d10b5 0x57c1548315038a 0xdc01887d9039a 0x104a02ec3a5108a))) (q (q (w 0x17406bc1f303ce 0xdc42280310fb2 0xe143b3881280bb 0xc43ec81cd08ce) (w 0x1744378845006e 0x3f652d88ba81e7 0x238444f81cf0e05 0x154c19a805b07ca)) (q (w 0x1acc62d82231026 0x1f640af88ed0ece 0x3cc35188450062 0x73402e886f08ce) (w 0x3cc23380fd006e 0xdc01887d902be 0x3f602e886f108a 0x204c56a81510075)))) (q (q (q (w 0xb1c47687670446 0x73402e886f08ce 0x3f40f981e70162 0x211401b80310fb2) (w 0xabc359403b81e6 0x28b202ec69d04aa 0x26c46738a6318b6 0x149c09385070ac2)) (q (w 0xf4c42d805d1176 0x1f640e686750076 0xde42280370062 0x105c1d3806b07cd) (w 0x7544098387067e 0xdc4228107048e 0x1940ca403b82be 0x24ec21781ef0332))) (q (q (w 0x2edc25d84690b6a 0x68c1d483ed1026 0x57c01b81850a62 0x174246885a80bb) (w 0x216c01b803b1102 0x17616f82728077 0x1961a38a7f06b1 0xa7409c406b908a)) (q (w 0x340402e40f381da 0xb6c02e40fd8bee 0x2a2c6114127867e 0x5460898a250866) (w 0x10c0a883d11175 0x29940d681270f1e 0x28bc11e822b037a 0x34079886f01fa))))) (q (q (q (q (w 0x1ac19f84bb113e 0xdc16f80ed0346 0x1f640188881068e 0xec3ec832f108a) (w 0xee42d8845006e 0x196422806510b5 0x15c42283d31101 0xec42d803700ca)) (q (w 0xe9c5ee870080af 0x26c409c84930c62 0x220403280ed14c6 0x19d402b87d90062) (w 0xee01d8845006e 0x211402b832f0fb1 0xee01d885b006e 0x2edc02bc4bb076d))) (q (q (w 0xc43ec81850346 0x2742032c8451102 0xa5c4ee886f0442 0x2114409806505be) (w 0x2982032c03b006e 0x1ae16f80ed052e 0x14c40bd82c70891 0xc43ec818502be)) (q (w 0x2114032806b1102 0x204c00f80658076 0x7e01b884514fe 0x91c035c07b0075) (w 0x273200fc01f1102 0x29ac2a982c518e6 0x204c53f801f0fb2 0x7e0328845006e)))) (q (q (q (w 0xc6c67d83ad10dd 0x79c1fe83f90162 0x31cc1c281d103e6 0x7c01d80310fb2) (w 0x211401b80651102 0x42412881ba80f7 0x3ce13b81df06ee 0x36fc11e822b1bf1)) (q (w 0x69447e88ed1996 0x21bc35583490d46 0x227c680843301e6 0x144403c807b00b6) (w 0x1f64009838502be 0xdc33a88810062 0x7c032803b108a 0x33ec19e829280cb))) (q (q (w 0xe043ec831910de 0x7c03282970012 0x7e01d8037108a 0x64267821b0201) (w 0x61429881d319c6 0x27740d187d910de 0xdc33a88810062 0x204c00f803b108a)) (q (w 0x19636f806a8033 0x21bc1e78b9b0519 0x46444f89dd00b2 0x1943ec81a30976) (w 0xec00c80ed0dbe 0xdc4228a7f1026 0xdc0aa88808033 0x82032c019003e))))))))) (q (q (q (q (q (q (q (q (w 0x23a41e7835f17aa 0x316c31b863110de 0x26c41a4834b069a 0x29fc4098ce31226) (w 0x64032803b0706 0x8600f8845006e 0x48c03688990c29 0x84299816302d2)) (q (w 0xec083838302be 0x165c3ec402180ca 0x211400c802100cb 0x29200cc01f006e) (w 0x10f444f85d91396 0xe140af84ed00b6 0xc43ec81850026 0xec01b88451102))) (q (q (w 0xec16c801f0032 0x55401b40218032 0x192035c021003e 0x8403588810012) (w 0xdc422801f0032 0x99414440198076 0xb741b9401f848e 0x5840f781328043)) (q (w 0x4340b240378b6a 0x2c201dc1b30302 0x1ae0c080658366 0x1b61d281770f3d) (w 0x1e66bb80d10161 0x68c0c280d900ad 0x1ee713887680af 0xd8c38a850f169d)))) (q (q (q (w 0x16c40588051051e 0x133c29781eb0536 0x1460d180d90976 0x135417380210161) (w 0x34606c85bb0b6a 0x12e42c584330625 0x148c13c845f0b6e 0x104a068c0d901a2)) (q (w 0xc3c06881eb0536 0x18b44768adb10c2 0x68c028887700f6 0x15c3e580190472) (w 0x41403640d1906e 0xa6c0ce80f382ca 0x6040d980b10106 0x181c0f040fd906a))) (q (q (w 0x330c1bd88328203 0x13ac41a852301ba 0x594043893b00da 0x20ca086c1a30336) (w 0x42408783c716ca 0x11ec30380ef13c2 0x4343e280e704a2 0x2b6c073831d04a2)) (q (w 0x12ec41d80190f8a 0x1caa086c1a301b2 0xf1c614845f16f6 0x27840978109074a) (w 0x3bc04881051716 0x43e00c82290476 0x18cc2e684c3089d 0x2ee44708b7b16fe))))) (q (q (q (q (w 0x594043806d1852 0x164086810f0336 0x3640d184bb1076 0x181c08087c508f6) (w 0xc5c17a410d8032 0xfe447083a70c5a 0x2c41478181106a 0x7440f5829b0652)) (q (w 0x6408080d9021a 0x382c02b80d1071e 0xc43ff40d18032 0x34440287c1021b) (w 0x143c0be40d180ae 0xd8c274817c821f 0x48e28784a48233 0x1b22093cb7b0de1))) (q (q (w 0x9bc1e44133808e 0x18c35280648273 0x1e8c0828065810e 0x108435088e901a6) (w 0x88c1178243083e 0x277c61786af154e 0x5464708861074a 0x92c0aac4470f45)) (q (w 0x4140b2415d874a 0x5dc041829b0f46 0x9dc0d983a10162 0x5861d281a30b4e) (w 0xd24351823311d9 0xd120b1c67510c2 0x29520b4c0d903de 0xe9c12882f51c76)))) (q (q (q (w 0xd1c512827d0226 0x5840b1417f8cea 0x10f41b3817f109a 0x21dc006816910fa) (w 0x15c3e580d900a2 0x14641b801901a2 0xeda0b0c2510681 0x7ac1be4169830a)) (q (w 0x26dc02384bb099e 0x18d40d1823f00f6 0x6402880d1106e 0x804188405181b2) (w 0x11c16d867080f7 0x10f401a81388307 0x65614d81648273 0x1524275893b00d6))) (q (q (w 0x2fb400c41998346 0xbd42b08114834b 0x8bc12183a70e1a 0x28bc47580a706ce) (w 0x1f3c0cc850d064a 0x6423e87c901b2 0x15c02880d104f6 0x12741ab84ea8333)) (q (w 0x68c2a481990a5e 0x15c06c827b08fa 0x15c3e280d100a2 0x6640d282248333) (w 0x20c0ca419986c2 0x68c3e4854900d6 0x27a0cac7c506e2 0x6b602381a584de)))))) (q (q (q (q (q (w 0x6546588a970bee 0x34402b81990f8e 0x15e02b87c50032 0xc40d180dd01f9) (w 0x31cc2448d7e81fb 0x18d435886a112de 0xc405a80fc832b 0xb9c2d840fd80a2)) (q (w 0x11c191837d1232 0x15a0ccc4cf01b2 0xa6c07940fd81fa 0x9dc03583a10106) (w 0x68c41988e1106a 0xeac4ac883481e7 0x210421983670916 0xbfc345804307a2))) (q (q (w 0x36424e81331076 0x20cc079862d0c5e 0x4d400c80d100ee 0x14407e80570062) (w 0xbfc297819881b3 0x6406881950bf2 0x36402880570062 0x66c22d803680a3)) (q (w 0x57c1db83a90b76 0x14407682df0a62 0x97420c40378346 0xb7c01b838d0082) (w 0xde1b0805101da 0x135403d81ef000d 0x80c16f82cf07ce 0x15e2ad84688083)))) (q (q (q (w 0xb3c44c85310081 0x1504391404180a2 0xe5408a82b1022e 0x14344ef83bb06da) (w 0x15840f787d5000e 0x70c26a889906f2 0x1043e4834f0d46 0xa7416783e70166)) (q (w 0x18d434782df074e 0x3b400c82350c0e 0x70c1fd400780a2 0x1c07682df082a) (w 0x1ffa003c03700a2 0x64003804197da 0xa5c2724007806e 0xe0c272403787e6))) (q (q (w 0xb7c1f9803703e2 0xce4193407b80a2 0xb7c03d87c7052e 0x20ca03dc00700a2) (w 0x1c028829715f2 0x1ec11a86070c6a 0x22cc00c40d18032 0x364570883281b3)) (q (w 0x144101800705be 0x2b82068c0d100f6 0x80c0688801052e 0x1e003805105be) (w 0x1c3e288b30f81 0x2b32003c07b0032 0xb3c2ff813505be 0x1ee02883e7040a))))) (q (q (q (q (w 0xb7c17385ff064d 0xbd414780aa81a3 0x14416f807b01a2 0x1ec14b832680f7) (w 0x14419c805105be 0x3574428407b800e 0x10f405c825101ce 0x18d447a88f3003e)) (q (w 0x9fc1d382350c0e 0xb3c44c829703de 0x11c44c8378803f 0x81400f88f509aa) (w 0x18d416f82cf07ce 0xb7c47a8462803f 0x64028801f0c6a 0x172003c00700f6))) (q (q (w 0x6200fc5f70bf2 0x7c57c40418082 0xbd200fc2e71132 0x1ffc11f801f06ca) (w 0x1c0208801052e 0xb7c00c807b0c6a 0x3a40b2400780a2 0x7e0d18083033a)) (q (w 0x19bc5f689190935 0xfcc00f84e509aa 0xb3c4a0829d05be 0xa5c13f83e7040a) (w 0x7e00c8051000e 0x81426a81a30b6d 0x7c02883e705be 0xcfc16f8326803f)))) (q (q (q (w 0x1e003801f00a2 0x1faa00fc331064d 0x5dc44780610136 0x1ac05980830022) (w 0x181c70483a50366 0x181c70480d702be 0x20cc50a884a8083 0x14454d846a80a3)) (q (w 0x10408087c480a3 0x199a020c38900a2 0x316c1a6802b0522 0x18cc47f835f1926) (w 0x181c11c89d90c5e 0x1860bc8b5080bb 0x35c03983a1062a 0x20d203dc15f04ee))) (q (q (w 0x174705807b011e 0x1f1203dc0070032 0x64020807b00ba 0x2dd2020c1fd000e) (w 0x9dc2f380d7062a 0x2cc035407b82be 0x154c2a8869f0de2 0x1adc35883b10766)) (q (w 0x3664035408f814e 0x2ae0af853301ae 0xecc3198cf30de1 0x1a8434f86ad0762) (w 0x196c28d80a7011e 0x11f440180ab1012 0x1ffc400838917da 0x9dc0f1807a811f))))))) (q (q (q (q (q (q (w 0x14cc51b85d480f7 0x8fc31a8cb1192e 0x264401827700f6 0x643e087ff011e) (w 0x1060fe80070082 0x1ee0488105025d 0x14403580b30135 0x1460188e0b1066)) (q (w 0x132421484ff1189 0x12402c85c31076 0xe840a381791986 0x77c13b80730212) (w 0xc409a806b032e 0x349c5bf8126811f 0x20d45dc8c5b1966 0x4d41c78051011e))) (q (q (w 0x147c0ee8e0b0062 0x1040fe80070032 0x23e086880480a3 0xea020c04100a2) (w 0x1460af803b81ae 0xa0204dc09910c1 0x7145a786190a6a 0x25fa055c0510686)) (q (w 0x32b405180b992d6 0x14cc0388613157e 0x1f2c055809a81a3 0x33c05840ab906e) (w 0xe9c16882dd06d6 0x12e42cd8561005e 0x33e16d80470cda 0x20c04380e500e9)))) (q (q (q (w 0xe8203ac2e905c2 0x1e8c0bb806b1602 0x1fe406780750496 0x147c426838b068e) (w 0xe9409a88370cea 0x5dc050847481af 0x7d41d0806b169e 0x18b406b827700e6)) (q (w 0x110c41b83a502a2 0x20c064812281af 0xaf420f80b1169e 0x20f401785cf0556) (w 0x9f46b583a710fa 0xa7c128826d1546 0xb6c1a38675054e 0x21f2017c653008e))) (q (q (w 0x15342b082bd0196 0x143c29a817d02f2 0x2be4111802f00ea 0x21341a387f90886) (w 0xbe09a851f0cea 0xba03ac6ad0cb5 0x15442a9854f0716 0x20dc09a80d700ea)) (q (w 0x143c2668084805f 0x1cc0fa806b169e 0x35c2a78075005e 0x1bc035402f906e) (w 0x1cc0fa817c80df 0x38dc4f3838b090e 0x392461789df005a 0x2a9c43b806f0c26))))) (q (q (q (q (w 0x60406f402d906e 0xe2c1a382a5019e 0x21641b8675109a 0x269404183431815) (w 0x1cc0fa806b169e 0x24f4016862d010a 0x21dc0378613074a 0x20c2878c0a805b)) (q (w 0x7d40358b4f134a 0x38dc1ac408580e6 0x214426838b068e 0x184c037802d0a9e) (w 0x24f428f802f10ee 0x572016c837026a 0xe2c15382a51452 0x1bc41b8085109a))) (q (q (w 0xd0c0e2817c805f 0x18143298877005e 0x26c01685f70bf2 0x24f40558135106e) (w 0xb602080070032 0x1a042408191007d 0x7145a884e70602 0x20d402883a50686)) (q (w 0x125441d80dd00e2 0xfd4126402f82be 0xba4041806a807f 0x15d2042c7c900df) (w 0x2a2c09f8263036e 0x29c01f834105e2 0x304c4eb824301ea 0x23ac11783470ea2)))) (q (q (q (w 0x1ccc38886ed13b2 0x1e4c3778781095a 0x2ae3478e4908e2 0x3260af803b1069) (w 0xff41fc82f10799 0xb8c27b85950ad2 0x1d2c05580f501aa 0x9ec25686670e22)) (q (w 0x154c72488e10a36 0xd6c33e89d90486 0x32cc33a86b10cfe 0x173c20f80a30a4e) (w 0x1adc2a780c913ae 0x1943ce40a391c2 0x23a42e780d3083e 0x349c4eb82230486))) (q (q (w 0x39244ec822f1966 0x23843e483a50a92 0x1bc2032c0a30f8a 0x316c60981290762) (w 0x4c21983e48147 0x2d8c037884b070a 0x1ca419a827b0df6 0x342411185cd0146)) (q (w 0x1acc4ce867b06b2 0x18cc317862d12b2 0x492051c51b19e6 0xd0c0e28b510506) (w 0x125406e88350192 0x2ac03a80a28157 0x1ba051c0650c5a 0x9d416a87c90446)))))) (q (q (q (q (q (w 0x28c3e286330c5a 0x173a032c33500ca 0x19ec34f80a393ce 0x1ac412185530aa2) (w 0xbc065c9d90d6e 0x168a017c0cb0f8a 0xfc13180bf0566 0x1ccc1a083b10e7a)) (q (w 0x1bb438680a70ea2 0x90c5288c5b0e52 0x19d44ce8359045e 0x2ac319862f04f6) (w 0x3fa01fc02f0c5a 0x29e4258865070a 0xd64111803f00de 0x2ac19a8959133a))) (q (q (w 0x1ca201fc02f0c5a 0x2ac01f86ad09f2 0xfe032802f0c5a 0x1ca453386a30109) (w 0x1f14316824f0446 0xcd4032802f007e 0xf240ba82a0805f 0x1ec4069834104a2)) (q (w 0x8bc475870d008e 0xcd451782230486 0xec053403f8cea 0x153c33f83590446) (w 0xfc47086b70d62 0x144425403b82be 0x34452d8138807f 0x26742a7803f070a)))) (q (q (q (w 0x172c517835911da 0x17e42fb83350076 0x2d4201dc15f0c0a 0xd0c0e2803f8ca6) (w 0x125423e80c9106a 0xee2fc827b0076 0x88c6488161053d 0x1ca433a88eb145e)) (q (w 0x14619a83610716 0x17dc02881a50f8d 0x1f1401d85f9008e 0x1c00c802f0076) (w 0x170a017c02d0082 0x1b40cf8343038a 0xb6c329863b0077 0xaec01d40518106))) (q (q (w 0x17e406f86630c7a 0x60404180510b7a 0x20d41d2806b00f6 0x9ec1b0847d0716) (w 0xee0188135066a 0x18a028c2db0359 0xe845a8806d085a 0x9dc0fa807b00e6)) (q (w 0x18e01883a500d6 0x2dc16b80f70291 0x349c37686f10f1a 0x2dfc64c87110e66) (w 0xfe46598c5b0e52 0x1a2c03188351732 0x20cc02885bd0bf2 0x9ec00c851f0076))))) (q (q (q (q (w 0x1c0ee80310082 0x892016c02d005e 0x32a441b401d803a 0x72017c02d0032) (w 0x64016802f1952 0x2fb405a401d8082 0x1f1416987ce8077 0x20ec0b8805080c7)) (q (w 0x18c01881dd044a 0xc441940638076 0x154c05140658f8e 0x1adc12086a10d3e) (w 0x16f42fc8b8f0d62 0x18c221806500a2 0xbc00e86350076 0xb402080070032))) (q (q (w 0xb60af805a803b 0x8420a81c10615 0x1f24010c247053a 0x1ffc19f8020805f) (w 0x2e3c6ff8235106a 0xee00e8019152e 0x104420c81f907cd 0x11bc39c83588083)) (q (w 0x6401d8047047e 0xa22023c01d048e 0xa7422a405183f2 0x18e0f483de80b7) (w 0x646ff805b1069 0xee023803b003a 0x4240898a4b1081 0x17fc04183da808f)))) (q (q (q (w 0x7414e82cf07ce 0xcc41ee405b8076 0x2a8c52e888880db 0x4dc09e816480df) (w 0x1132039c51f01de 0x1d5c2a184390276 0x42c64886e70efe 0x71a042c22f0226)) (q (w 0x28ec444881105f2 0x253c0da8085028a 0x21628f83470ff2 0x28e02081070509) (w 0x28c02083310f81 0x29bc0a640a3848e 0xf9c401808304ea 0x91c19c8415053a))) (q (q (w 0xe1c0448383020e 0x1c01d801d0032 0x3bc47e8548814f 0x5e415d8c5e8157) (w 0xba05ac3a1073e 0x1f143e083310132 0x7401d8019014e 0xec00e80a3000e)) (q (w 0x181c19d828a805f 0x120c10e40a38472 0xb241ff805b0106 0xec00e829d07ce) (w 0x9ec316861f00b7 0xd74077803b003a 0x29e00c802f0472 0xac03783391541)))))))) (q (q (q (q (q (w 0xd7408380a70bae 0xfcc27282390e72 0x181c00e83830076 0x741238019005e) (w 0x18b40af805a8057 0xbc303827b13be 0xce412384150032 0x16e00e81070076)) (q (w 0x1be2a78ab702c9 0x1abc02d862d0e09 0x20d404186a300de 0xce420a829d07ce) (w 0x74083803b048e 0x15240b2402b8056 0x20c0fc84750102 0x1ac05a8177066e))) (q (q (w 0x23b43e483a513a2 0x1f14568838d052e 0x9ec01d801d0056 0xce4020402b805e) (w 0x74015802f848e 0x1cc042402b8076 0x21940c186050972 0x22243fc814b0d22)) (q (w 0x212c6ed80b30106 0xa7414b83e71006 0xce41238415074e 0x21940bf886a8083) (w 0x1441be82bd008a 0x1394010838d1686 0x100417a813507e6 0x91c337850f06c6)))) (q (q (q (w 0x7a4058828f0672 0xeac401405183f2 0x168425c80510702 0x2c414782f50ac2) (w 0x7440f481f90802 0x147c12380990082 0xa5c12384148083 0xa3c23740518672)) (q (w 0x7e4205805b8162 0x9ec1c6805103d2 0xe8a020c1350082 0x10400e40518316) (w 0x1c01580190076 0x10601d801d005e 0x116440884ef0869 0x97c54586110946))) (q (q (w 0x1a1c0ab836f06da 0x1bb4099878d0b7a 0x32cc693862d0eb2 0x2e7c62d86b10e52) (w 0x8441a86a3069e 0x1ffc1c0820b1066 0xce4123813500ee 0x7e402d4021805e)) (q (w 0xe3401b841503d2 0xbc010827b045a 0x7409a82470672 0x10401580190076) (w 0x152c0cd4007800e 0x138c4ae401d838a 0xb6427240218a4e 0x72c00e88c48057))))) (q (q (q (q (w 0x1c4ad8018803b 0xde4d88006805f 0x18a01dc1db02b1 0x294c17f404199f6) (w 0x1d7a02dc0190bf2 0xefc1dd87f5057e 0x1ae271827080c7 0x2932016c1070059)) (q (w 0xb2037c6950e0e 0xcac281402d870e 0x69c00c40739512 0x132c44e4081800e) (w 0x21aa042c6df0ab6 0x16dc29184d5104e 0x293418385610b6a 0x7c076803d074e))) (q (q (w 0x1a2436f802f0346 0xae1f9802b000e 0x152401ec3bd104d 0x68c00f80ed0f92) (w 0x1c01780190066 0xfa00fc6df0056 0x254042883508ca 0xb6c01780070a46)) (q (w 0x31c1658b4a8057 0x275410a8835074e 0xb6c0158841087a 0x1b7c0178335000e) (w 0x209c35a80c68057 0xbc04a88350352 0x1af4632403f800e 0x10cc250808589f6)))) (q (q (w 0xac01f88410226 0x3400386891076 0x7c3e282d91066 0xbc036401f8546) (w 0x43a00fc01f0dbe 0x7b4320866f06c6 0x140c2b085a90aee 0xbc00385230186)) (q (w 0xfe38e88368057 0x14ac00c803102c5 0x1c01f806d800e 0xad4186409583a2) (w 0x94432082710133 0x20ec053ca23036e 0x2d600c85bd005e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,126),(4,106115154387097),(6,13422501913),(7,70730204146716775429972008),(8,87971266199692),(9,100616656592982),(11,8633995048241497014419),(12,100),(13,269902968419188923580549472274),(14,64987179116061262143602785),(15,12953395296),(16,64986551967301751480156262),(18,97926238358055094761816089),(19,1787947745307435021),(21,42539657073464383790716118681437290592),(22,110513871986841),(23,45),(24,4362510361),(25,69825766842421),(26,7379521881134630494280),(27,108),(28,36876591371252581406228503),(29,3578997139462407987212),(30,66498041382307400399355948),(31,864793391559770144),(32,7121285486749557268641),(33,13423403111),(34,14362927207),(35,7416050515033291169815),(40,855786744947417229),(41,56628808704041),(43,1153040265621274720),(45,869295344738705460),(46,454916892235472920),(47,31133566484728744641896473),(48,1053954475541356596),(49,2576158205553331286055836241551401),(50,100065759207478),(51,77380034168475377247715372),(52,497709931131966404324563091500),(53,92919537909856),(54,864793393237852213),(55,1765480879226282000),(57,8154433776309922422881),(58,4021845124963602341941),(59,10201276468),(60,515043811359191457726523973676),(61,89070441603097),(63,905332388095271008),(64,450613),(65,9731940396),(66,2576158207063972006700763765219350),(67,9463439404),(68,869296443176157224),(69,13758472236),(70,127556637737062),(71,105564390883353),(72,1220755),(73,69825498636343),(74,864793393842290784),(75,14610042008051426533401),(76,71938096872088344611569708),(77,7084387449367006019637),(78,38387305941917050518102032),(79,130857454321766),(80,1062942430523858988),(81,3800484172986658922520),(82,55617339782617703566205001),(83,258645673134417442709604253986548095721516),(84,1071984267951915110),(85,684629060533714968),(86,95043827597866265205142410061897157710224954306478084),(87,1058451474071994421),(88,11678236816),(90,4056952394469038575327942902734900),(92,574463724614227013619386826888),(93,7047498509903419613228),(94,31435318265738588806365201),(97,972895729294237792),(102,83571407069208),(109,1801489334743490581),(110,4362559543),(115,328785315336847385),(118,12953329760),(123,151736094580757),(124,162185079373900),(127,7416419872882415575084),(128,55529699713065),(129,69825766793266),(131,12953329817),(140,5192886183887659348851301582774316),(141,25993897604278162729115652),(142,102815008759955),(143,328785314934104084),(144,64987179260187996836380725),(151,729663412841750553),(152,869295894964732000),(160,477433793545338913),(167,4095654622002202001424),(169,3837386676579804274711),(170,7084405511048878129216),(171,14647120164125271072791),(173,436900846807425041),(175,1253525),(178,120957017686156),(179,572010484828872721),(180,13423026272),(182,2474746157535146716415394144919622),(183,571992890763812888),(185,12550660251),(187,12550627475),(188,14698373275),(189,65288746551240207293907040),(190,1053962173263904920),(194,10805780576),(196,8052366703741283899272020667547652),(197,10805797005),(198,572010482681241625),(199,12953501750),(201,12885426217),(205,120957017735316),(208,460566893770448137404321660972),(209,1810528),(213,48932629938201),(216,891813342875525219),(219,495452590436966473),(220,4353931536691911606319),(226,1810651),(228,5963320608758734235036160794886178),(235,128657491853511),(242,21103969179240051724075367262471766036),(244,12953329823),(246,69827176546398),(252,12953329809),(253,486445941273698309),(254,12886278208),(255,1837535724955205722),(259,106115422756908),(260,172883715272957970601425144729415633281040),(265,970583378696047932070993559640),(266,574464024742419781414476505113),(267,160630891546948053393114602613965475487760),(268,1153027619828457516),(275,122060220735638),(280,990902431893364832),(283,819724959357976638),(292,990912327095419028),(295,468429891416006692),(298,69826371133527),(304,7084238822330750910504),(307,10846969271807239315490),(308,443777057987330707907093976387748037460002),(310,96218610196582),(311,100616656707686),(312,11678261344),(314,454916893577797685),(318,391843407506751513),(323,58337423065901253399879700),(329,106115422863504),(330,131402444882016),(332,45944715740591253635981364),(337,13490462816),(346,102816082649132),(347,1071986469458272300),(348,102815814148140),(349,129205167022124),(351,572022030372397118),(352,128106594902118),(353,56221544649710708374732844),(358,21103969179240354066210741961038741520),(365,15637749862),(368,1062946280492531756),(370,1062946280492335148),(372,1062946280089681964),(374,4685927894022678290472),(377,7121285486197787639852),(382,1967594299905833852116760302698521),(385,58035339193981577246277676),(394,112710680477740),(400,240188780625039931406190739486),(403,1153027620231053408),(406,1765464384605634593),(408,106114751733804),(409,141300130111585),(410,11879653420),(412,12953460780),(417,1810637),(433,9445804951657180807212),(436,106115624206432),(457,572022031244861531),(460,314467599763850286837285593114),(466,12550692908),(468,118760410390624),(477,531457195314110505),(478,990879888885030956),(481,572022030372134943),(485,6899843481523119243365),(489,69823350890549),(490,869299193969451110),(500,7121298996997743968300),(503,70124191552760394246045740),(504,7084410011900531949695),(513,1157531219388579990),(514,531485786106380338),(516,129203959021670),(525,108312768168068),(526,109412279795844),(531,1044953324540182630),(538,179226167279687),(539,990894733097336979),(540,179227241136199),(541,837761896446230586),(542,14362935495),(543,3837377671029682757637),(544,990910678700392596),(546,21103969179243074370800930443997315144),(553,10872856628),(556,3579091737044815364113),(559,117660629778457),(560,16040452198),(568,222658218901580),(569,1416241616779893615192824942443187785156599833),(572,21103969149531909112633965169216962576),(574,35738087776296),(575,2150158270166100473065945606504478),(578,8117540284307367256097),(581,2393586807954839114369714738503750),(584,633891798155496993303128965172),(586,761192454027657268),(591,57430876306708206197719084),(593,60480052568134),(598,217710416576588),(601,38387896309796549945917471),(602,574442565386721367666364702745),(603,574470677118281418454619693100),(609,3542139695506580029456),(613,14027432032),(615,14027399264),(618,14026940512),(621,1053963822531018776),(625,11745435750),(626,12214337590),(636,119990389093255471486795829),(651,77379370009135779463561312),(654,3837359656632313913361),(657,14564384864),(661,105563317854232),(663,14564270176),(664,14563876960),(666,15906725932),(676,684629060869259288),(683,14832853088),(685,14832738400),(699,122610245099616),(709,360328107062009881),(716,106115422830736),(725,141302210764896),(727,141301808111712),(729,8191345279406278180960),(737,1053962173263577153),(748,108863933456486),(750,436900847076179985),(755,129205368479788),(757,6899875010021461950508),(759,7121285486198257819692),(767,106114751643692),(772,95668317397088),(808,842266049990410284),(809,129205166456876),(813,549494686386561077),(817,53199008586589874149933100),(819,224307486343244),(851,55617339971801877559967788),(858,106115422871596),(867,3837319124235667931153),(868,9445804952204318916652),(879,17248559200),(882,213862125879372),(884,3320567072149536391172),(885,218255339962372),(886,216061149134924),(887,220459195646028),(888,3911115109377417396240),(890,118210989703264),(892,9445795929614049419308),(895,77378373740823016268103724),(896,477434343301267532),(906,9445804952206936621100),(908,3252503),(919,3350821),(923,3350823),(929,3350833),(937,3252549),(940,3252551),(943,4095654622005155168302),(961,756693807639068712),(975,89070240825396),(977,864780198695960640),(981,828762947690086502),(983,855785096552456294),(985,453137137139603599034868752457),(986,855784545856962662),(1000,4685927911613991731216),(1005,69825297080375),(1018,69826370822199),(1020,454892702778204165),(1032,436889297707253777),(1043,106115691405456),(1045,3800452665933491224649),(1073,837758600931737658),(1091,986391133604241540),(1096,172883715516359266454637735780497504747524),(1098,62870636635070970534658181),(1099,3542202739855123136536),(1111,855784545856987280),(1112,38387305887873854989656080),(1114,257522056869060610790890029060),(1122,122060220735590),(1126,396351403905458184),(1129,106115691372688),(1136,884795),(1140,3911115109376611991556),(1142,3959857188),(1150,3959857172),(1164,1941725),(1173,100065961246871),(1194,56631627382820),(1196,753723),(1198,534855083523274103454310801556),(1201,572022031244599351),(1203,12550619199),(1213,2576140874392781290742434960359449),(1225,218256615301124),(1231,257520848017082000808675057681),(1232,69822948237334),(1234,128657491828933),(1239,10846928735012479344649),(1240,1040492),(1247,571992890763812890),(1250,4353931535042644164655),(1251,761200156850913382),(1255,574459795568361208039364018278),(1258,572004985391734809),(1265,119859250946199),(1267,3911115109379162546180),(1268,6161744002556537618502),(1274,90713266470932),(1288,495452590638030889),(1297,463926292795432998),(1303,3691421732),(1318,69826907979838),(1322,1071965574308085862),(1329,1040476),(1345,7121303500597303394344),(1346,65289926931165897587875893),(1347,69826908110910),(1357,55529028624425),(1363,7181475932),(1370,8523595838),(1386,57430765657765662059315344),(1389,328789163828871193),(1393,118761685827679),(1394,1004372544080232510),(1399,69822948237350),(1403,8523710556),(1404,486445941139087396),(1420,999917878961954963),(1425,69825834000446),(1432,129204898570342),(1433,7969898771131109802080),(1438,1783474932475453458),(1440,11275640979),(1441,1053962173263855674),(1448,128657491853364),(1449,3837377653436489867269),(1453,463926291654434857),(1455,38387305919409498815537198),(1466,1053962173263708200),(1476,468400752277372933),(1481,680091924392255496),(1484,53330676416537),(1492,3837377657284981891077),(1500,35736879570961),(1502,4686022466316049661978),(1504,572022030170857531),(1505,69825297129531),(1506,5638727773255976118991888419274760),(1511,69823350825001),(1517,4095654622005155168305),(1530,572024229194113079),(1538,38387305919409498479984711),(1544,69825498456095),(1547,31435318297265438351237145),(1573,53330676359185),(1574,968374536876777616),(1576,3914960668636651497293875316981847),(1583,1053962173263577112),(1601,122060220735686),(1622,7416419880578258722952),(1625,876645),(1626,454892702174224403),(1642,572024229798092847),(1646,8560118009301034123397),(1651,69826908110942),(1668,3837377684774920298501),(1687,688321261383786147337877004296),(1697,572024230804963375),(1699,314473646569893875051563532364),(1706,54168251868404479359304285120224337928),(1717,531454995149824019),(1729,91813382119446),(1745,119307279974452),(1815,69825834000443)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2287146 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2d401880a710ed 0x16f4295802f08be 0x29e00c8095000e 0x24642a6839b0cc5) (w 0x135406287150232 0x1b0c05886410ac2 0xe9c1f183e1150e 0x1a740158095014e)) (q (w 0x10c2de802f066a 0x1c34480190bf2 0x135415b8c4c816b 0x5f4320853506c6) (w 0x140c2b0857703da 0x148c02b80c30a12 0x11e205fc007005e 0x76466a8bc11966))) (q (q (w 0x117c41a803f106e 0x16f400386890d3a 0x14ac03680190bf2 0x11e410b40c3800e) (w 0x19bc25c844d00aa 0x122c57b862d0c66 0x6dc02ac6410c86 0x20dc41d8cd50866)) (q (w 0x16f4006869d08be 0x642fc80070d12 0x6dc17d8054818b 0xc443b84331446) (w 0x2d405f845f018a 0x642de85f90086 0x1a2401783350d3a 0x156003852b001a)))) (q (q (q (w 0x4ac58c829915c9 0x68c25b841d016b 0x20dc01f802b0796 0x1a2419a869d0032) (w 0x9bc01782db000e 0xae29181d100aa 0x118404cc3e10131 0x2fe017806d04e2)) (q (w 0xac21e829514a9 0x9bc0178335017e 0x145a015c01f00aa 0x148c02b817d0aae) (w 0x31621e85d880af 0x154598802b00ae 0xf84138402b803e 0x16ac2818095014e))) (q (q (w 0x20da02ac0430b5e 0x1c0368835075e 0xc542f5807a80af 0x20dc2f3817d0116) (w 0xe9c003852b005e 0x3bc18a817c80f7 0x1ec01881e50bce 0x29346a183a700ae)) (q (w 0x140c08485610aee 0x1a7401785230a12 0x1a24295800d0086 0x5b202ac055000e) (w 0x20ec21981b70c86 0x1a242de800d0d3a 0x15e00c85f9000e 0x13ec26c811108fd))))) (q (q (q (q (w 0x10cc3448a4d1056 0x2f44c9803880f7 0x1ec2b68479095a 0x190c2458af70c66) (w 0x6dc68484330c8a 0x117c02b803110ee 0x17e402a80c30722 0x1a2434e80190b7a)) (q (w 0xd84003852b001a 0x12dc05a879e8073 0x38bc41a86510346 0x1a2434e802f106e) (w 0x156291826f000e 0x12dc3d18091086d 0x2fc03686510346 0xcd429180550062))) (q (q (w 0xbc16d80070a56 0xac01c80c504de 0xae00f802f066a 0x20d441980dd106d) (w 0x44c042403980da 0x21f44268433036e 0x36006868910ee 0xd1c13e82510119)) (q (w 0x14ac16d8837109a 0xed410a4055800e 0x14ac22f805500ca 0x15616d843d000e) (w 0x1424542892b12cd 0x1c34e8837109a 0x2b8c5fa407b8a46 0x1a7401c807b00ca)))) (q (q (q (w 0x21600380430a46 0x107426a80831129 0x138c0bb81730162 0x2a1403d83a70742) (w 0x1a7441b884d00d6 0x1c01c86510a46 0xe60178335010a 0x19040848d83013d)) (q (w 0xed42b08a870a0e 0x1a7401c806517ea 0xb6c29180070d12 0x15c22f4039810a) (w 0x642de800d0062 0xe402a80070a56 0x2692006c01f0056 0x14bc641845d0aee))) (q (q (w 0x9c413580988057 0x1b0c32085610b66 0x1a2434e802f150e 0xe9420e4039800e) (w 0x9441bf84b70256 0x179c01584310bca 0x2184015c039074e 0xcd441b81a30066)) (q (w 0x133c0038689005e 0x17e42de86130a5e 0x2f0a02ac0190dea 0xfe41a803f090a) (w 0x15401881a30056 0x14ac344802f066a 0x184c29784cf000e 0x6437a85f90b7a)))))) (q (q (q (q (q (w 0x15b407c82668057 0x2a1c2f186bf041a 0x18bc319866d0c82 0x107c4aa85cf0c5a) (w 0x16f42fc804508ba 0x1c344869d0032 0x12dc1d38154808b 0x1b432881a30072)) (q (w 0x21f4022826f106e 0x14bc267802f066a 0x3401583610c26 0x5dc4b34055803e) (w 0x194425b812f0072 0x9bc71788350346 0x1540188841008a 0xbc19a83610056))) (q (q (w 0x133c003801f0a56 0xae00686130a5e 0xbc019806910c1 0xe641b8019000e) (w 0x7ec29d848f13cd 0x19b431686af0b9e 0xed454386410c86 0x1a2434e806517ea)) (q (w 0x1c00c85f90b7a 0xcd437a8039008b 0x184c2678443005e 0x2184017806880ab) (w 0x21f4003884d13aa 0x6ac1da84b480af 0x14ac018845f00ca 0xac02a8057008a)))) (q (q (q (w 0x3422184cf0c26 0x7c01783350a56 0x107c1d4400d800e 0x178432184790d8e) (w 0x1a2434e8433014a 0x6428a86050a62 0x1184054402b800e 0xbac135802b05b6)) (q (w 0x14c443b815f02f6 0x13b421e81b1070a 0x225a015c0190026 0x288c0db82fb0d7a) (w 0x1c00c8035014a 0x17641c28013026a 0x6421e81b10056 0x3400984ed003e))) (q (q (w 0x32b405c8b328027 0x4c309807101fe 0x14c40178335070a 0x5a40064013801a) (w 0x88c4f482a08057 0xd62de85f912aa 0x221c27183f10741 0x20d4329811d16a2)) (q (w 0x106c214849508fa 0x4c01c803507de 0x1a2403f8431083e 0x184c00c8007003e) (w 0x2ccc215802f066a 0x34015853100e2 0x5c30480788027 0x3ec00980af09c6))))) (q (q (q (q (w 0x10ac01a83ef0836 0x2ccc218841f0852 0x133c309807100fe 0x1a2400685310056) (w 0x1c00c8335003e 0x2a0c193400d805e 0x3400c87ff0066 0x1b7c0178339000e)) (q (w 0xcc37f88028027 0x1c00c87ff071a 0xce436f8013005e 0xfe2009c00d005e) (w 0x2f0c53186330282 0x1c00c88e1075e 0x1f04009808e802f 0x7e0b48013801a))) (q (q (w 0xae00688050546 0x2ec29c85e716e9 0x2004401801b0852 0x6143178633069a) (w 0xf4c0b7824f0752 0x6401789b10206 0x7c2978443000e 0x343ff8013026a)) (q (w 0xbb4003401b8056 0x156c00740358032 0x9244d2400f8aae 0x200c0af83a9030a) (w 0x3c009852f006a 0x6400d85f9015e 0x1c1f9800d0ffe 0x106a006c01f0056)))) (q (q (q (w 0x13ac0cd808702ee 0x25a007c3a502ca 0x47c68482ef1326 0x1a0c0178adb01ce) (w 0xd7400c86070472 0x4c2009c0190472 0xbc19c80ed071a 0xda200dc00d04f6)) (q (w 0x20c469401f879e 0x1b7c077832702ca 0x3400f88650026 0x68c017833901da) (w 0x4c00f87c88027 0x23b401783390036 0xa8c00c800d0472 0x1b7c24884148027))) (q (q (w 0x1c0d180ed0672 0x5a2009c013005e 0x4e00981a30462 0x1a241e08645150d) (w 0x4c0c9800c8037 0x269460b883a803f 0x22c26584a5083e 0xee42f384c30b86)) (q (w 0x14ec41a8ab5074e 0x18cc38080170a72 0x298c6598bb90c5a 0x68c01789b1179e) (w 0x4c003852b0c0e 0x3400f810100ee 0x26fc01f40178032 0x110c267816b0876))))))) (q (q (q (q (q (q (w 0x9ec0b4819b001e 0x340038019003e 0x5c0af81850a62 0x36009802f0346) (w 0x1a009c6b50525 0x20c009401794c6 0xfcc04984e48027 0x6200fc00d000e)) (q (w 0x368c007402b9536 0x41c01780170a9e 0x188c031403582be 0x5ac41a8bbd0fea) (w 0x5c2a785530336 0x1a740838689006a 0xac0af800d000e 0x7e00f83f309ca))) (q (q (w 0x103a015c34309b5 0x5e462f4035807a 0xac10380348073 0xe343e483390ca6) (w 0x9ec01780330156 0x7c3e280070032 0xe1c136895c803f 0x75c32988030812)) (q (w 0x153c0e2807312b2 0x1c293801d0882 0x41c0af8315001a 0x196c44d4035805e) (w 0x6401a880f005a 0x1c34e800d0126 0x2240108840806b 0xd40af81070ffe)))) (q (q (q (w 0x139400680070126 0x109a010c01f07e6 0xb040f481f9138e 0x760068007003a) (w 0xac18a80390335 0x2c4413849e8057 0x194c01581e903f2 0x743e782750f92)) (q (w 0x1f5401783310032 0x2ac003800d0126 0x843e387c10f8a 0xb0a00ec02f003e) (w 0x278c0c387ab1682 0x20c0b28011038a 0x103c1eb88d307b2 0x240af82f30672))) (q (q (w 0x7e01781070706 0xf3c2f382070055 0x643e280330f92 0x1f12010c007005e) (w 0x84077854911fa 0x7400f8021805e 0x6405184e4803b 0x1cc007401f87e6)) (q (w 0x1c42088350a4e 0x57c083802f001a 0x24c0298b5b0862 0x34003801f031e) (w 0x1102007c01d0032 0xb4293804300e6 0x3400387ff1082 0x24c040815f020e))))) (q (q (q (q (w 0x1c006800f031e 0x7c3e2400f803a 0x166200fc00f003a 0x14d415d82e50106) (w 0x62c331402d8662 0x2c441382b50746 0xb401581e903f2 0xcc401987c90a92)) (q (w 0x17e400f87c10f8a 0x642de802f001e 0x682007c007003a 0x7140c3800b002a) (w 0xf6404181650022 0xce420783d711a6 0xe0c00485ef02be 0x84007802f020e))) (q (q (w 0x1441724009801e 0x17fc41380b1056a 0x1392005c1e903f2 0x3e00c83f31536) (w 0x4e103801302c9 0xbc009854f002d 0x1742009c00f106a 0x18bc2df86e90476)) (q (w 0x94c085897b0732 0x26843ed83bb057e 0xbc1df87f515de 0x340c686070a3e) (w 0x5600386890032 0x4c22983a51069 0x24007802f002a 0x15442a988e8801f)))) (q (q (q (w 0x39c32180170452 0x284402f8b531ad6 0x181c049800f04b6 0x1a240048019001a) (w 0x3e1f984e5000e 0x2bdc55386330159 0x34019869d005e 0x1392009c019000e)) (q (w 0x25ea00ac3f30102 0x1fd457787db05f6 0x76003800d0a3e 0x42c5de81571679) (w 0x268400e8623080a 0x1a74344834f0fea 0x76003800d031a 0x35ac13183c506d9))) (q (q (w 0x22d434185c10216 0x1c00c86890ba6 0x141088890803f 0x1a24017801f048a) (w 0x1c00680190d3a 0x3040138148803f 0x98c18f804b06de 0x147c344802f0fa2)) (q (w 0x1c0068019031a 0x271454340218006 0x1c3448021078a 0x9e01481488043) (w 0x8434185d30046 0x646a3851f003e 0x3400386890d3a 0x1d0c39b872f095a)))))) (q (q (q (q (q (w 0x1474104401f8cce 0x1d6421c801f004a 0x12b42c985950ea6 0x1a2401b862f1a8e) (w 0x64049869d0a3e 0x5c2a88553000e 0x1654037401f801a 0x86006800703b6)) (q (w 0xa60ab80db0285 0x2c18a80610335 0x20ea005c8350ca6 0x2c0778143008e) (w 0x18b43178d470b2a 0x7400f8605006e 0x5c2a785510aa6 0x1a7428f8689005e))) (q (q (w 0x54003800d0032 0x2e1f98009001e 0x54c4aa8023028d 0x24c28f8435004a) (w 0x642fc8007001a 0x13c0138954801f 0xd4c375800f0846 0x84014868706a2)) (q (w 0x12b437687530eb2 0x1a7428f86890dde 0x642de80070126 0x3e00685530aa2) (w 0x5a00accb30031 0x240058015001e 0x3ac201400b831e 0x114c3cf80830022)))) (q (q (q (w 0x273c66e88d3080e 0x1a2413787af05b6 0xe0410c8331000e 0x1041f4400f805e) (w 0x722008c381079e 0x204422c80f7180a 0x7a456a81090286 0x1c4c39a88d307d2)) (q (w 0x1bbc23880b303b6 0xe041b0802f0de2 0x1a24004800d0a3e 0x7600c85bd000e) (w 0x6c1e185510aa6 0xbc0088835002a 0x1a2400687ff00b6 0x7441f4401f800e))) (q (q (w 0x159415f859d074e 0x86006802f000e 0x7c57b8633003a 0x20d41e1801b002a) (w 0x1ffc02d800f0022 0x3428f86890032 0xbc003869d0012 0x3bc1de400f8016)) (q (w 0xf5414388d3080e 0x147c01783810432 0x2314407401b801a 0x3400385610ace) (w 0x1d46a3801d9012 0x1a7434480190c5e 0x342a98551000e 0x153c00d89b1003f))))) (q (q (q (q (w 0x1c004800f0016 0xd0c0e28b428047 0xbc008801b1662 0x1c00e84448037) (w 0x10fc3fc401d801a 0x21c15c8782804b 0x27d2013c2e905c2 0x34c0788027069a)) (q (w 0x7430280250026 0x18cc19c801b1006 0x8c3578aa70c5a 0x2c01783f30066) (w 0x1a7428f86890032 0x1c0068009001e 0x1d427c84ac8037 0x1c34e80190c5e))) (q (q (w 0x7600685530aa2 0x1c2fc869d0d62 0x342413440238032 0x218a001c5bd0006) (w 0x124043812d0d4e 0x10c40a282e90a16 0xd740e480e10446 0x34c00280f10d0e)) (q (w 0x158400180131326 0x21ac39b87590426 0x31440ff84ad0dda 0x147c1c080110042) (w 0x1a242fc83390066 0x18b4553802f0b7a 0xd8401186af0c66 0x34004869d07e6)))) (q (q (q (w 0x9a002c019000e 0x34c078835d0446 0x159c00180131326 0x1bb439b87590426) (w 0xce428f81ff095a 0x18cc3168aa7005e 0x1a741f980230d5e 0x1a242fc80331006)) (q (w 0x64003800d0012 0x15942ee82cc8007 0x8c25980050006 0x64007801b0066) (w 0x1a24005836107e6 0x1a74004800d0a3e 0x1345e24003800e 0x231441d40018002))) (q (q (w 0x10e42c580059082 0x342b085670b26 0x12b43ac8d47000e 0x154400386890d3a) (w 0x64659800d0aa6 0x1d646aa82fc801f 0x14256805908e6 0xbc2b085670aca)) (q (w 0x6400686070a3e 0x17740a74011800e 0x18cc00881ed1a86 0x3c3578aa70966) (w 0x64006869d0a3e 0x2e4a007c0070d12 0x89c4aa8259135e 0x301441d84250bca)))))))) (q (q (q (q (q (q (w 0x16f434486070a3e 0x159c42085610032 0x51a008c007001a 0x4402c811f0236) (w 0x1c6c3a787350002 0x147c37786e508e2 0x1c006856b0ace 0x61b0800d0b2a)) (q (w 0x1345d488cd0641 0x34303851f005e 0x38c34340118032 0xae441a8355072e) (w 0xba417080870f3e 0xab42e780d30c5a 0x2554111822911d2 0x1c34e8689005e))) (q (q (w 0x1cec00c85bd0c0e 0x342a9855108e2 0x1bc40ad803a8037 0x6c4f38059119a) (w 0x29346a1801100fa 0x5437286fd0002 0xce434e85510aa6 0x1c34483f3001e)) (q (w 0xbc004800d0a3e 0x7457c4001802e 0x3e00c86070472 0x1bc45d482ef16a5) (w 0x267c0098633059a 0x3c3578aa70966 0x411c8cb511da 0xd841f980030c0e)))) (q (q (q (w 0x147c34480190016 0x1c34e8009001a 0x339c2b080048003 0xbc364864104aa) (w 0xe0038689001a 0x2132002c62d0ffe 0x2132004c0310102 0x10e428e82091162)) (q (w 0x7b41c984ad0eb2 0x1b243208a8704aa 0x1a740068689005e 0x1ffc00c8605000e) (w 0x18bc3198009000a 0x1631680010032 0x190441b89631065 0x1a2401787ff0d92))) (q (q (w 0x4003800d0666 0x214409088568013 0x1b243208255145e 0x1c0068333005e) (w 0x2c51788008017 0x6431686050b96 0x3e00e8a628017 0x1429580090016)) (q (w 0x1c00683330c5a 0x2f6a002c0370002 0xed41fb8237057e 0x64c34e80311066) (w 0x140038689001a 0x400c86330c5e 0xd4c5c481888013 0x12b40dc825705ee))))) (q (q (q (q (w 0x2a1c15f8bdb0ebe 0x1a240068607076a 0x64319862f000e 0x64004805d1066) (w 0x3400080050326 0x20da002c0071362 0xcb41fc40098002 0xed415f8cd50dda)) (q (w 0x3434480091066 0x18cc31780050d3a 0x339a005c0070032 0x19c32084a3180a) (w 0x1a24006802f10ee 0x18cc317862d000e 0x3c00540118032 0x6400285f9000e))) (q (q (w 0x4244084005806e 0x2a1c1c988b10532 0x1ffc36480030c82 0x18bc3168333005e) (w 0x6434480010c66 0x340048007019a 0x2e24a87fe8007 0x2400283610006)) (q (w 0x312c60887d08007 0x1c00c800d179e 0xe00480030027 0x1c6405b81671a5d) (w 0x12b45cc8c110fa2 0x774319862f0aa2 0x6400680070a3e 0x1ffc37c883a802b)))) (q (q (q (w 0x16742d184b916be 0x147c0ee8cd5002a 0x141b0802f019a 0x1c34e800d0666) (w 0xc004862f0c5a 0xd8400580010032 0x240098009000a 0x4ac05087a28007)) (q (w 0x2a1c1d387b5189a 0x95443e809b0ca2 0x1c344802f0032 0x1184000800d03fa) (w 0x1c19986c90c82 0xbc000800d03fa 0xb8404383028013 0x3c41ae822305d2))) (q (q (w 0x6405680d3069a 0x4316800d000e 0x1ecc130400b805e 0x74684800b0a56) (w 0xd84019809b0022 0x18bc003869d0666 0x7f419a81930c66 0x17e42de802f001a)) (q (w 0x18b400180010012 0x7a004c019000a 0x27453180b3115e 0x18bc0038b23074e) (w 0x34018805d0c66 0x3c003400b8032 0x342fc800a801b 0xc00480310a56)))))) (w 0x400280070032 0x71362 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h28 h30 h33 h56 h58 h60 h62 h64 h94 h106 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2287146 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3982,(R u1 Z5 1),(R u1 Z5 1)⟩,Z802,Z1638,(R u60 Z2656 60)⟩,⟨⟨Z285,(R Z4073 u114 114),Z285,Z285⟩,Z974,(R u101 Z1899 101),(R u57 Z2926 57)⟩,⟨(R u106 Z479 106),(R u71 Z1167 71),Z2214,Z3382⟩,⟨Z644,Z1425,Z2418,Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4004,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z859 u89 89) u113 113),Z1724,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z320 71),Z4109,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1019,(R u101 Z1939 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z523,(R Z1205 u56 56),(R u60 Z2243 60),Z3445⟩,⟨(R Z704 u94 94),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2460 u64 64) u176 176),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4026 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z883,Z1817,Z2806⟩,⟨⟨(R Z360 u136 136),(R Z4147 u114 114),(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1072 u69 69),(R Z2034 u56 56),(R (R Z3233 u64 64) u191 191)⟩,⟨Z559,(R u120 Z1227 120),(R u37 Z2285 37),Z3550⟩,⟨(R u71 Z740 71),Z1568,(R u57 Z2497 57),Z3940⟩⟩,⟨⟨⟨Z178,Z4050,Z178,Z178⟩,(R Z938 u3 3),Z1867,(R u120 Z2897 120)⟩,⟨(R u1 Z402 1),(R Z1124 u94 94),(R u122 (R u106 Z2155 106) 122),(R (R Z3313 u124 124) u126 126)⟩,⟨Z594,Z1341,Z2382,Z3665⟩,⟨(R Z779 u14 14),Z1590,(R Z2615 u179 179),(R Z3961 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3987,(R u65 Z19 65),(R u65 Z19 65)⟩,Z809,Z1650,Z2663⟩,⟨⟨Z292,Z4083,Z292,Z292⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1906 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z493,(R u71 Z1174 71),(R (R Z2220 u105 105) u123 123),Z3388⟩,⟨Z679,(R (R Z1442 u90 90) u124 124),Z2429,Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4009,(R u1 Z43 1),(R u1 Z43 1)⟩,Z868,(R u106 Z1749 106),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z328 71),Z4118,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1023,(R u37 (R u7 Z1962 7) 37),(R u57 Z3118 57)⟩,⟨Z531,(R u120 Z1212 120),Z2254,Z3471⟩,⟨(R u7 Z713 7),Z1554,Z2470,Z3908⟩⟩,⟨⟨⟨Z141,(R Z4033 u90 90),Z141,Z141⟩,Z891,(R Z1839 u164 164),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z367 71),(R Z4157 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1083,Z2050,Z3246⟩,⟨(R (R Z572 u28 28) u140 140),(R u57 Z1242 57),(R u101 Z2311 101),Z3610⟩,⟨(R u71 Z748 71),Z1574,Z2548,Z3944⟩⟩,⟨⟨⟨Z183,Z4055,Z183,Z183⟩,Z947,(R u37 Z1873 37),(R u120 Z2906 120)⟩,⟨(R u65 Z418 65),(R Z1128 u94 94),(R u106 Z2161 106),Z3321⟩,⟨Z598,(R (R Z1362 u28 28) u155 155),Z2389,Z3689⟩,⟨Z787,Z1595,Z2626,(R Z3965 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z819 1),(R Z1654 u94 94),Z2683⟩,⟨⟨(R u7 Z304 7),(R Z4092 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1000,(R u37 Z1911 37),(R u57 Z3010 57)⟩,⟨Z500,Z1183,(R u60 Z2229 60),Z3415⟩,⟨Z687,Z1447,Z2435,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,Z875,Z1765,(R u62 Z2762 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4122,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1049 u5 5),(R u101 (R u71 Z1988 71) 101),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z541,Z1219,(R u106 Z2262 106),Z3500⟩,⟨(R u7 Z720 7),Z1558,Z2482,Z3919⟩⟩,⟨⟨⟨Z157,Z4038,Z157,Z157⟩,Z917,Z1845,(R u120 Z2837 120)⟩,⟨Z386,(R (R Z1102 u30 30) u150 150),Z2055,(R (R Z3259 u123 123) u125 125)⟩,⟨Z577,(R u57 Z1250 57),(R u62 Z2332 62),Z3633⟩,⟨Z758,Z1581,(R (R Z2563 u58 58) u178 178),Z3949⟩⟩,⟨⟨⟨Z187,Z4060,Z187,Z187⟩,Z958,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2910 120)⟩,⟨Z443,(R u7 Z1137 7),Z2183,Z3325⟩,⟨Z626,(R (R Z1366 u28 28) u155 155),Z2404,Z3701⟩,⟨Z794,Z1604,(R (R Z2644 u113 113) u123 123),(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3999 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z833 u145 145),(R Z1658 u94 94),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z315 7),Z4104,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1009,(R u101 Z1933 101),(R u57 Z3014 57)⟩,⟨(R Z514 u3 3),Z1194,(R u60 Z2233 60),Z3425⟩,⟨Z700,(R Z1473 u157 157),Z2450,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4021 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,Z879,(R (R Z1791 u3 3) u33 33),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z341 7),Z4140,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,Z2011,Z3211⟩,⟨Z550,(R u120 Z1223 120),Z2276,Z3519⟩,⟨(R Z728 u143 143),Z1563,Z2486,(R Z3928 u114 114)⟩⟩,⟨⟨⟨Z161,Z4043,Z161,Z161⟩,Z924,Z1852,Z2850⟩,⟨(R u1 Z395 1),Z1108,(R u57 Z2076 57),(R u120 Z3298 120)⟩,⟨Z582,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u106 Z2362 106),Z3645⟩,⟨Z775,Z1585,Z2594,(R Z3954 u114 114)⟩⟩,⟨⟨⟨Z247,Z4068,Z247,Z247⟩,Z969,(R u101 Z1892 101),(R u57 Z2922 57)⟩,⟨Z467,(R u7 Z1146 7),(R Z2194 u171 171),Z3352⟩,⟨Z635,(R (R Z1390 u89 89) u123 123),Z2411,Z3746⟩,⟨Z798,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u60 Z2649 60),(R Z3975 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3983,(R u1 Z6 1),(R u1 Z6 1)⟩,Z803,Z1639,Z2657⟩,⟨⟨Z287,Z4074,Z287,Z287⟩,Z982,(R u101 Z1901 101),(R u57 Z2927 57)⟩,⟨(R u106 Z481 106),(R u71 Z1169 71),(R (R Z2217 u105 105) u123 123),Z3384⟩,⟨(R Z647 u69 69),Z1426,Z2420,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4005,(R u1 Z38 1),(R u1 Z38 1)⟩,Z864,Z1728,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z321 71),Z4113,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1020,(R u101 Z1940 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z525,(R Z1206 u56 56),(R u106 Z2250 106),Z3446⟩,⟨Z705,(R (R Z1497 u94 94) u125 125),(R (R Z2461 u64 64) u176 176),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4027 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z884,Z1818,Z2817⟩,⟨⟨(R u71 Z361 71),Z4148,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1075 u69 69),(R Z2035 u56 56),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z569 u28 28) u140 140),(R u120 Z1228 120),(R u37 Z2287 37),Z3551⟩,⟨(R u71 Z742 71),Z1569,(R u57 Z2499 57),Z3941⟩⟩,⟨⟨⟨Z179,Z4052,Z179,Z179⟩,(R Z940 u3 3),Z1868,(R u120 Z2902 120)⟩,⟨(R u1 Z405 1),Z1125,(R u122 (R u106 Z2157 106) 122),Z3317⟩,⟨Z595,Z1353,Z2383,Z3666⟩,⟨(R Z780 u14 14),Z1591,(R Z2616 u179 179),(R (R Z3962 u14 14) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,Z1651,(R u60 Z2667 60)⟩,⟨⟨Z293,Z4084,Z293,Z293⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1907 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z496,(R u71 Z1175 71),(R (R Z2222 u105 105) u123 123),Z3390⟩,⟨Z680,(R (R Z1443 u90 90) u124 124),Z2430,Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,Z869,(R u106 Z1753 106),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z330 71),Z4119,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1032,(R u37 (R u7 Z1971 7) 37),(R u57 Z3123 57)⟩,⟨Z535,Z1213,Z2256,Z3488⟩,⟨(R u7 Z714 7),Z1555,Z2471,Z3910⟩⟩,⟨⟨⟨Z152,Z4034,Z152,Z152⟩,Z902,(R Z1842 u164 164),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z368 71),Z4161,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1089,(R u120 Z2051 120),Z3247⟩,⟨Z573,(R u57 Z1244 57),(R u101 Z2317 101),Z3612⟩,⟨(R u71 Z749 71),Z1577,Z2554,Z3945⟩⟩,⟨⟨⟨Z184,Z4057,Z184,Z184⟩,Z948,(R u37 Z1879 37),(R u120 Z2907 120)⟩,⟨(R u65 Z424 65),Z1129,(R u106 (R Z2165 u105 105) 106),Z3322⟩,⟨Z599,(R (R Z1363 u28 28) u155 155),Z2392,Z3690⟩,⟨Z788,Z1597,(R (R Z2641 u113 113) u123 123),(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3993 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z821 1),(R Z1655 u94 94),(R u120 Z2692 120)⟩,⟨⟨(R u7 Z305 7),Z4094,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1004,(R u37 Z1913 37),(R u57 Z3011 57)⟩,⟨Z503,Z1184,Z2230,Z3417⟩,⟨Z693,(R (R Z1469 u30 30) u157 157),Z2437,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4017 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,Z876,Z1773,(R u62 Z2770 62)⟩,⟨⟨Z334,Z4123,Z334,Z334⟩,Z1050,(R u101 (R u71 Z1997 71) 101),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z545,Z1220,(R u106 Z2264 106),Z3501⟩,⟨(R u7 Z722 7),Z1559,Z2483,Z3920⟩⟩,⟨⟨⟨Z158,Z4039,Z158,Z158⟩,Z919,Z1846,(R u120 Z2839 120)⟩,⟨Z387,Z1103,(R u120 Z2056 120),(R (R Z3260 u123 123) u125 125)⟩,⟨Z579,(R u57 Z1251 57),(R u62 Z2343 62),Z3635⟩,⟨Z764,Z1582,(R (R Z2565 u58 58) u178 178),Z3950⟩⟩,⟨⟨⟨Z188,Z4064,Z188,Z188⟩,Z961,(R u101 Z1889 101),(R u120 Z2911 120)⟩,⟨Z454,(R u7 Z1139 7),Z2185,Z3327⟩,⟨Z628,Z1384,Z2406,Z3703⟩,⟨Z795,Z1606,(R Z2645 u123 123),(R Z3972 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4000,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z840 65),(R u101 (R u65 Z1692 65) 101),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z316 7),Z4106,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1011,(R u101 Z1934 101),(R u57 Z3015 57)⟩,⟨(R Z519 u3 3),Z1196,(R u60 Z2240 60),Z3427⟩,⟨(R Z701 u94 94),Z1487,(R (R Z2456 u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4022 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,Z880,Z1799,(R u120 Z2783 120)⟩,⟨⟨(R u7 Z342 7),(R Z4141 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1058,Z2022,Z3226⟩,⟨Z551,(R u120 Z1224 120),(R u37 Z2278 37),Z3524⟩,⟨(R u71 Z733 71),Z1564,Z2487,Z3930⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4044 u114 114),(R Z162 u3 3),(R Z162 u3 3)⟩,Z926,Z1857,(R u120 Z2890 120)⟩,⟨(R u1 Z396 1),Z1109,(R u57 Z2080 57),(R u120 Z3299 120)⟩,⟨Z591,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u106 Z2366 106),Z3651⟩,⟨Z776,Z1586,Z2600,Z3955⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4069,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z970,(R u101 Z1895 101),(R u57 Z2923 57)⟩,⟨(R u106 Z470 106),(R u7 Z1148 7),(R Z2195 u171 171),Z3353⟩,⟨Z637,(R (R Z1391 u89 89) u123 123),Z2412,Z3749⟩,⟨Z799,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2650,(R Z3979 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3984,(R u1 Z15 1),(R u1 Z15 1)⟩,Z804,Z1641,(R u60 Z2661 60)⟩,⟨⟨Z289,Z4078,Z289,Z289⟩,(R (R Z991 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57)⟩,⟨(R u106 Z484 106),(R u71 Z1171 71),(R Z2218 u105 105),Z3385⟩,⟨(R Z649 u69 69),Z1428,Z2424,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,Z865,(R (R Z1734 u33 33) u42 42),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z322 71),Z4116,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1021,Z1957,(R u57 Z3116 57)⟩,⟨Z526,Z1209,(R u106 Z2251 106),Z3449⟩,⟨(R u7 Z707 7),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2466,(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4028 u90 90) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z885,Z1819,Z2824⟩,⟨⟨(R u71 Z362 71),Z4152,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1076,Z2048,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z570 u28 28) u140 140),Z1229,(R u37 Z2290 37),Z3608⟩,⟨(R u71 Z745 71),Z1571,(R u57 Z2503 57),(R Z3942 u90 90)⟩⟩,⟨⟨⟨Z181,Z4053,Z181,Z181⟩,(R Z943 u3 3),Z1869,(R u120 Z2903 120)⟩,⟨(R Z410 u137 137),(R Z1126 u94 94),(R u122 (R u106 Z2159 106) 122),Z3318⟩,⟨Z596,Z1355,Z2385,Z3668⟩,⟨(R Z782 u14 14),Z1592,(R Z2618 u179 179),(R Z3963 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3989,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z814 1),Z1652,(R u120 Z2679 120)⟩,⟨⟨(R Z296 u69 69),Z4088,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1908 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z497,Z1177,Z2223,Z3412⟩,⟨Z682,(R (R Z1444 u90 90) u124 124),Z2432,Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4011 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,Z871,(R u106 Z1756 106),Z2753⟩,⟨⟨(R u71 Z331 71),(R Z4120 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),(R u62 Z3166 62)⟩,⟨Z538,(R u120 Z1215 120),Z2258,Z3489⟩,⟨(R u7 Z716 7),Z1556,Z2479,Z3914⟩⟩,⟨⟨⟨Z155,Z4035,Z155,Z155⟩,(R (R Z914 u90 90) u114 114),(R Z1843 u164 164),(R u120 Z2834 120)⟩,⟨(R u71 Z369 71),(R (R Z1097 u30 30) u150 150),(R u120 Z2053 120),Z3257⟩,⟨Z574,(R u57 Z1245 57),(R (R Z2325 u105 105) u125 125),Z3613⟩,⟨(R u71 Z751 71),Z1579,Z2560,Z3947⟩⟩,⟨⟨⟨Z185,Z4058,Z185,Z185⟩,Z950,(R u37 Z1880 37),(R u120 Z2908 120)⟩,⟨(R (R Z436 u89 89) u105 105),(R u7 Z1132 7),Z2170,Z3323⟩,⟨(R (R Z621 u5 5) u14 14),(R (R Z1364 u28 28) u155 155),Z2394,Z3691⟩,⟨Z790,Z1598,(R (R Z2642 u113 113) u123 123),(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z823 1),(R Z1656 u94 94),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u7 Z306 7),Z4102,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1006,(R u37 Z1915 37),(R u57 Z3012 57)⟩,⟨Z509,Z1187,(R u60 Z2231 60),Z3420⟩,⟨Z696,(R (R Z1470 u30 30) u157 157),Z2439,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4018 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,Z877,(R (R Z1787 u3 3) u33 33),(R u62 Z2771 62)⟩,⟨⟨(R u7 Z339 7),Z4130,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1051,(R u101 (R u71 Z1999 71) 101),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z546,(R u120 Z1221 120),Z2267,Z3505⟩,⟨(R u7 Z723 7),Z1560,Z2484,Z3924⟩⟩,⟨⟨⟨Z159,Z4040,Z159,Z159⟩,Z921,Z1847,(R u120 Z2841 120)⟩,⟨(R u1 Z389 1),Z1105,(R u120 Z2057 120),(R Z3262 u123 123)⟩,⟨Z580,(R u57 Z1254 57),(R (R Z2351 u14 14) u42 42),Z3641⟩,⟨Z765,Z1583,(R (R Z2566 u58 58) u178 178),Z3952⟩⟩,⟨⟨⟨Z189,Z4066,Z189,Z189⟩,Z964,(R u101 Z1890 101),(R u57 Z2919 57)⟩,⟨(R (R Z462 u14 14) u42 42),(R u7 Z1143 7),(R Z2191 u171 171),Z3328⟩,⟨Z629,(R Z1388 u89 89),Z2408,Z3742⟩,⟨Z796,Z1614,(R (R Z2646 u113 113) u123 123),(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4001,Z35,Z35⟩,(R u65 Z843 65),(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4107,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1017,(R u101 Z1937 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z520,Z1199,Z2241,Z3430⟩,⟨(R Z702 u94 94),(R (R Z1494 u89 89) u94 94),(R (R Z2458 u64 64) u176 176),Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4023 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,Z881,Z1813,(R u120 Z2795 120)⟩,⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1064,Z2026,Z3231⟩,⟨Z553,Z1225,(R u37 Z2281 37),Z3545⟩,⟨(R u71 Z736 71),Z1565,(R u57 Z2490 57),Z3938⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4045,(R Z163 u3 3),(R Z163 u3 3)⟩,Z932,Z1865,(R u120 Z2893 120)⟩,⟨(R u1 Z398 1),Z1121,(R (R Z2086 u33 33) u42 42),Z3300⟩,⟨Z592,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2368 106),Z3661⟩,⟨Z777,Z1588,Z2606,Z3959⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4071,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z971,(R u101 Z1896 101),(R u57 Z2924 57)⟩,⟨(R u106 Z473 106),(R u7 Z1149 7),Z2201,Z3372⟩,⟨Z638,(R Z1392 u123 123),Z2414,Z3752⟩,⟨Z800,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2651,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3986,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z808,Z1642,(R u60 Z2662 60)⟩,⟨⟨Z290,Z4080,Z290,Z290⟩,(R (R Z992 u28 28) u148 148),Z1905,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z487 u90 90),(R u71 Z1172 71),(R (R Z2219 u105 105) u123 123),Z3386⟩,⟨(R Z651 u69 69),Z1437,Z2427,Z3810⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4007,(R u1 Z40 1),(R u1 Z40 1)⟩,Z866,(R (R Z1737 u33 33) u42 42),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z327 71),Z4117,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1022,Z1958,(R u57 Z3117 57)⟩,⟨Z529,Z1210,(R u106 Z2253 106),Z3469⟩,⟨(R u7 Z710 7),Z1553,Z2469,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4029 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z887,Z1822,(R Z2829 u56 56)⟩,⟨⟨(R u71 Z365 71),(R Z4153 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1080,(R u120 Z2049 120),(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z571 u28 28) u140 140),(R u57 Z1239 57),(R u101 Z2304 101),Z3609⟩,⟨(R u71 Z746 71),Z1572,(R Z2511 u33 33),Z3943⟩⟩,⟨⟨⟨Z182,Z4054,Z182,Z182⟩,Z945,Z1870,(R u120 Z2904 120)⟩,⟨(R u65 Z415 65),(R Z1127 u94 94),(R u122 (R u106 Z2160 106) 122),Z3319⟩,⟨Z597,Z1358,Z2388,Z3670⟩,⟨Z785,Z1594,(R Z2619 u179 179),(R Z3964 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z817 1),(R Z1653 u94 94),(R u120 Z2680 120)⟩,⟨⟨(R Z298 u69 69),Z4090,(R Z298 u69 69),(R Z298 u69 69)⟩,Z999,(R u37 Z1910 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z499,Z1182,Z2228,Z3413⟩,⟨Z683,(R (R Z1446 u90 90) u124 124),Z2434,Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4012,(R u65 Z63 65),(R u65 Z63 65)⟩,Z873,(R Z1761 u114 114),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z332 71),(R Z4121 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1047 u5 5),(R u37 (R u7 Z1974 7) 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z540,(R u120 Z1217 120),(R u106 Z2260 106),Z3496⟩,⟨(R u7 Z719 7),Z1557,Z2480,Z3916⟩⟩,⟨⟨⟨Z156,Z4037,Z156,Z156⟩,(R (R Z915 u90 90) u114 114),(R Z1844 u164 164),(R u120 Z2836 120)⟩,⟨(R u71 Z370 71),(R (R Z1098 u30 30) u150 150),(R u120 Z2054 120),(R (R Z3258 u123 123) u125 125)⟩,⟨Z575,(R u57 Z1248 57),Z2329,Z3632⟩,⟨Z754,Z1580,(R (R Z2562 u58 58) u178 178),Z3948⟩⟩,⟨⟨⟨Z186,(R Z4059 u114 114),Z186,Z186⟩,Z952,(R u37 Z1885 37),(R u120 Z2909 120)⟩,⟨Z440,(R u7 Z1135 7),Z2181,Z3324⟩,⟨(R (R Z623 u5 5) u14 14),(R (R Z1365 u28 28) u155 155),Z2401,Z3696⟩,⟨Z791,Z1603,(R Z2643 u113 113),(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z825 1),Z1657,Z2700⟩,⟨⟨(R u7 Z314 7),Z4103,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1008,(R u101 Z1932 101),(R u57 Z3013 57)⟩,⟨Z512,Z1193,Z2232,Z3424⟩,⟨(R Z699 u94 94),(R (R Z1472 u30 30) u157 157),Z2448,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4019 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,Z878,(R (R Z1788 u3 3) u33 33),(R u62 Z2773 62)⟩,⟨⟨(R u7 Z340 7),Z4131,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1053,(R u101 (R u71 Z2000 71) 101),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z547,Z1222,(R Z2274 u124 124),Z3506⟩,⟨(R u7 Z725 7),Z1562,Z2485,Z3926⟩⟩,⟨⟨⟨Z160,Z4042,Z160,Z160⟩,Z922,Z1848,Z2843⟩,⟨(R u1 Z392 1),Z1106,Z2059,(R (R Z3263 u123 123) u125 125)⟩,⟨Z581,Z1296,(R u106 Z2356 106),Z3644⟩,⟨Z768,Z1584,(R (R Z2567 u58 58) u178 178),Z3953⟩⟩,⟨⟨⟨Z190,Z4067,Z190,Z190⟩,Z966,(R u101 Z1891 101),(R u57 Z2920 57)⟩,⟨(R (R Z465 u14 14) u42 42),(R u7 Z1145 7),(R Z2193 u171 171),Z3351⟩,⟨Z631,(R (R Z1389 u89 89) u123 123),Z2409,Z3745⟩,⟨Z797,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2647,(R (R Z3974 u14 14) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4002,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z849 65),Z1712,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z319 71),(R Z4108 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1018,(R u101 Z1938 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z522,(R Z1204 u56 56),(R u60 Z2242 60),Z3443⟩,⟨(R Z703 u94 94),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2459 u64 64) u176 176),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z87,(R Z4024 u90 90),Z87,Z87⟩,Z882,Z1814,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u7 Z344 7),Z4146,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1067,Z2029,(R (R Z3232 u64 64) u191 191)⟩,⟨Z557,(R u120 Z1226 120),(R u37 Z2284 37),Z3547⟩,⟨(R u71 Z739 71),Z1566,(R u57 Z2493 57),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4049,(R Z164 u3 3),(R Z164 u3 3)⟩,Z935,Z1866,(R u120 Z2896 120)⟩,⟨(R u1 Z401 1),(R Z1123 u94 94),(R u106 Z2154 106),(R u120 Z3310 120)⟩,⟨Z593,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u106 Z2373 106),Z3663⟩,⟨Z778,Z1589,Z2613,(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z284,Z4072,Z284,Z284⟩,Z973,(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨Z477,(R u71 Z1163 71),Z2203,Z3373⟩,⟨Z641,(R (R Z1393 u89 89) u123 123),Z2415,Z3753⟩,⟨Z801,Z1637,(R u60 Z2655 60),(R Z3981 u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
