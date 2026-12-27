import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2481207 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445881521099734106334) (lf 155653) (lf 155653)) (lf 12013854883) (lf 1144019871287656606) (lf 1144037465621479582)) (node (node (lf 11678236816) (lf 3211569) (lf 11678236816) (lf 11678236816)) (lf 819750800968704162) (lf 468418346611146760) (lf 61029942616135)) (node (node (lf 30238247673875) (lf 92369177608216) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 6107603027) (lf 130307900350637)) (node (node (lf 120957017735316) (lf 116561118134336) (lf 120957017735316) (lf 120957017735316)) (lf 34638307680279) (lf 8255152219) (lf 2023635))) (node (node (node (lf 10000343173) (lf 1157564759124213952) (lf 10000343173) (lf 10000343173)) (lf 55528357404677) (lf 869299194036617376) (lf 141302345474257)) (node (node (lf 11879587985) (lf 3350935) (lf 11879587985) (lf 11879587985)) (lf 101716168335525) (lf 8560262138234951729288) (lf 57731273498697)) (node (node (lf 118209782145171) (lf 109962437656616) (lf 118209782145171) (lf 118209782145171)) (lf 35737416605737) (lf 51132995510293) (lf 69826438291503)) (node (node (lf 10805829783) (lf 126458065109076) (lf 10805829783) (lf 10805829783)) (lf 9076653869361651925158) (lf 68725987057755) (lf 8523800631))) (node (node (node (lf 40134925950981) (lf 3260685) (lf 40134925950981) (lf 40134925950981)) (lf 125905424130181) (lf 11953940565911115702276) (lf 7181492323)) (node (node (lf 14161240211) (lf 3178833) (lf 14161240211) (lf 14161240211)) (lf 1342130966160048171) (lf 7315497029) (lf 15638241449)) (node (node (lf 101715094462613) (lf 138550008840236) (lf 101715094462613) (lf 101715094462613)) (lf 12953460909) (lf 47834326425623) (lf 17248936169)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 864792845495992472) (lf 139103322218709) (lf 17114833147))) (node (node (node (lf 756688309946753156) (lf 3178785) (lf 756688309946753156) (lf 756688309946753156)) (lf 30239724199971) (lf 179227241021511) (lf 59930430971941)) (node (node (lf 12147925139) (lf 3342687) (lf 12147925139) (lf 12147925139)) (lf 130303739125925) (lf 53331750395921) (lf 16040943787)) (node (node (lf 1269787) (lf 117659958689846) (lf 1269787) (lf 1269787)) (lf 12148170899) (lf 119311441764505) (lf 1153052362329948336)) (node (lf 106113677861009) (lf 69823350956079) (lf 69825498701855) (lf 139105000063196)))) (node (node (node (node (lf 1204357) (lf 9445881518900173848766) (lf 1204357) (lf 1204357)) (lf 24741763391523) (lf 4362592305) (lf 53332690051153)) (node (node (lf 2214731785) (lf 3326257) (lf 2214731785) (lf 2214731785)) (lf 1384489) (lf 110514274869385) (lf 4353927054535982596166)) (node (node (lf 47832447000599) (lf 1245208) (lf 47832447000599) (lf 47832447000599)) (lf 16040468655) (lf 6107586579) (lf 15906676909)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (lf 531458844581576742) (lf 14967087323) (lf 2056371))) (node (node (node (lf 11074117765) (lf 3227907) (lf 11074117765) (lf 11074117765)) (lf 88255274414894044026257412) (lf 9445602264933327044768) (lf 123709622460577)) (node (node (lf 1204243) (lf 3260741) (lf 1204243) (lf 1204243)) (lf 97318121808009) (lf 876635) (lf 57731273269289)) (node (node (lf 963870386419859607) (lf 126455112319016) (lf 963870386419859607) (lf 963870386419859607)) (lf 11215841098488869093392) (lf 50583239688212) (lf 17114718443)) (node (node (lf 12819095707) (lf 125358687682646) (lf 12819095707) (lf 12819095707)) (lf 9076653868811560468630) (lf 68725987057741) (lf 17114783975))) (node (node (node (lf 40134926082057) (lf 3260687) (lf 40134926082057) (lf 40134926082057)) (lf 125906229436549) (lf 117111478853765) (lf 15504023779)) (node (node (lf 46730922074131) (lf 3227987) (lf 46730922074131) (lf 46730922074131)) (lf 128654538801323) (lf 14832771277) (lf 1925227)) (node (node (lf 119307280507017) (lf 105565196386356) (lf 119307280507017) (lf 119307280507017)) (lf 11879653521) (lf 531472590289027094) (lf 16040730801)) (node (lf 10805829785) (lf 4362510381) (lf 16980386013) (lf 17114816731))) (node (node (node (lf 11611021453) (lf 3178789) (lf 11611021453) (lf 11611021453)) (lf 10847144907794660253730) (lf 15436677319) (lf 468429893160960036)) (node (node (lf 12147957909) (lf 3244397) (lf 12147957909) (lf 12147957909)) (lf 1062946280693907620) (lf 123709085556937) (lf 59930565189677)) (node (node (lf 14698143899) (lf 138550679928886) (lf 14698143899) (lf 14698143899)) (lf 3557187621) (lf 123709622493385) (lf 974947)) (node (lf 8265006124671624741008) (lf 11732417495893667069982) (lf 12913153249393756520478) (lf 69827243663423)))) (node (node (node (node (lf 1089541) (lf 141304359002305) (lf 1089541) (lf 1089541)) (lf 55528894275619) (lf 35738289045536) (lf 53332622934096)) (node (node (lf 5436088337) (lf 3195197) (lf 5436088337) (lf 5436088337)) (lf 57727112241161) (lf 119311039013061) (lf 9076870068535266394310)) (node (node (lf 10256777031044749778962) (lf 125354526933016) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12819226791) (lf 14295916691) (lf 139104127590605)) (node (node (lf 6375612447) (lf 123158724870216) (lf 6375612447) (lf 6375612447)) (lf 4353710854812276670486) (lf 14967070931) (lf 1126035161941164210))) (node (node (node (lf 13221798021) (lf 3293443) (lf 13221798021) (lf 13221798021)) (lf 99517413499043) (lf 55530505183301) (lf 9445746397716005191840)) (node (node (lf 3422740499) (lf 3260743) (lf 3422740499) (lf 3422740499)) (lf 6789194545579406164104) (lf 1925339) (lf 7047028777)) (node (node (lf 13745439023113) (lf 100067101294636) (lf 13745439023113) (lf 13745439023113)) (lf 11879702701) (lf 119311307415701) (lf 17114718383)) (node (node (lf 14966841503) (lf 125359358771296) (lf 14966841503) (lf 14966841503)) (lf 106115288719529) (lf 12839492372788973043788) (lf 16577781943))) (node (node (node (lf 92918464454789) (lf 3195157) (lf 92918464454789) (lf 92918464454789)) (lf 8412526037914533249156) (lf 125908377182341) (lf 15504007331)) (node (node (lf 46732801155093) (lf 3244381) (lf 46732801155093) (lf 46732801155093)) (lf 3020251173) (lf 15906480325) (lf 7449960547)) (node (node (lf 119309428072601) (lf 125356405981236) (lf 119309428072601) (lf 119309428072601)) (lf 3691421747) (lf 9076798002144061571270) (lf 15906513073)) (node (lf 123705863954585) (lf 173727132581932) (lf 16980353229) (lf 8389615709))) (node (node (node (lf 918828891648401540) (lf 3211559) (lf 918828891648401540) (lf 918828891648401540)) (lf 100616656707747) (lf 40136939708425) (lf 130307497435301)) (node (node (lf 117110136316053) (lf 3244399) (lf 117110136316053) (lf 117110136316053)) (lf 1433647) (lf 14027432081) (lf 59930162339885)) (node (node (lf 14832378011) (lf 1736788) (lf 14832378011) (lf 14832378011)) (lf 101716973625493) (lf 1008925627905638600) (lf 1007699)) (node (lf 2886000675) (lf 106115691372703) (lf 123710025195679) (lf 572024230805094462)))) (node (node (node (node (lf 2483200005) (lf 17249050849) (lf 2483200005) (lf 2483200005)) (lf 29139809902597) (lf 141300197744817) (lf 123710025212113)) (node (node (lf 14026940557) (lf 3326269) (lf 14026940557) (lf 14026940557)) (lf 468396903785332744) (lf 119311039013001) (lf 9076870068535266164902)) (node (node (lf 100615985504407) (lf 98967321215016) (lf 100615985504407) (lf 100615985504407)) (lf 1450033) (lf 1744981) (lf 9298226494919463764140)) (node (node (lf 6375596055) (lf 139651399532616) (lf 6375596055) (lf 6375596055)) (lf 105015642742935) (lf 16846119067) (lf 974935))) (node (node (node (lf 22541129293829) (lf 3211529) (lf 22541129293829) (lf 22541129293829)) (lf 95119098552453) (lf 55531042086981) (lf 1859683)) (node (node (lf 14161191059) (lf 3244363) (lf 14161191059) (lf 14161191059)) (lf 8560118009301034123400) (lf 6241787981) (lf 15638257865)) (node (node (lf 13745371906056) (lf 116559775957036) (lf 13745371906056) (lf 13745371906056)) (lf 106114751766697) (lf 990909030104334484) (lf 1144045712696983726)) (node (node (lf 53328528793625) (lf 126459138850916) (lf 53328528793625) (lf 53328528793625)) (lf 106115288703129) (lf 139103053766869) (lf 8389615723))) (node (node (node (lf 92919001391241) (lf 3277079) (lf 92919001391241) (lf 92919001391241)) (lf 30239321546787) (lf 1026937276964839556) (lf 57731139264549)) (node (node (lf 10182981059645083369476) (lf 3211615) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 3020201997) (lf 15906480269) (lf 16040960235)) (node (node (lf 7969822190145161576596) (lf 1490998) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3691405331) (lf 9076798002144061472918) (lf 17248690353)) (node (lf 15100813465) (lf 1564735) (lf 69825498701915) (lf 141304224768221))) (node (node (node (lf 148437157003280) (lf 3326247) (lf 148437157003280) (lf 148437157003280)) (lf 127005875314855) (lf 468418346611163204) (lf 1044961022799544484)) (node (node (lf 117110136283269) (lf 3342703) (lf 117110136283269) (lf 117110136283269)) (lf 4228243499) (lf 15101206673) (lf 15906726117)) (node (node (lf 14832377997) (lf 1884262) (lf 14832377997) (lf 14832377997)) (lf 99517749035156) (lf 1008925627771322520) (lf 679987)) (node (lf 11476967587) (lf 140200551833775) (lf 140202699612375) (lf 140204578824415))))) (node (node (node (node (node (lf 286725) (lf 9445881521099734106302) (lf 286725) (lf 286725)) (lf 15235080355) (lf 1144019871287591070) (lf 1144037465621446814)) (node (node (lf 1187857) (lf 3244337) (lf 1187857) (lf 1187857)) (lf 1035923583082487970) (lf 114912455614661) (lf 61029808365639)) (node (node (lf 47830433718291) (lf 94568200896536) (lf 47830433718291) (lf 47830433718291)) (lf 11879702699) (lf 5704933395) (lf 139104127639725)) (node (node (lf 120957017735308) (lf 117660629778496) (lf 120957017735308) (lf 120957017735308)) (lf 30239992635415) (lf 6376087635) (lf 2023603))) (node (node (node (lf 11074084997) (lf 3162371) (lf 11074084997) (lf 11074084997)) (lf 55528894275589) (lf 1153027620231119024) (lf 123709890896033)) (node (node (lf 14027071633) (lf 3178821) (lf 14027071633) (lf 14027071633)) (lf 92919941079177) (lf 8560262142083443769480) (lf 57731273498665)) (node (node (lf 118209782210711) (lf 116559507521576) (lf 118209782210711) (lf 118209782210711)) (lf 26941055115281) (lf 50583239802948) (lf 1648378493627318318)) (node (node (lf 12819112095) (lf 138552693194836) (lf 12819112095) (lf 12819112095)) (lf 9076653869361651925142) (lf 68725718605909) (lf 7986798679))) (node (node (node (lf 22541666230281) (lf 3162383) (lf 22541666230281) (lf 22541666230281)) (lf 99517413499013) (lf 117111747322053) (lf 6913024035)) (node (node (lf 7748434236364146507923) (lf 3211601) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96218878664867) (lf 7315628109) (lf 128108474212521)) (node (node (lf 119307280507029) (lf 139649520484396) (lf 119307280507029) (lf 119307280507029)) (lf 11879686289) (lf 52232641372183) (lf 16040927409)) (node (node (lf 53330676293649) (lf 139654889193596) (lf 53330676293649) (lf 53330676293649)) (lf 833265998702641304) (lf 15101305045) (lf 16980599019))) (node (node (node (lf 900803498022609028) (lf 3211553) (lf 900803498022609028) (lf 900803498022609028)) (lf 56628540137507) (lf 179227241136199) (lf 59930162274341)) (node (node (lf 14295408787) (lf 3195235) (lf 14295408787) (lf 14295408787)) (lf 97318390243469) (lf 53331750363153) (lf 9224444023324234498218)) (node (node (lf 155033153003538) (lf 123157516910646) (lf 155033153003538) (lf 155033153003538)) (lf 12282388643) (lf 123709622509769) (lf 1153052362061512880)) (node (lf 123705863905425) (lf 69823350956063) (lf 69825364451415) (lf 140754468831452)))) (node (node (node (node (lf 1335429) (lf 9408965512754617893054) (lf 1335429) (lf 1335429)) (lf 29139809902627) (lf 4362592289) (lf 53332690051105)) (node (node (lf 3288473609) (lf 3227955) (lf 3288473609) (lf 3288473609)) (lf 22542605918217) (lf 114912455614601) (lf 4353927054535982596134)) (node (node (lf 47832446984211) (lf 105563317338136) (lf 47832446984211) (lf 47832446984211)) (lf 11745452199) (lf 12470404365078758055954) (lf 16980484301)) (node (node (lf 2214846491) (lf 139650862661696) (lf 2214846491) (lf 2214846491)) (lf 531458844581576726) (lf 14832853203) (lf 1859795))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (lf 95119098552483) (lf 1153027619828400288) (lf 141302345441441)) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (lf 128104984289445) (lf 181426532859980) (lf 7047258185)) (node (node (lf 963870386419851410) (lf 138549740404776) (lf 963870386419851410) (lf 963870386419851410)) (lf 11215908654132681342992) (lf 121510330785941) (lf 16040943791)) (node (node (lf 14966579355) (lf 126458199326806) (lf 14966579355) (lf 14966579355)) (lf 106115288719541) (lf 68725718556749) (lf 17114783959))) (node (node (node (lf 9740061028098951421956) (lf 3293455) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 6641602578041397330052) (lf 125907571875973) (lf 15772459235)) (node (node (lf 46732801122323) (lf 3277139) (lf 46732801122323) (lf 46732801122323)) (lf 128654538793122) (lf 15906513101) (lf 7449976939)) (node (node (lf 119309428007063) (lf 109963242962996) (lf 119309428007063) (lf 119309428007063)) (lf 12953460881) (lf 531476438915268630) (lf 17248919785)) (node (lf 12953329823) (lf 8389140533) (lf 139103053717709) (lf 1144052860663447770))) (node (node (node (lf 11610988677) (lf 3227941) (lf 11610988677) (lf 11610988677)) (lf 10847144912193109426215) (lf 15436792007) (lf 486444291670442020)) (node (node (lf 14295441557) (lf 3260781) (lf 14295441557) (lf 14295441557)) (lf 1062946280693907596) (lf 14027432137) (lf 68726792478765)) (node (node (lf 14698111123) (lf 139650191573046) (lf 14698111123) (lf 14698111123)) (lf 3557072917) (lf 123709622493337) (lf 974931)) (node (lf 1335331) (lf 11732696719620923834398) (lf 12913288357382577635358) (lf 69827243532351)))) (node (node (node (node (lf 1409359877) (lf 17249067233) (lf 1409359877) (lf 1409359877)) (lf 29140078370853) (lf 106115691389105) (lf 53332622934048)) (node (node (lf 5436219409) (lf 3244349) (lf 5436219409) (lf 5436219409)) (lf 26940786647049) (lf 114912455598217) (lf 9076870068535266394278)) (node (node (lf 10256777044239291965458) (lf 138548666662936) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 16040452263) (lf 14698602707) (lf 139104127590573)) (node (node (lf 2080595991) (lf 125357748158536) (lf 2080595991) (lf 2080595991)) (lf 105015777091763) (lf 16846151899) (lf 2023543))) (node (node (node (lf 7231862348606289805445) (lf 3326211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565667) (lf 55531042054213) (lf 9445746397716005126304)) (node (node (lf 5570224147) (lf 3342663) (lf 5570224147) (lf 5570224147)) (lf 8560118009301034123428) (lf 15705260236) (lf 15638257893)) (node (node (lf 18143619768329) (lf 1409068) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783081) (lf 990910679573217476) (lf 140203773485287)) (node (node (lf 8191210140627843104918) (lf 126458870415456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719513) (lf 123709890978005) (lf 16577650871))) (node (node (node (lf 92919001325701) (lf 3277077) (lf 92919001325701) (lf 92919001325701)) (lf 8412526040113556504708) (lf 1026937276964864197) (lf 15772442787)) (node (node (lf 46732801122309) (lf 3277149) (lf 46732801122309) (lf 46732801122309)) (lf 3288703013) (lf 13758931085) (lf 8255299691)) (node (node (lf 119309428007049) (lf 126455917625396) (lf 119309428007049) (lf 119309428007049)) (lf 3557187619) (lf 8191327264458147414166) (lf 17248886993)) (node (lf 123708011454623) (lf 173731159212084) (lf 9298167940976811344076) (lf 8389501021))) (node (node (node (lf 253969) (lf 3227943) (lf 253969) (lf 253969)) (lf 127004935774371) (lf 44535120453641) (lf 1062977070778040516)) (node (node (lf 12147925125) (lf 3260783) (lf 12147925125) (lf 12147925125)) (lf 3288719399) (lf 15101206729) (lf 68726792233005)) (node (node (lf 10403094669) (lf 1753174) (lf 10403094669) (lf 10403094669)) (lf 101167217918116) (lf 1008925627905638552) (lf 1007667)) (node (lf 3422871587) (lf 140200686117047) (lf 140202833862871) (lf 572024230804963390)))) (node (node (node (node (lf 4630683653) (lf 17249050817) (lf 4630683653) (lf 4630683653)) (lf 55528894308389) (lf 141300197744801) (lf 141302345490653)) (node (node (lf 10805715081) (lf 3211583) (lf 10805715081) (lf 10805715081)) (lf 468400752277372936) (lf 8560262142083443769540) (lf 9076870067985174806694)) (node (node (lf 118208171548823) (lf 100066832859176) (lf 118208171548823) (lf 118208171548823)) (lf 26941189365801) (lf 51132995625029) (lf 1957999)) (node (node (lf 6375858207) (lf 117661971955796) (lf 6375858207) (lf 6375858207)) (lf 135802505322663) (lf 9224371956933029675162) (lf 974903))) (node (node (node (lf 40133315338245) (lf 3227913) (lf 40133315338245) (lf 40133315338245)) (lf 125905692598437) (lf 55531042021381) (lf 6913040483)) (node (node (lf 10403111059) (lf 3260747) (lf 10403111059) (lf 10403111059)) (lf 8560118009301034107016) (lf 7315529805) (lf 15638257833)) (node (node (lf 17593863946248) (lf 117659287601196) (lf 17593863946248) (lf 17593863946248)) (lf 97318390276241) (lf 990910679573102740) (lf 17248936173)) (node (node (lf 53330676293663) (lf 138553766936676) (lf 53330676293663) (lf 53330676293663)) (lf 101716973658265) (lf 14832853205) (lf 8389615707))) (node (node (node (lf 110511187435657) (lf 3326231) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 1630279) (lf 59930162520133)) (node (node (lf 10268876947) (lf 3244383) (lf 10268876947) (lf 10268876947)) (lf 7315234853) (lf 8707854109071898083468) (lf 15906726115)) (node (node (lf 7969822186296669536392) (lf 105565330604086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11289650596080848748562) (lf 9076798001593970114710) (lf 1153052362330144976)) (node (lf 12953329809) (lf 35738356211759) (lf 53332690034719) (lf 1153060609606910172))) (node (node (node (lf 1302673) (lf 3195179) (lf 1302673) (lf 1302673)) (lf 100617059360931) (lf 360328107062231048) (lf 1062975421309026468)) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449468971) (lf 1008921229187940496) (lf 16980484331)) (node (node (lf 14832279693) (lf 2064508) (lf 14832279693) (lf 14832279693)) (lf 101167217803412) (lf 1794139) (lf 549504032302579762)) (node (lf 12013838499) (lf 140200551833759) (lf 122610245099679) (lf 140204578693311))))) (node (node (node (node (node (lf 286739) (lf 9445881521099733975230) (lf 286739) (lf 286739)) (lf 8338730055520019054755) (lf 1144019320927797406) (lf 1144036915530088606)) (node (node (lf 2214731789) (lf 3260721) (lf 2214731789) (lf 2214731789)) (lf 1035927981128999074) (lf 119310502125765) (lf 61029808365607)) (node (node (lf 30238650343447) (lf 98966247473176) (lf 30238650343447) (lf 30238650343447)) (lf 11879702695) (lf 6107619411) (lf 16980484325)) (node (node (lf 120956615032972) (lf 125357211287616) (lf 120956615032972) (lf 120956615032972)) (lf 34638307581975) (lf 8255168603) (lf 2056419))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 88253503491431971867082756) (lf 1153027620231119008) (lf 141302345474209)) (node (node (lf 14027202705) (lf 3195205) (lf 14027202705) (lf 14027202705)) (lf 128104447402149) (lf 8560262142083443753096) (lf 7047274569)) (node (node (lf 819742003801809042) (lf 117659019165736) (lf 819742003801809042) (lf 819742003801809042)) (lf 35737416605713) (lf 50583239802900) (lf 1648386740300103726)) (node (node (lf 14966595743) (lf 139652204838996) (lf 14966595743) (lf 14966595743)) (lf 9076626847213796245654) (lf 53332555767885) (lf 7986798647))) (node (node (node (lf 40133852274697) (lf 3211535) (lf 40133852274697) (lf 40133852274697)) (lf 125906229502117) (lf 125907840344261) (lf 7181459491)) (node (node (lf 1220629) (lf 3244369) (lf 1220629) (lf 1220629)) (lf 129204361732267) (lf 3984911095072614285324) (lf 15638012073)) (node (node (lf 88520954929289) (lf 100067638165556) (lf 88520954929289) (lf 88520954929289)) (lf 106114751733905) (lf 531476438915366982) (lf 17248936145)) (node (lf 10625612834976808763408) (lf 864792845495894168) (lf 139103322218701) (lf 16980599003))) (node (node (node (lf 900812294115631236) (lf 3277089) (lf 900812294115631236) (lf 900812294115631236)) (lf 56628540203047) (lf 127008023060679) (lf 486445941139456068)) (node (node (lf 117110136283283) (lf 3178861) (lf 117110136283283) (lf 117110136283283)) (lf 130303739076749) (lf 1513254010118275088) (lf 1941613)) (node (node (lf 155037179559963) (lf 125356540198966) (lf 155037179559963) (lf 155037179559963)) (lf 12282388627) (lf 123709622509721) (lf 1153051262549885104)) (node (lf 123708011454617) (lf 69823216672815) (lf 52232909938719) (lf 2089087)))) (node (node (node (node (lf 1335443) (lf 17249067261) (lf 1335443) (lf 1335443)) (lf 55528088969251) (lf 35738356162593) (lf 53332689952801)) (node (node (lf 5435957257) (lf 3309875) (lf 5435957257) (lf 5435957257)) (lf 57727112241189) (lf 119310502125705) (lf 4353900032388126785574)) (node (node (lf 47832447049751) (lf 116558433779736) (lf 47832447049751) (lf 47832447049751)) (lf 12819226795) (lf 14430150867) (lf 16980484269)) (node (node (lf 2214846487) (lf 116561655005256) (lf 2214846487) (lf 2214846487)) (lf 531454995955236886) (lf 16846135515) (lf 1859763))) (node (node (node (lf 11074183301) (lf 3260675) (lf 11074183301) (lf 11074183301)) (lf 99517145063587) (lf 1613893) (lf 9445746397716005191888)) (node (node (lf 5570207763) (lf 3211591) (lf 5570207763) (lf 5570207763)) (lf 101716168319113) (lf 1794253) (lf 7047258153)) (node (node (lf 1253401) (lf 139649252048936) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 121510599237829) (lf 17114718439)) (node (node (lf 12819095703) (lf 138552827412566) (lf 12819095703) (lf 12819095703)) (lf 101717107974313) (lf 12839366271999406669900) (lf 17114783927))) (node (node (node (lf 9740205143287027277828) (lf 3326223) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8412526040113757855906) (lf 125908377247941) (lf 15369789603)) (node (node (lf 29138736029701) (lf 3342675) (lf 29138736029701) (lf 29138736029701)) (lf 1417261) (lf 14027432077) (lf 7315742819)) (node (node (lf 119309428007061) (lf 116560312827956) (lf 119309428007061) (lf 119309428007061)) (lf 7084346957107568115856) (lf 119311441748167) (lf 15906709681)) (node (lf 15100813471) (lf 8389140525) (lf 14832804045) (lf 2072701))) (node (node (node (lf 13758472325) (lf 3260709) (lf 13758472325) (lf 13758472325)) (lf 10847144912193109418018) (lf 1646665) (lf 486445941139210276)) (node (node (lf 99516071190661) (lf 3309933) (lf 99516071190661) (lf 99516071190661)) (lf 1062944631225090188) (lf 15101206733) (lf 68726792429645)) (node (node (lf 119857371898002) (lf 1572928) (lf 119857371898002) (lf 119857371898002)) (lf 29140413874196) (lf 119311307448473) (lf 974899)) (node (lf 2617548835) (lf 11732696719070564040734) (lf 123710025195735) (lf 69826438225983)))) (node (node (node (node (lf 2483101701) (lf 17249067201) (lf 2483101701) (lf 2483101701)) (lf 24741763391493) (lf 106115691389089) (lf 53332622835744)) (node (node (lf 2951695242168969035784) (lf 3277117) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 216195324652584968) (lf 128107668906181) (lf 8781695141208057757862)) (node (node (lf 100615582834835) (lf 139648178307096) (lf 100615582834835) (lf 100615582834835)) (lf 16040583343) (lf 14430134419) (lf 130307497500845)) (node (node (lf 6375596059) (lf 126457259802696) (lf 6375596059) (lf 6375596059)) (lf 105015777091751) (lf 14967070875) (lf 1040503))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (lf 125906229436579) (lf 46734143692805) (lf 9445746397715736690848)) (node (node (lf 3025491222364862709779) (lf 3162443) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8560081976655523119240) (lf 1679437) (lf 128108608659657)) (node (node (lf 18143619751945) (lf 105564659515436) (lf 18143619751945) (lf 18143619751945)) (lf 11879702697) (lf 990910679573217428) (lf 131407411994799)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 101717107875993) (lf 139103322218715) (lf 2056315))) (node (node (node (lf 110511187370117) (lf 3211543) (lf 110511187370117) (lf 110511187370117)) (lf 8412526040113757855876) (lf 954875284611965060) (lf 1053968771944571042)) (node (node (lf 10182836929063844724740) (lf 3342685) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 3288702989) (lf 15906611405) (lf 7449960491)) (node (node (lf 6789122479188201341064) (lf 138550545711156) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187603) (lf 9076798002144061571222) (lf 17248886961)) (node (lf 10805780625) (lf 173731159212076) (lf 1826911) (lf 68727664902236))) (node (node (node (lf 385041) (lf 3260711) (lf 385041) (lf 385041)) (lf 100617059377319) (lf 44535120437257) (lf 1062977070778040484)) (node (node (lf 14295408773) (lf 3285391) (lf 14295408773) (lf 14295408773)) (lf 4228259887) (lf 123709085524113) (lf 13429720636300764741676)) (node (node (lf 14832328845) (lf 1835104) (lf 14832328845) (lf 14832328845)) (lf 101167217918100) (lf 977398781112287384) (lf 811091)) (node (lf 3615787041520735256611) (lf 140200686117039) (lf 123710025162911) (lf 572024230268092478)))) (node (node (node (node (lf 4630814725) (lf 141304224555201) (lf 4630814725) (lf 4630814725)) (lf 55528088969221) (lf 106115288670369) (lf 123710025212065)) (node (node (lf 11879456905) (lf 3277119) (lf 11879456905) (lf 11879456905)) (lf 468400752277356552) (lf 7969930299079227113608) (lf 1908841)) (node (node (lf 118209782161559) (lf 1376296) (lf 118209782161559) (lf 118209782161559)) (lf 35737416622125) (lf 51132995624981) (lf 69826438324327)) (node (node (lf 3468267126628559306774) (lf 123159530176596) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 135802505322647) (lf 1810525) (lf 8523800679))) (node (node (node (lf 22541666164741) (lf 3260681) (lf 22541666164741) (lf 22541666164741)) (lf 99517145063557) (lf 11953868503918762827780) (lf 7181475939)) (node (node (lf 12013723795) (lf 3293515) (lf 12013723795) (lf 12013723795)) (lf 58826892337187) (lf 5436448781) (lf 128108608430249)) (node (node (lf 17593863929864) (lf 125355869110316) (lf 17593863929864) (lf 17593863929864)) (lf 11879686313) (lf 1761367) (lf 16040960209)) (node (node (lf 35736342700049) (lf 139653278580836) (lf 35736342700049) (lf 35736342700049)) (lf 106115288604825) (lf 16980353243) (lf 8523833451))) (node (node (node (lf 110512261177481) (lf 3277083) (lf 110512261177481) (lf 110512261177481)) (lf 56628003282983) (lf 56630687899719) (lf 59930162520101)) (node (node (lf 99516071190675) (lf 3277151) (lf 99516071190675) (lf 99516071190675)) (lf 3984712917445207425036) (lf 1712209) (lf 16846266603)) (node (node (lf 7969822190145161576584) (lf 109963377180726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12282405043) (lf 123709622509781) (lf 1153052362330144944)) (node (lf 15100813457) (lf 35738356211743) (lf 69825498701911) (lf 140754468946156))) (node (node (node (lf 1433745) (lf 3326251) (lf 1433745) (lf 1433745)) (lf 127005875298467) (lf 468414498119122952) (lf 1062977070777794724)) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (lf 4228243495) (lf 1728595) (lf 15906726061)) (node (node (lf 87971266199692) (lf 2080894) (lf 87971266199692) (lf 87971266199692)) (lf 1499191) (lf 6376104027) (lf 2056439)) (node (lf 15235063971) (lf 864796144030826654) (lf 140202699579551) (lf 140204310257855))))) (node (node (node (node (node (lf 141839281831940) (lf 9445881521099197104318) (lf 141839281831940) (lf 141839281831940)) (lf 1351717) (lf 1581121) (lf 1843297)) (node (node (lf 5435957261) (lf 3309873) (lf 5435957261) (lf 5435957261)) (lf 1035927981531652258) (lf 128106595147973) (lf 61029808136231)) (node (node (lf 47830836387863) (lf 100065759117336) (lf 47830836387863) (lf 47830836387863)) (lf 12819243183) (lf 5839151123) (lf 15906676941)) (node (node (lf 120957017686156) (lf 126456722931776) (lf 120957017686156) (lf 120957017686156)) (lf 279253416822489110) (lf 4501428942933745877018) (lf 2056403))) (node (node (node (lf 10000375941) (lf 3195139) (lf 10000375941) (lf 10000375941)) (lf 88255274378863047984037892) (lf 1153027620231053472) (lf 141302345441489)) (node (node (lf 7674638256168252833928) (lf 3227973) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318121824393) (lf 876621) (lf 7047274537)) (node (node (lf 963857191877664914) (lf 125355600674856) (lf 963857191877664914) (lf 963857191877664914)) (lf 35737416572945) (lf 46734747664404) (lf 16040943847)) (node (node (lf 10671579287) (lf 123159664394326) (lf 10671579287) (lf 10671579287)) (lf 9076653869361651826838) (lf 68725987057749) (lf 7986667575))) (node (node (node (lf 40134926016521) (lf 3244303) (lf 40134926016521) (lf 40134926016521)) (lf 125905692565637) (lf 125908377215173) (lf 13060772241828668530722)) (node (node (lf 29138736029715) (lf 3342673) (lf 29138736029715) (lf 29138736029715)) (lf 129204227498147) (lf 14027432133) (lf 1049465172316979368)) (node (node (lf 119307817394327) (lf 1474612) (lf 119307817394327) (lf 119307817394327)) (lf 12953460905) (lf 531476438915366934) (lf 17248936113)) (node (lf 10625756950164884619280) (lf 864792845361676440) (lf 15101305037) (lf 17114816747))) (node (node (node (lf 1207006484530044932) (lf 3293473) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 10846928735012546469922) (lf 14362935495) (lf 486445941139456036)) (node (node (lf 10268876933) (lf 3195245) (lf 10268876933) (lf 10268876933)) (lf 792728653582860428) (lf 1513262256791060496) (lf 68726792478821)) (node (node (lf 10671579283) (lf 126456051843126) (lf 10671579283) (lf 10671579283)) (lf 1482805) (lf 119311441666201) (lf 1007735)) (node (lf 123708011454609) (lf 69823216672799) (lf 69825364418591) (lf 69827243663455)))) (node (node (node (node (lf 10872832132) (lf 141304359002337) (lf 10872832132) (lf 10872832132)) (lf 55528357404707) (lf 4362477601) (lf 53332555735073)) (node (node (lf 3288604689) (lf 3178813) (lf 3288604689) (lf 3288604689)) (lf 26940786663433) (lf 128106595147913) (lf 4353927054535982366758)) (node (node (lf 10256632915856673923090) (lf 117657945423896) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16040452267) (lf 14698586323) (lf 15906480301)) (node (node (lf 4228128799) (lf 117661166649416) (lf 4228128799) (lf 4228128799)) (lf 531458844581478422) (lf 14832853147) (lf 1728691))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (lf 125905424130211) (lf 46734412161093) (lf 8302034753247350751392)) (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (lf 128105521160357) (lf 1925325) (lf 57731139051561)) (node (node (lf 18143619768341) (lf 98967589650476) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783085) (lf 121510599237781) (lf 16040911023)) (node (node (lf 14966579351) (lf 139652339056726) (lf 14966579351) (lf 14966579351)) (lf 101717107974297) (lf 12839492374438441861196) (lf 16577781975))) (node (node (node (lf 9740205152083120300036) (lf 3178773) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8412490009117514285188) (lf 117111747289221) (lf 15772475619)) (node (node (lf 46730922074117) (lf 3195229) (lf 46730922074117) (lf 46730922074117)) (lf 3288703019) (lf 14832738501) (lf 7315742763)) (node (node (lf 101715631349897) (lf 117659824472116) (lf 101715631349897) (lf 101715631349897)) (lf 1466419) (lf 122610110881991) (lf 17248919761)) (node (lf 106113677910169) (lf 8389042221) (lf 16980353237) (lf 8389615725))) (node (node (node (lf 13758734477) (lf 3309861) (lf 13758734477) (lf 13758734477)) (lf 96218610196643) (lf 44535120453701) (lf 130307766132901)) (node (node (lf 117108257235077) (lf 3211631) (lf 117108257235077) (lf 117108257235077)) (lf 1062946280693858444) (lf 123709085556881) (lf 68726792429613)) (node (node (lf 10805797005) (lf 1638472) (lf 10805797005) (lf 10805797005)) (lf 101716973740197) (lf 123709622395033) (lf 1007715)) (node (lf 3422855203) (lf 106115691372719) (lf 140202833862875) (lf 572024230805094494)))) (node (node (node (node (lf 4630585349) (lf 141304358772929) (lf 4630585349) (lf 4630585349)) (lf 55528357437477) (lf 141300197744825) (lf 53332488618016)) (node (node (lf 10805715085) (lf 3309885) (lf 10805715085) (lf 10805715085)) (lf 468400752277372964) (lf 119310502109321) (lf 9076843046387410583718)) (node (node (lf 118207768879251) (lf 94569274638376) (lf 118207768879251) (lf 118207768879251)) (lf 8781505959783715651750) (lf 14698569875) (lf 139104127393965)) (node (node (lf 4228112407) (lf 138551887888456) (lf 4228112407) (lf 4228112407)) (lf 105015642841255) (lf 14698569883) (lf 974951))) (node (node (node (lf 13745036271621) (lf 3178761) (lf 13745036271621) (lf 13745036271621)) (lf 99517413531813) (lf 55530236715013) (lf 9445746396616225063072)) (node (node (lf 10403094675) (lf 3195211) (lf 10403094675) (lf 10403094675)) (lf 8560118005452542083208) (lf 5436448837) (lf 128108608659625)) (node (node (lf 17593863946260) (lf 109962706092076) (lf 17593863946260) (lf 17593863946260)) (lf 12953460911) (lf 972894631594852500) (lf 140203773452463)) (node (node (lf 35736342749209) (lf 139653010145376) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703145) (lf 15101305051) (lf 8523849851))) (node (node (node (lf 110512261111941) (lf 3227927) (lf 110512261111941) (lf 110512261111941)) (lf 1368103) (lf 1026932878649892996) (lf 1876069)) (node (node (lf 10182981044251920580612) (lf 3162463) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 7315267629) (lf 14832738445) (lf 4501501009324950700074)) (node (node (lf 7969714099905612644488) (lf 139650057355316) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691405347) (lf 9076770979996205891734) (lf 15638077617)) (node (lf 12953329817) (lf 173731159113772) (lf 53332690034775) (lf 141304224768237))) (node (node (node (lf 385055) (lf 3309863) (lf 385055) (lf 385055)) (lf 127005338443943) (lf 57729796874249) (lf 8707908163813707907236)) (node (node (lf 14295670933) (lf 3309935) (lf 14295670933) (lf 14295670933)) (lf 7449485359) (lf 14027399313) (lf 13429788191944845393964)) (node (node (lf 10805747853) (lf 1867876) (lf 10805747853) (lf 10805747853)) (lf 828761849185206420) (lf 1008925627905540248) (lf 811059)) (node (lf 11208532131) (lf 140200686117023) (lf 140202833862815) (lf 572022031244836926)))) (node (node (node (node (lf 9463472261) (lf 17248821441) (lf 9463472261) (lf 9463472261)) (lf 55528894341157) (lf 141300197695649) (lf 141302345474265)) (node (node (lf 14026940553) (lf 3326271) (lf 14026940553) (lf 14026940553)) (lf 97318121824421) (lf 8560226109437932765320) (lf 7047274597)) (node (node (lf 100615985488019) (lf 105564391079976) (lf 100615985488019) (lf 100615985488019)) (lf 35737416622121) (lf 46734814781461) (lf 69826438324271)) (node (node (lf 10805829787) (lf 125358553464916) (lf 10805829787) (lf 10805829787)) (lf 7010591510958326464662) (lf 53332555817045) (lf 8523800663))) (node (node (node (lf 40133852209157) (lf 3326217) (lf 40133852209157) (lf 40133852209157)) (lf 125906229469349) (lf 11953940561512800755716) (lf 6778806307)) (node (node (lf 12013756563) (lf 3342667) (lf 12013756563) (lf 12013756563)) (lf 1342097980676988962) (lf 6241755205) (lf 15638241481)) (node (node (lf 88520954929301) (lf 126455380754476) (lf 88520954929301) (lf 88520954929301)) (lf 106114751766673) (lf 52232641470487) (lf 16040960177)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 864792845495992488) (lf 123709890928845) (lf 8523833435))) (node (node (node (lf 110512261243017) (lf 3326235) (lf 110512261243017) (lf 110512261243017)) (lf 56628540153895) (lf 179226167279687) (lf 55531981545509)) (node (node (lf 117108257235091) (lf 3318163) (lf 117108257235091) (lf 117108257235091)) (lf 95119232770189) (lf 53331750395977) (lf 15906726059)) (node (node (lf 7969822190145161560200) (lf 116560447045686) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12148170915) (lf 119311441764553) (lf 1071986469257216176)) (node (lf 15101075617) (lf 69823350956087) (lf 53332690001951) (lf 140754468946140))) (node (node (node (lf 1433759) (lf 3178801) (lf 1433759) (lf 1433759)) (lf 127005875364007) (lf 468418346611163144) (lf 1892455)) (node (node (lf 17044108140563) (lf 3219847) (lf 17044108140563) (lf 17044108140563)) (lf 7449468967) (lf 5839167571) (lf 139104127639781)) (node (node (lf 990879889287708812) (lf 109964048269376) (lf 990879889287708812) (lf 990879889287708812)) (lf 34638307680295) (lf 6241869907) (lf 2023651)) (node (lf 11476983971) (lf 1144019871287656622) (lf 1008928926708973726) (lf 140203773386943))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x374076822d001d 0x14ca4e2c37306ea 0x1de41c549c7888e 0x177c1ee89c98a8e) (w 0x174425949cb821a 0x4242a449cd8b7a 0x1ddc1c449cf8f4e 0x148a4e8c25f0d16)) (q (w 0x25bc4bb89710866 0x1aec13c82b893a7 0x275e11e800e93ab 0x77c21349d9845a) (w 0x7740e6808093b7 0x1f1c3e484b293bb 0x278611b837293bf 0x278e11b82450d8d))) (q (q (w 0xca442188fd10fd 0xef421549e580f2 0x1c41a883293cf 0x13e41a487629067) (w 0x27ae2e087da93d3 0x12ac41488fb1171 0x27be21c89ed800e 0x27c62da85c50965)) (q (w 0x12ca4f9c0fd0715 0x156a4fac5b90b96 0x20ac41449f78a26 0x23fc422482b800e) (w 0x27e60038079104e 0x27ee004800d049d 0x18ec4fec2170ccd 0x28061db842293ff)))) (q (q (q (w 0x18ca501c06905dd 0x3a41ba4a0589f2 0xbac0fc82ca940f 0x1e944e84a0985de) (w 0x1c24122867493a3 0x283621685269417 0x202507c25f0711 0x109a508c1d303ce)) (q (w 0x76c0404a138682 0x285e0ff8286942b 0x213250cc069014d 0x22cc426c079106a) (w 0x28762ce87d49437 0x1e9434587770719 0x288607b8378943f 0x13c42188fd106d))) (q (q (w 0x81c33a4a2380f2 0xc643a1873f052e 0x289635389948e7f 0x14d2513c1e30101) (w 0x1542514c0df0a22 0xf344bf4a2b8a1a 0x171c2db84b2945b 0x28c612f868a945f)) (q (w 0x28ce2cd81a907f9 0x1f8251ac1a90b35 0xd940074a378b9e 0x28ee2ea87ee9473) (w 0x3a51ec5dd0c25 0x29061b08a3f86be 0x290e1b080e506e9 0x14d2522c50d0aad))))) (q (q (q (q (w 0x1f043ee4a478b82 0x292e2e787de9493 0x12ac42288ff116d 0x23d443a4a4d80f2) (w 0x293e1a3876290eb 0x29461dc83bb123d 0x26c2529c6bf12a1 0x30a52ac98503ca)) (q (w 0x37c0074a578a22 0xeec1de894894b3 0x29763c487e094b7 0xad243dc8ff10f5) (w 0x24d252fc23b0d86 0xac2530c33d068e 0x298e19c8237076e 0xd84532c0dd06e9))) (q (q (w 0x29a60728a5694cf 0x1d92535c7ab0aa9 0x1c241a084f3103e 0x29be27f852694db) (w 0x1e2c3268a590a6d 0x1284263845894e3 0x143c29a4a738946 0x29de38687dc94eb)) (q (w 0xdca53cc35f06e5 0xeec4e24a7b845a 0xae40fb8252938b 0xccc04042538576) (w 0xccc13a82b894fb 0x2a061f7839e94ff 0xc1c541c1a30101 0x2a1e3c183a6950b)))) (q (q (q (w 0x2a0613a8a8107de 0x200a544c35106d9 0x19a2545c3f30f5a 0xe92546c63b0d3e) (w 0x19e2547c27106c6 0x8dc15d4a91888e 0x1cbc3af4a938672 0x11943d78556952b)) (q (w 0x22c647a88b0952f 0x1f6a54cc72d1005 0x133c3ed4a9b8f82 0xcf415d4a9d89a2) (w 0xf7c3f84a9f846e 0xcf438687649543 0x2a9638286749547 0x19d2553c23106e5))) (q (q (w 0x8c41bc4aa98e26 0x2ab632486729557 0xaea557c22f056d 0x2502558c33d0476) (w 0xae2559c3c90796 0x3c040826f066a 0x56c0ae80db0392 0x2ade1e58912956b)) (q (w 0xe9255cc2750101 0x7dc15d4abb84e2 0xfdc0404abd8572 0xf244994abf87ea) (w 0x13cc2b786369583 0x2b162e481d91587 0x1f0c563c7c50965 0x13a627486369593)))))) (q (q (q (q (q (w 0xdcc565c0e113b1 0x3841ba4acd86ea 0x15b40758156959f 0x2b4e2ee87f295a3) (w 0x216c2558835117d 0xb0c19682e6906b 0x2b0400780810456 0x56c0e480db02ee)) (q (w 0x29bc4b94ad582ba 0x2b5e2b6856712e2 0x143429a4ad595aa 0x2b6e0758ad98b9e) (w 0x2b541da8a8912b1 0x2b762d3852895ab 0x159c4a68a6f129d 0x3f456a894695bf))) (q (q (w 0x5c00980150106 0x28e256ac011006a 0x1eac4024ae186c6 0x1b1455a4ae38be6) (w 0x2b96279862e956b 0xed41de8a8912b5 0x4c01a8011156a 0x2ad607e8083002a)) (q (w 0x2ad2573c3470841 0x2ad600b801315ae 0x75c5688adf02b9 0x2b5455a8a5b1292) (w 0x3f40098017006a 0x271201dc03b12de 0x1eb41d14ab59482 0xec0088ab495a3)))) (q (q (q (w 0x2ad645b84aa8077 0x242256ac64d0ce9 0x156a01bc0370076 0x2044524403b88ca) (w 0x2b5e1db8acc9493 0x8ec56fc7090cf9 0x2bae223867295d3 0xae2549c3b71525)) (q (w 0xccc2108aed8622 0x2bc61a382ba95df 0x2472579c5f50101 0x1fca01bc0370072) (w 0x1fd201cc76d0ee6 0x11e23fac7f70ece 0x151a3fbc47d011a 0x16543004af589fe))) (q (q (w 0x1b443324af78356 0x2242084af98d96 0x1e2c34b4afb8116 0x2b1a57ec465152e) (w 0x1f7c57fc6fb0e16 0x1af42334b018fc6 0x23fc4134b0388d6 0x99413189f8960b)) (q (w 0x2c1e1c583890216 0x12aa584c63b0ccd 0x202412c825116a 0xcdc0404b0b89ee) (w 0x1f0454c4b0d8696 0x2c3e3c288029533 0x11242504b118d22 0x3bc29b4b1380aa))))) (q (q (q (q (w 0x1be43258672962b 0x2c6619a8080962f 0x20258dc22f0ce9 0x144c2a84b1d8232) (w 0x1a42590c5ed163f 0x1d6a591c7270c9e 0x1c143ed4b258df6 0xfdc2fb88088fb7)) (q (w 0x1cb43d48763161a 0x2ca608d8554964f 0x19e2595c5f308cd 0x19e2596c24108a2) (w 0x2cbe32484470d6a 0x3a598c50f0a71 0x213a599c2470466 0x1c06b882311fa))) (q (q (w 0x2cde0508080966b 0x90415b4b39834a 0x212447a889c9677 0xfb603c83ed113b) (w 0x7841a283bd0851 0x9340058254967b 0x9562dc8b30849b 0x2c043ee84cf1591)) (q (w 0x97c35482989663 0x1a8c12f8296967f 0x2d0e35b82b29683 0x108c21583f71429) (w 0x283e3d28a0e968b 0x1ebc23286b50d2d 0x4741d24b478c92 0x5740108ae09693)))) (q (q (q (w 0x2d2e08e83a502b2 0x1152513c1d1144d 0x19d433c84d1004a 0x2d365968241056e) (w 0x2c6e32486b71635 0x2d3e38d845b0d35 0x19e25a8c76f0ccd 0x12409c4b538896)) (q (w 0x2d5e0d3816c96ab 0xb2a5acc819136d 0x14ca5adc30b03fe 0x2d763c384430abe) (w 0x22ea5afc06f05dd 0x234c417c4ab105e 0x2d8610a829c9177 0x1d925b1c44d0cf5))) (q (q (w 0x5141584b658d8a 0x2bfe57f87e296cf 0xdb25b4c7c3139a 0x206c5804b6b81a2) (w 0x2dbe068852696db 0x25f25b8c6b70ce9 0x1b0c33a4b738f82 0x1e5c4e04b758f0a)) (q (w 0x2dde024813c9383 0x14a25bcc42d0a51 0x1dd42934b7b8866 0x2ec5ab4b7d8cd2) (w 0x2dfe0e0813696af 0x4da5c0c257052d 0x4742ab4b838c16 0x2e1e3c3877d170b))))))) (q (q (q (q (q (q (w 0x148a5c4c63b0cc9 0x22e42554b8b89fe 0x2e363cd896a9173 0x19d25c7c1210749) (w 0x134c33d4b918d66 0x2e5612283789727 0x1e2411f83b706e5 0x111435f8672972f)) (q (w 0x2e6e27f85249733 0x28040d183110809 0x280614f83b70856 0x2b325cec2790741) (w 0x1c5c5af4b9f875a 0x2e8e0d5816c9743 0x2e9631b84c70a65 0x1e1c299814d0a71))) (q (q (w 0x2e963c38ba4974f 0xdd25d4c0b702d9 0x3c41ba4bab81ee 0x2ebe31d8688975b) (w 0x4da422c84500f1 0xcbc0404bb18212 0x11743464bb3867e 0x4243d3838a976b)) (q (w 0x2ee610d89bc976f 0x2eee1b687790a49 0x1f5421686e50cf5 0x10cc5c44bbd8a52) (w 0x2f0610d8a88977f 0x2f0e082810113f1 0x2ef45e2c7710a49 0x1a4432784b2977b)))) (q (q (q (w 0x14925e3c4651642 0x190c4f64bc98b4e 0x17c2504bcb8c82 0x2f3e068813c979b) (w 0x156a5e8c78b0d35 0x2a0a5e9c555091a 0x2a0e1d283a30622 0x14d25eac4e308fd)) (q (w 0x14d25ebc50d0abe 0xd441c64bd98b9e 0x2f7612b83a897b7 0x262a45fc8bf0955) (w 0xedc1bd4bdf8796 0x14ec286857697c3 0x18025f1c5cf0a72 0x2f962ab85590a26))) (q (q (w 0x1a42540c3b11501 0x2d425f3c7a90e5a 0x169c5e487d506d6 0x20ee47d883a97d3) (w 0xae25f5c42d0a45 0x23ec4534bed80be 0x23f44118006914f 0x1a40ea81869047)) (q (w 0x2fc63db87f297df 0x2fce28285d70a89 0xd245fac05d0571 0x3f42ea855497ef) (w 0x2fee1a3842897f3 0x20025fec64917cd 0x3f42aa4bff8e5a 0x2cee02b8b3a9803))))) (q (q (q (q (w 0x1522601c3450855 0x1dc42914c0589fe 0x1be43258674980f 0x201a605c6c11813) (w 0x29a403c8090efa 0x46c040480980b2 0xfe41fd8080981b 0x29f61a28a7c981f)) (q (w 0x304655f85f7100d 0x2afc4034c13961a 0x28965128920982b 0x289435886a51251) (w 0x13e430c8c14944b 0x305e1a88958982b 0x1cb440b8c15164d 0x87c1098926964f))) (q (q (w 0x2c9e35c8b26982b 0x20260cc42d0935 0x28ea60dc3f107de 0x192434885590e36) (w 0x126a51dc7af08ca 0x156260ec4cf0992 0x186427a8735181a 0x30742518bc70966)) (q (w 0x15bc3d784651642 0x27063ca89c08e6b 0x2f1e2c585890aa1 0x1ebc2328c1d0ba6) (w 0x6b40404c0d8ace 0x308638d87f0983f 0x1b642594c2387b2 0x1d8c3b28c2589aa)))) (q (q (q (w 0x30a613a83a0984f 0x156402d827f15e5 0x47439a83b31696 0x75c2b38c0d08ca) (w 0x24544d7896b0d72 0x1e543cc879b1382 0x27cc0ac47358f26 0x27ce360867c92d7)) (q (w 0xe8c1d081191571 0x2d2e08e855495e7 0x19de11d86490ced 0x19a2615c1170aa9) (w 0x1dea616c7750a3e 0x2fa429187cf0cb6 0x1f525f4c36b185a 0x14a429286630ee2))) (q (q (w 0x1e6c1a88be91512 0x30be216867c97d3 0xa02618c21b06d9 0x30ce3af86930662) (w 0x109a61ac0350945 0x30de55f8081065e 0x30e639486fd0ec1 0x2c2261dc1b5084d)) (q (w 0x1b9448b893d0436 0x1d8434e86c50d7e 0xd2c6094c3d984e 0x16dc5178729187a) (w 0x24fe593893f09e6 0x2c9e35c872d0ec5 0x13cc1a08c39145d 0x24fe40f893f103e)))))) (q (q (q (q (q (w 0x1bd421f88a711d1 0x1494260865b01a6 0x304e27f8b8b0ef6 0x2c3461ec3d9084d) (w 0x18d42ea85f50fe6 0x1b24609893b0ac6 0x16740ef8a2f0faa 0x1edc279881f08da)) (q (w 0x250c49883510f2a 0x1bf45174c3f927e 0xd0436287651883 0x25f2621c81f09e6) (w 0x109c622c3d917e2 0x15bc39a86350baa 0x207c3e6812d03ae 0x1d82623c34109e6))) (q (q (w 0x207c2154c498e1e 0xf0c0ef83411897 0x30fc6218c4706ce 0x5f249fc519127e) (w 0x6b405d808100d2 0x8e400780db02aa 0x310e1a88388987f 0xf6439a8c3f1262)) (q (w 0x10ac5778421102a 0xae415d8abd04ae 0x4b41a386c5077a 0x2862577c7cd03ae) (w 0x17744b94a1989ee 0x311e4ba897d187f 0x2afc3e68735188a 0x1e643cd8960989b)))) (q (q (q (w 0x137422d849e989f 0x2e2c3088545085a 0x25d44b98c4709fe 0x2fa44bb4c518b3a) (w 0x1a7435f897512b2 0x31462ce8c4f18a2 0x159c6268427102a 0x75c1a08a19025a)) (q (w 0x3132629c519127e 0xd445074c4d8a32 0x256448e897918ab 0x303635c8c0c98af) (w 0x14641ec8c4d18ae 0xbba626c12d0f9a 0x55c06d817b1666 0xe34372897701fa))) (q (q (w 0x1a9c12f87d517d2 0x25f44bc83510f6e 0x16744ba8959123a 0x4b421388150e6a) (w 0x75c1a08a19189a 0x314460687cd0a32 0x28646268427102a 0x1f3428c81d70682)) (q (w 0x146449f8aef18a6 0x1b446094aef9266 0x1fbc27f87d50ef6 0x311c4b983510f6e) (w 0x14a2609c95912fa 0x81c1b586bf185e 0x2fa414c86e512ee 0x1edc353825f0faa))))) (q (q (q (q (w 0x256448e897d12f2 0x304c6068c2f92ea 0xd0421388150e6a 0x75c096846d0b3a) (w 0x313401a87cd0a32 0x24fc577805b00be 0x2bbe10d893c8e6b 0xad239ac7351265)) (q (w 0xe245448257040e 0x24244ac80d106a2 0x2e363ca8b8c981b 0x30361ec8abf181a) (w 0x31361a081db1431 0x1a62606c6c51819 0x1edc3f882570e36 0x25644be83510712))) (q (q (w 0x315c35c84650f5e 0x31465c6846d1826 0xd0460683d9157e 0xbbc37287d4981b) (w 0x2eec29282070ee2 0x314e2ce80c502f6 0x1b94331867d12ed 0x81c3b8842d0faa)) (q (w 0x34454485250a52 0x31662ce890912b2 0x3162588c72d1621 0x3444844c5b8d8a) (w 0x1d2c17782071776 0x5e41a0859d18b2 0x316c1e184230842 0xd9c1a08c4d181a)))) (q (q (q (w 0x303649f87350b3a 0x198c49e86bf0cf9 0x1dc421687d50dca 0x2a2410385250a52) (w 0x240e498890301a2 0xf0c215881518a1 0xd041b381db00ba 0x24fc39a8903181a)) (q (w 0x2f0a626c3d90b3a 0x6fc17f81ed003a 0x1edc3f88a890a52 0xe241c580d1179e) (w 0x24244ba897d06a2 0x313455f8b8d12b2 0x240c606803507b2 0x31362ce893f0e6a))) (q (q (w 0xf0c61788150845 0xd9c62c86c50d72 0xd462683410b3a 0x24fc39a8903181a) (w 0xc3c34947358b3a 0x13541758a090616 0x5f42c785d3095e 0x24fe2a1868c9207)) (q (w 0x1e2424c8f51091 0x30361f5889d913a 0x3f4626c03502ad 0x12bc26a8a0898b3) (w 0x314c0be858f0ba6 0x1f40ed833f00d2 0x56262dc7cd0a32 0x11942ac4c5d81fa)))))))) (q (q (q (q (q (q (q (w 0x1e042ac4c5f8f5e 0x10b45c545538aa6 0x1ccc401455992e6 0x1f403d840498c3) (w 0xf3c39a896c98c7 0x210c47e88608e6b 0x319603c81c510c3 0x2fa435686ab1241)) (q (w 0x216447a888498cf 0xa5c02381110656 0x221612f838d167e 0x7d2634c71b0d35) (w 0x1aac5f44c6b84b2 0x95c36082b298db 0x8ec21083d90712 0x31be0eb8351077a))) (q (q (w 0x1c6c3d786b30d25 0x95c3db87f1188e 0xe244be8c450c92 0xf6462d8abf18ae) (w 0x31b44bb835112da 0x1cd44b7897512b2 0x11bc2a24c718b3a 0x20546234c738c22)) (q (w 0x25cc27f8b8b18e6 0x4441c64c7592ea 0x23fc12f83e710aa 0x1acc413897918ae) (w 0x140c216867d000e 0x14a410382190416 0x25641a88bbb0a4a 0xf944424c77923a)))) (q (q (q (w 0xd444bc8c5707ce 0x19ca442c91d12b2 0x240c26b806b08aa 0x221432486b30f5e) (w 0x25f463b80cb06d6 0x314c1e788150e12 0x109c63a853d0d62 0x14640eb812d18e2)) (q (w 0x25dc637891d0f9a 0x25bc4ac897518da 0x240e2ce873512da 0x27ca430c86100f1) (w 0x14943b887d50dca 0x14a42168bbb040e 0x315a637c90901a2 0xf0c21083d90d66))) (q (q (w 0xbbc33e817918de 0x1dc421687d50dca 0x2eec2928529040e 0xd9c481890901a2) (w 0x2564636897712da 0x167439a896f12ea 0x1d720bcc96d0682 0x2562481c8150e5a)) (q (w 0x5e60bc8c6f8f36 0x13fc5c585dd18e5 0x1924359867298e3 0x31e640a842698eb) (w 0x5e463dc3cf1265 0x31f6616852282f3 0x10cc51787011379 0x1f543b887b70a46))))) (q (q (q (q (w 0x293263fc59d0dca 0x27b2640c5e70bc6 0x82c641c5030a02 0x32165dd85250432) (w 0x442626cc4d0539 0x215c643c4ff0a06 0x23c435988fb13a6 0x96c38d87230eba)) (q (w 0x247462b819904be 0xe2c1c48bf10fe2 0x276c21583d9077a 0xd440968519103e) (w 0x187c4b54c898f6e 0x322e210842b07b2 0x1b244be8c7f1911 0x16743cd81d7145e))) (q (q (w 0x2004595869a98ff 0x95c3d4864f0e66 0x276c1ec838918ae 0xef463f881713be) (w 0xd440eb8c531916 0xd043cd85c7145e 0x25bc4b681790e6a 0x2ef2595c9590e6a)) (q (w 0x81c21989770c96 0x28bc0688bbb0a52 0x314e4b7859d1212 0x1b0463fc3c30855) (w 0x1cd46294c89903e 0x1e420bccb2b02f2 0x5e449942018402 0x3445dd4179879e)))) (q (q (q (w 0x2cae62d8c1a8e6b 0x2424629c0d1026d 0x72c0408a8101fa 0x10840da81d703b6) (w 0x20544be4c5b8762 0x1d82646c4271917 0x277c264c4c909aa 0x1eb440a87311006)) (q (w 0x76c0e5897d0102 0x15e42a84c8f991a 0x162435f86b308d2 0x25cc2e9867d0f66) (w 0x13fc2168b5f12ee 0x14a4103821b09fa 0x24240688bbb1792 0x25d43e685190b3a))) (q (q (w 0x75c1d984209923 0x1f543728c911927 0x316c64787b7123a 0x5e44b6859d1656) (w 0x1d7a595c96d0682 0x57a310c75d0c42 0x1b841754c5b80be 0x1bf403484f90ec2)) (q (w 0x323e5178c1b103e 0xd04647881f13b5 0x5e60bc8b2b12da 0xe8a4edc7890741) (w 0x1092595c7b30246 0x17542a84c8f8766 0x32462bc84690fde 0x5e61e781791265)))))) (q (q (q (q (q (w 0x23ba572c56f15c9 0x12ac39188b711fe 0x100403f83fe992b 0x1006163820487ff) (w 0x20250cc05b1431 0x201a64bc3430662 0x32662fb86330e92 0x12ac10c871d04d1)) (q (w 0x20a443988b7000e 0x236c46c88fb11fe 0x7b42d185ab0bd2 0x1ddc1b6482985fe) (w 0x1bd264dc667116f 0x12ac45a88fd11ca 0x327609083a2916b 0x199a64fc7b70fa9))) (q (q (w 0x1e143494ca18eee 0x329632682049947 0x10aa050c0a11509 0x2a161de88090e9e) (w 0x25da653c5a71775 0x329c48e821b0e12 0x10ac0a686309953 0x2a146548975102e)) (q (w 0x5b425885951412 0x10140c180c501b6 0x1f403d806917de 0x6a41868404950b) (w 0x25da654c18305d6 0x198c1598cab8d82 0x169c6538529040e 0x31b4655875e995b)))) (q (q (q (w 0x5642b3896f09f6 0x32a40378cad018a 0x95c07e8c470e36 0xe241c58c450fe2) (w 0xd443db8c9f0dca 0x181c2d3895912fa 0x31b61de8b8d07b2 0x31b4657c81f12e9)) (q (w 0x2a1455f83bd0856 0x32c6359875e98db 0x314463384fb12ee 0x327c372895918ae) (w 0x25f43db87f10e36 0x32a40378b8d0b4e 0x169c4be8c9f0dca 0x25d41ec82cd02f2))) (q (q (w 0x31b45428abf18a3 0x19b262bc17912da 0x32ce3568c678866 0x24744bb896f0436) (w 0x207c3848ac3196b 0x11e265bcc6d0dca 0x25cc4bb85430866 0x1d742b284dd0d66)) (q (w 0x175438d86310c66 0x283c62287f112f2 0xd443db86b10716 0x25644be891d12de) (w 0x207c5618b8d07b2 0x2afc6368c57196e 0x2a164b68179150a 0xbbc0628207194d))))) (q (q (q (q (w 0x1f52561c06917de 0x1c6c3454c458b4e 0x169c64f897c98af 0x1b9465bc97518db) (w 0x31dc4bb4cb9902a 0x329c5e4821b09fe 0x2fa263bc5a7123a 0x32c25f4c5a70d5a)) (q (w 0x25bc63888850e5e 0x31dc1b580cb09f6 0x256448e8be912ee 0x5ac00748858b4e) (w 0xb141618c718966 0x28ec01a8c2e9963 0xba459980bb02ae 0x1afc60985671962))) (q (q (w 0x2b0c166888508da 0x1ac03781810f6e 0x25f463b80c5030e 0x5e409684271972) (w 0xef448e8be912ee 0x25644b68a850842 0xba2442cb8d0b4e 0x3c5998a3b858e)) (q (w 0x30be0b481670966 0x2ec0608567152d 0x2ccc4b78c1312f2 0x221417486b10d4e) (w 0x25dc61780811962 0x604037806b17d2 0x25f463b80c5030e 0x169c5618959123a)))) (q (q (q (w 0xef465c812d059a 0x109c5c681790842 0x20544ba896d150a 0x22164b68a85084e) (w 0xf9c1c5819917e1 0x2fa62f881b29587 0x2212609c25f0531 0x25b45428427103e)) (q (w 0x28644048cb4910b 0x1b94215874f0e12 0x36c0b684b11412 0x5e40c183f117de) (w 0x108460d806907de 0x22164b688850766 0x3112542c0c50301 0x3446564c2f8f6e))) (q (q (w 0x95c65b890912ea 0x31de3cd83510712 0x3ec10380510561 0x31405b8975194e) (w 0x2afc0348183030e 0x95c28c836718ee 0xf643cd83510712 0x198c655875c98ef)) (q (w 0x3442d38ca70a52 0x1c6c372890912ea 0x25f465b87b70fe2 0xb9a655c79b07b2) (w 0x12c40058cad8596 0x329c0b680fb040e 0x61c06280b712ea 0xfdc1fa80690306))))))) (q (q (q (q (q (q (w 0x32c628c8367157e 0x32c463b84171955 0x1b94654806918a2 0x25b44428cb1196e) (w 0x27cc4bb4c5182f2 0x81c21689f38cc6 0x31b465385290dca 0x24244ba80d10b4e)) (q (w 0x311437289f298ef 0x14a41038771085a 0x3442d38ca71792 0x10841e1890912ea) (w 0x25b41b3895918a2 0x207c21349f3910a 0x25dc644875c98a3 0x14a464f84330dca))) (q (q (w 0x3440808a891052 0x181c1b3890912de 0x1c6c3cd83511586 0x18cc27985750a7a) (w 0x1fc45f885d50c62 0xe241c5897d0f6e 0x105c1a8879b0a32 0x32b2414c3d91896)) (q (w 0x3ec258800b0472 0x60c0c380b702da 0x2afc1fb83f500d2 0x20a628c83671052) (w 0xc5a413c827000d 0x20a46284ac384ee 0x27cc442896d02f2 0x20a41e18c4a9053)))) (q (q (q (w 0x27cc442896d06ce 0x4241c6482992b2 0x10841f98c7693e7 0xb407d4c4b8762) (w 0x60c0c382ef016e 0x306c65b80690dca 0x3ee28c836707e6 0x1b2c35f86b31921)) (q (w 0x25cc642867d0f66 0x1b9421684c112ee 0x81c10d84fd09fe 0x2f2463687b70a52) (w 0x247406885a7194e 0x1464484897512fa 0x312c07d8c8d0fca 0x25f41f98c7881f7))) (q (q (w 0x5e407d87951897 0x3ee414888512da 0x60c0c385951751 0xfc460d8069140a) (w 0xfa2442c81f084e 0x221407d489d913a 0x3ee414896d02f2 0x20a60038b0510a9)) (q (w 0x2f32424c84900f1 0x4242a3488588ca 0x11943484b0589fe 0x17cc3184ba98f5e) (w 0x1a944b74bcd902e 0x18ec3454c6d92f2 0xfcc40a842898ef 0x285e1858a1698f3))))) (q (q (q (q (w 0x29b2553c35f154d 0xec453f4a6d8d7e 0x2ac63608ab094ff 0x2c22555c35f1555) (w 0x15b45894b098d3e 0x19de35b86769627 0x2bf25fbc6c517ed 0x16fc5d24afd8f5e)) (q (w 0x27fe35189fe974b 0x2bca4e5c7a71395 0x1e8c5834af3876a 0x20b64168006960f) (w 0x1e2003c831000d 0x210c03c4831908e 0x1e642580789087 0xd6a423c88b06b5))) (q (q (w 0x22f4255435b911a 0x212e465850a8957 0x142a445c8cd0a15 0x238c323450b9192) (w 0x223647e88d68c8f 0x2142421c8fd1085 0x23fc448485191fe 0x229647f88a49123)) (q (w 0x239a45ec8ff119d 0x23fc41348c991fe 0x232e47f8ab4904f 0x22ba323c8ff0c8d) (w 0x23ec42b48af91f6 0x21ae47d886a90af 0x142a439c8fb10e5 0x23ec423450b91f6)))) (q (q (q (w 0x20f647a883c908f 0x21b2420c8f51081 0x23d4454486d91ea 0x233647a88ea9153) (w 0x20b2467c8f511e5 0x237c433482d91ea 0x1e46f800690cf 0x12aa03cc8df00f1)) (q (w 0x228441f44ab91be 0x216e450885a907f 0x21e242fc8a110bd 0x228443e48799142) (w 0x2226450888890fb 0x227a44cc8a11131 0x1e9c582489f9142 0x235e37e84b29143))) (q (q (w 0x1a5634a877f0d31 0x14e246fc3510715 0x18fc3bd48e38f1e 0x22fc417884b1066) (w 0x29a473c5d90bba 0x134429c48eb80a2 0xd5441548f389aa 0x13dc05348f586a6)) (q (w 0x192c3c848fb80b6 0x15543d7846891fb 0xd0462848ff8aa6 0xce41de8420956b) (w 0x1ccc32786e2960b 0x32163c3853498a3 0x32260d380bb0255 0x32363d487330d21)))))) (q (q (q (q (q (w 0x118a648c2170539 0x82414c4a1b9436 0x9645e14ca984b2 0x32b62ea86129957) (w 0x12ca655c25b1955 0x1f8c3e187c50e2e 0x1e2c2a84cb18fbe 0x32e62328691196b)) (q (w 0x61c0c180e102d9 0x155428984b29977 0x2b3e1b08ace997b 0x32fe03c88f70e45) (w 0x25ca542c1611509 0x1c0c2594cc19142 0x1492662c7171987 0x1c2c2594cc78a06))) (q (q (w 0x140c08080b49993 0x332e01e8298816b 0x4f409b80431785 0x333e0df813c999b) (w 0x17845264cd18086 0x10cc5be4cd38bb2 0x1a3266bc6af19ab 0x97c3518cd98c76)) (q (w 0x22bc2304cdb8f4a 0x1e7c5694cdd9062 0x138c26f8cd295a7 0x167c2d288be99bf) (w 0x338e219866899c3 0x339606580d313d9 0xdca673c42d0cd1 0x9245a94ce986ba)))) (q (q (q (w 0x48c300855099d7 0x33be219848099db 0x27f2678c0fd0271 0x12ca679c92f0dca) (w 0x230267ac7110dfe 0x20c267bc4e5104a 0x1a4267cc3e107c6 0x155a67dc45b0e36)) (q (w 0x84c5774ced99da 0x95c07e83a895df 0x10941f88bb299fb 0x1bfc3f04cff8856) (w 0x95c3494d018f86 0x340e33382970c72 0x341622286b50ce5 0x105e1d284170751))) (q (q (w 0x341e280859f0a49 0x9b2684c4dd0c29 0xfc4586426d90e6 0x3436121837a9a17) (w 0x1a4a634c25718d1 0x30b43bd4d0f8e36 0x1fca688c20d0c7e 0x10fa0c8c18f0322)) (q (w 0x140c2928527097e 0x210c42288a3104e 0x140c41481129a27 0x17642c3482989fe) (w 0x44a68ac5010b3e 0x15f42924d178bba 0x66409b4d198a02 0x6f42084d1b836e))))) (q (q (q (q (w 0x23642f44d1d864e 0x348638987e09a3f 0x348e40d880d1315 0x1dea692c319052d) (w 0x34642f44d278a02 0x34ae31e88ca9a53 0x344c293877b0872 0x34b642280050a06)) (q (w 0x1dec3f7868308c1 0x44c27f85dd0a8a 0x212442c8d071a5a 0x149a696c831115e) (w 0xa72697c525097e 0x14a2698c03d003a 0x10fc5374d338982 0x34de00388969a6b))) (q (q (w 0x14a269cc03d0279 0x2d6269dc4b9096e 0xd741e24b59901a 0x185a69ec37906f6) (w 0xeac1ba4d3f89ca 0x190c3464d4186ba 0x35162cf86129a87 0x1fc26a3c0490531)) (q (w 0x4d42084d4985ee 0x3cc0074d4b853a 0xa6a6a7c0e11a9b 0x12ca6a8c297002a) (w 0x35561188d5396be 0x25f26abc207052d 0x6f409e4d59901a 0x34ac3334d5b8086)))) (q (q (q (w 0x25dc10b8b7d0872 0x1b9438687051266 0x211c0f782969a57 0xea469682570162) (w 0x34ac3f0877d0f6a 0x33e44ac884506ba 0xf641ef83e107c6 0x3f468383670822)) (q (w 0x34ae03784da908f 0x2e644bb8b7d085a 0x1f0c3e284b309d6 0x24cc38687e10f0a) (w 0x356c42383210526 0x25bc09e803d16fe 0x1f82423c1c116ee 0x19246828ac7958e))) (q (q (w 0x34b64bc87051a02 0x211c35686a712ee 0x25d40e08b7712de 0x33e2423c7951032) (w 0xc840f58d4b1056 0x1c4499824f0106 0x81c385870d0e0a 0xf645ee4d5d8052)) (q (w 0x24cc1908d4b052e 0x12cc5ab83c500de 0x1df43e187c506ea 0x24246ae87e10f12) (w 0x101c0628d3d040e 0x25dc696896e97bb 0x2f7435686b10d4e 0x32406781870302))))))))) (q (q (q (q (q (q (q (q (w 0x24246ac8847018a 0xe468d8830908f 0xc7c149836d11ea 0x4f401e8d5b0822) (w 0x82c10d8d1297bb 0xf8c67c88f506da 0x2ddc01e8bdd07c2 0x20644ba81c1027a)) (q (w 0x211c4a380d11ab6 0x4da423c9091ab2 0xeac1b94bdd832e 0x8343334d2d86ba) (w 0x357e10d8c9a9abb 0x35861f383e51089 0x211e423881b12d9 0x24d26b1c79b1289))) (q (q (w 0x10c14e4d659962 0x35a6382893c9acf 0x2bd26b5c4f30c65 0x1c144a84d6d8f32) (w 0x35c627686329adf 0x2c026b9c3230539 0xb141744847908e 0x35de0348abe9aeb)) (q (w 0x35e625987c50fbd 0x4da423c84712e1 0x27b207fc0c901fe 0x4d430b4d7b8192) (w 0x35fe67e829a9afb 0xa726c0c2ff0535 0x201a6c1c03d043a 0x36162f98a05181e)))) (q (q (q (w 0x17bc04080691975 0x1afc22a4d878bee 0x35fe6bf813a9b13 0x10926c5c1bd1061) (w 0x8a26c6c3f30756 0x32ac1c54d8f90d2 0x96414b4d918712 0x32645864d938412)) (q (w 0xf45b04c99884e 0x36566c9882b16c3 0x342e2158d0b0849 0x211c4bd4d978756) (w 0xee3d7803a908f 0x24726ccc5130f21 0x3145064d9b908e 0x19d2506cd3d0cf6))) (q (q (w 0x19ea6cec6490d6a 0x2de637287d316f2 0x27b26aec63f1ab9 0x34c421f4d9f8c7a) (w 0x36861b0800e9a63 0x19926d1c1310531 0xfcc5684d9f9b3e 0x16b645d85ac95a3)) (q (w 0x22ee0dc81050275 0x1d5435f8b5f08a9 0x369e38f87f09b4b 0x17aa6d4c2451a79) (w 0x139430b86110372 0x2dec46588c311b2 0x36ae6838b9b19a2 0x4f26d6c5010a45))))) (q (q (q (q (w 0x19345bc4daf811e 0x12ae25588ec9b63 0x2df2443c8870655 0x20a2476c43b043a) (w 0x2d545bb8527031a 0x81c3364db38866 0x36d6062852106f6 0xdec1b0835f1a99)) (q (w 0x9f43494d4d86e6 0x31c26dbc7b10ca2 0x61c0c0806b00de 0x1ae46db4c719a9e) (w 0x1c6c38e8db992f2 0xafc43d88449b77 0x1fbc3f882f91a36 0x18f46388dbb0dae))) (q (q (w 0x61a15fc9330d92 0xbe66a7800f00d6 0x36e207fc1b701fd 0xf843f8871b0e42) (w 0x2a417c80ff108a 0xafc45f88cb1066 0x356c4768db312de 0x35741be87951266)) (q (w 0x33c2908d9e857f 0xafe6ae82bf0192 0x19345058da50cf5 0x91469e80f31a9e) (w 0x1c7c45f4d9f8e12 0xd644138833108a 0xf7c4768d1b1b22 0x1fcc3f88db51b4b)))) (q (q (q (w 0x25641e283df1a3a 0x204c4be8795057e 0x169c2d185ab12ea 0x24246ae896d0faa) (w 0x6c21c8d7a9b67 0x1ee43dd86650a4a 0x36cc3b787710fa2 0x24cc6cf89771aba)) (q (w 0x25c44b68909079a 0x204c4ba4d7b9b36 0x3146d88d4e9b3f 0xf3449982451a7a) (w 0x65c2084db192da 0x7d409e8137051e 0xbc452682c1036e 0x6040b380690102))) (q (q (w 0x7ac6a782f9030e 0x198c45f887d1066 0x1de43ba85010a06 0x356c292852911da) (w 0x303c405487d9266 0x1e544be87290f8e 0x196c2ea877b0f26 0x140425985230b0e)) (q (w 0x1c45f835b0af6 0x32b21adc37d1066 0x303c4ba880b0382 0x32b640987ad0f8e) (w 0x22bc52685e708bd 0x158c4b94db39172 0x116c6d985e3093a 0xc9c204868d0fe6)))))) (q (q (q (q (q (w 0x7cc35c829712f2 0x1e542798d110ebe 0x1cac656897d1042 0x10cc64b808105e2) (w 0x30b4334816713a6 0x83431f8c7105f2 0x25b41b3835b03d6 0x33c06489770dca)) (q (w 0x6040b0806912e2 0x61c035806f08b2 0xd841ba4cad818a 0xdec11882f91a23) (w 0x1ac0308cad078a 0x21f4062818700d2 0x36c44bb86e70dda 0xf343e787d31266))) (q (q (w 0x24244b88d9b0f9a 0x32da656cd7b12da 0xbe26bdc81f102a 0x3141bc836106be) (w 0x1a2c12f89589b67 0x341c5428d149b6b 0x2a161e88895105e 0x1f3c37786e70dda)) (q (w 0x1b2c1d58db49a2b 0x192445a837312f2 0x2de468386390f1a 0x25dc49982451b66) (w 0x13946be852896f3 0x232c45388c3087e 0x4d43094d7d9172 0x10c6be8d070bb2)))) (q (q (q (w 0xb6c14e803d0092 0x1f4c5bc86eb05ae 0x14a41228db29afb 0x1bcc26089331b67) (w 0x1e5468a89771afa 0x207c40a897512fa 0x35ec20383670fa6 0x64408281369a2b)) (q (w 0x36d61c2829a9afb 0x25c46cd8d151959 0xd0407d4cad9212 0xf3c6dcc9331a2b) (w 0x36ee4a383cb12da 0x32b66cd8971195a 0x361a6dec45b0ab5 0xcc63198c390662))) (q (q (w 0x20aa61cc5f317fd 0xe826dfc8b90c7e 0x20026e0c29704ae 0x363a6e1c7290f8e) (w 0x1dd43464d8f9046 0x371e5028abe9b8b 0x28126e4c63d0cc9 0x2ad41fa8abf1b0e)) (q (w 0x372e17b8c94956b 0x373617f82f7052d 0x1dea6bbcd77030d 0xeac67f4dcf8a06) (w 0x374e1ec8a129ba3 0x37560c681990c25 0x8c41ad83c506f5 0x1d821adc36703d6))))) (q (q (q (q (w 0x59c0408c970e56 0x5841ad8c7105f2 0x61c0c0806f00d2 0x21f406280c9019e) (w 0x1b946d889770dce 0x185c3ea84dd0976 0x24cc48481c10b4e 0xea26d8c96d079a)) (q (w 0x361c09383f904f6 0xd7c00685f30bee 0x277c4024d878f5a 0x28143198c0f09da) (w 0x33026c3c7ad1b0e 0xdca6ebc5d50be6 0x8c41af8d87078a 0x32ea6ecc6c918e2))) (q (q (w 0x1bc4b986330bea 0x115427f84ad09da 0x282c33d8a0d0d7e 0x2c4b887090c9a) (w 0x17545f84a0d8462 0x25bc1ef8d6b1977 0x372415f843312b2 0x25f43ca8a0d12ee)) (q (w 0x32b43648c711bb2 0x16ac2d1893312da 0x25c46cd89090faa 0x1a460788029bb3) (w 0x31c40c387290f8e 0x361e3d68d871a9e 0x13cc3ae8c5113c5 0x1ca43e382e305be)))) (q (q (q (w 0x61c69e86fd0662 0x2d2198cd4f18e2 0xd6407f89e382ca 0x20cc476897681ff) (w 0x31407f81eb141a 0x256419882311a7a 0x24244b88cad1b0e 0x353a07fc85f12da)) (q (w 0x20ca198cda9141a 0x1fc46d280c9019e 0x25641ef8d1d17e2 0x25f43ca8d5d057e) (w 0x16ac6ec88bf01fe 0x25dc4b687d50b46 0x24244b889330662 0x274a07fcd9b195a))) (q (q (w 0x1d8410384f3185a 0x325c162872b05d2 0x31c417c81670102 0x1bc034816106b6) (w 0x32406781870302 0x1b943e9887d018a 0x25dc07f86e70dda 0x32b46d889750662)) (q (w 0xf34499890912e2 0x27ba07fcd9b12da 0x33c6d489771aba 0x149429180c50192) (w 0x1f443dc87bb0f9e 0xf3449980ff0ee2 0x24244b88d9b12da 0x14f4231847e81ff))))))) (q (q (q (q (q (q (w 0x25bc26e85750092 0x1c746b586330c62 0x25f45f887f10baa 0x16ac4ba882f156a) (w 0x25c43ea8c450b46 0x37444ac879b1212 0xafe1a0842707b2 0x2de44be8ab512e9)) (q (w 0x129c36586e70fe2 0xd0421383d9059a 0x25f40628d768663 0x233437a8a851b56) (w 0x101c16683d1112a 0x13046d9897686b7 0x32ec4be472b8dda 0x25d44e98ab51ad6))) (q (q (w 0x20bc1ad86570a02 0x1f4c198872b0dea 0x225445788cd057e 0xb341b383d11126) (w 0xd0421383d90f36 0x24242038dd112b2 0x33044ac42bf92e2 0xcc62ea8d8d0be6)) (q (w 0x32621adc63d13f9 0x34c2198c3311b8e 0x140c080852716aa 0x330237ac8a71b2a) (w 0x2fa2395c5d50bea 0x2d5425980fd02d2 0x35ac319896f09da 0x21f62138b0d0e56)))) (q (q (q (w 0x1a44024845b08fd 0x137435986490f5e 0x18c44bc896f0aea 0x1c6c38e8d6b0c66) (w 0x24243f987f10baa 0x13340b484b2919b 0x1cac0c381810c66 0x109c43e8b0d018a)) (q (w 0xcc44be88cd07b2 0x31144ba835b12ee 0x25643cd86c90dd6 0x1cae4b889091b2e) (w 0x10ec6be89e31065 0x199c33687770a42 0x293243ecd5d042e 0x35f437a83230636))) (q (q (w 0x364237ac8b90f36 0xc8c1ab88cd9ac2 0x3240678d951066 0x21744be887d0dea) (w 0x22fc46588b90662 0x168c2d58975105e 0x25643cd87d5188a 0x156433946f59b2e)) (q (w 0x25e435f8649168e 0x12412b825f12de 0xb6c4bb829d052e 0x1b943e986ef05ae) (w 0x365c4ac872b0dea 0x24244b882bf1266 0x20ac0f582f8857f 0xf4461b889302ce))))) (q (q (q (q (w 0x101c1b382cd00d2 0x10fc0248ca885f3 0x209445f88a31066 0x32a412d89f88ab3) (w 0x6fc0978135071a 0x156425b86170372 0x24cc198897513fa 0x25640c3818105f2)) (q (w 0x31406480cf1b1a 0x1f3c292852312fa 0x1f443db87b90f76 0x1dcc3b3876f0ee2) (w 0x32b46cd80ff057e 0x149a07fc90912e2 0xcfc50141358a06 0x25c407f8dba857f))) (q (q (w 0x12dc27240ff9b36 0x7042d386170a46 0xcc64098d8485f3 0x1e4219fc6491415) (w 0x277c007851706c2 0x1be412482350966 0x10b433986790e0e 0x2f9c23289731716)) (q (w 0x1c22acc6490f52 0x61c5a3828100fa 0x2e2c6a789731a82 0x19d4216844b046a) (w 0x1b944b686731732 0x15644be8c9f079a 0x15663248a0b1266 0x1c1c37ac6f90965)))) (q (q (q (w 0x17542b18cc08e57 0x365c6b5863712b2 0x13cc1e6896d103e 0x24cc2ac85a712ea) (w 0x1566324896f1416 0x10b443ecadf1265 0x329c1e78529040e 0x29b463d49e38b4e)) (q (w 0x278c4ba83cb12da 0x25e42ac894701a2 0x25c4484897712de 0x1a7435686b10d4e) (w 0x184a07fcd9b01fe 0x17745e48547025e 0x15662d384ff0f3e 0xde24f1c6d10ef5))) (q (q (w 0x9240074a0381c2 0xdec1b0835f141b 0x19345054a8586ea 0x19943ba8522956b) (w 0xc4e189828096f3 0x10aa5f4c6ef13f9 0xc8c5e14c378682 0x151467d87ee98a3)) (q (w 0x17743f74c718f3e 0x353c6884c998f3e 0x90c118800f195b 0xf344a389331a9a) (w 0x1e843f94cbb8796 0x34c63db8cc187be 0x14da6bbc25f0535 0x111c33c8d7d8f16)))))) (q (q (q (q (q (w 0xd0c2788c489b0b 0x3126084838e89e3 0x361e1ab8359104d 0x40e083810313f1) (w 0x41e3d9811d1489 0x3636282850713d9 0x1fc21adc6e906b5 0x17bc3184d918ee6)) (q (w 0xbc22b4da58b66 0x86c3344da98a6a 0x36c645788b89b57 0x22dc6d54db388be) (w 0xf7c1c548b78436 0xd2458c4dab86a2 0x36ee111836c9633 0x371e41388ad08bd))) (q (q (w 0x4426e8c3cb128d 0xe24416819710b2 0x15b429b4dd9871a 0x2a963608aa49bb7) (w 0x377629c86710fc1 0x1f6a6efc23f17c1 0x1e3c29a4b6996d2 0x378e32486969bc3)) (q (w 0x1f7459887850ce5 0x1fb430a4de58e0a 0x37a63e189f49bcf 0x12ca6f5c7dd0fc6) (w 0x14644e94ded8f86 0x34445b4def89fe 0x37c62de84b2916f 0x1f726f9cd3707a9)))) (q (q (q (w 0x174467a84b30f86 0x1f1467a4df58b7a 0x37d66fa8b6899eb 0x37b26fbc1db1805) (w 0x1f8c3ee85bd0ba2 0x1c2c4fa8d789bdb 0x10426bccdeb0df6 0x17743084deb8382)) (q (w 0x37ee65889329bf3 0x1152455c8331155 0x16946724dfd8062 0x116c2a54ce58b3e) (w 0x3806149813c9bff 0x1d943ad83090e71 0x2edc3bc85468613 0x112458a4e038212))) (q (q (w 0x381e3df87ee9c0b 0x56a704c5b90a69 0x382e0778537004a 0xac2706c64f0f21) (w 0x384601a8e0f8632 0x2932709c0fd0aa5 0x14342994e158f7e 0x3866058810e9c2f)) (q (w 0xf7c70dc0390711 0x95c13c89590f42 0x387e27f85449c3b 0x251c710c21b12ed) (w 0x38563de8e149c47 0x19ca712c0f10a69 0x6c45954dfd9bfa 0x154c2ab8be50f1e))))) (q (q (q (q (w 0x38a62ea86149c4f 0x19d2715c48902ad 0x1a6a716c7e10f0a 0x1ea43968813161e) (w 0x38be1038378961f 0x38c63ef874b0fc1 0x2b044a383ad1a99 0x1ec413e83a89c67)) (q (w 0x1dfc5c24e3586c6 0x1dbc3ea4e378f16 0x38ee055810e9c73 0x3a71ecb331265) (w 0xb2a71fc0e301ea 0xbbc36fc2e70dbe 0x390e11c806b1c83 0x3916010802d056d))) (q (q (w 0x1124723c511001d 0x167471f853b0a6a 0x392e21685389c93 0x39361f083e31499) (w 0x1492727c21b0cd9 0x10cc45b4e518b3a 0x395671c86649ca7 0x293272bc59d0a69)) (q (w 0x55272cc5df0bae 0x6d42104e5b836a 0x168445c4e5d87b2 0x3986075853a9cbf) (w 0x398e1ef87a11885 0x361c1c64e6584be 0xc9c5e188451ccf 0xa6414d821d041a)))) (q (q (q (w 0x4ea734c3dd07b6 0x33c4134db59b6a 0x11746024e6b8192 0x27b2736c7a50212) (w 0xde2737c6e7041a 0x2112738c78d1a9e 0x169c3094e739b0e 0x19e273bc1c11ceb)) (q (w 0x16747254e79840e 0x96c12c89f89cf7 0x39f622e854a93f3 0x25e2565cacb1a99) (w 0x95c3438e7f8d2a 0x1de422d871b071a 0x1e842a3854b1932 0x3a0e19e875c9d03))) (q (q (w 0x2902742c1091d01 0x3a1e5f083731c8a 0x3042744c1b50279 0x1d0e1a58b0d0e86) (w 0x1512608ca2f1ad5 0x17dc0404e8b88ba 0x3a363b0880709f2 0x1852747cdc50a89)) (q (w 0x200a748c08d0112 0x1cb43d488010362 0x17cc40988009d27 0x41e23281069d2b) (w 0x279a5fec6b317f9 0x3a4c5854e9783ae 0x37944bb4b0b964e 0x353274cc69d0d56)))))))) (q (q (q (q (q (q (q (w 0xf3c4a383b7047e 0x3a7650589329d37 0x19d274fc3cd1ba2 0x3a8632487090476) (w 0x25b47508e9b1265 0x25dc48e86491d3e 0x25bc63686ab0d62 0x77c4ba4ea38d3a)) (q (w 0x16742d380ff1d4b 0x29041bc80c50a52 0x25c4216844b0772 0x192459786791a9a) (w 0xc4c5d44ea7923a 0x3042754c649168e 0x25d42ea881f03be 0x25f43db8c990fde))) (q (q (w 0x304638d87270e5a 0x3aae40f84f30ec5 0x30c0be81a10251 0x13dc28b816b00e2) (w 0x1d743b1872b0e0e 0x311c3db8e808253 0x25d4094881512fa 0x24244b981091d56)) (q (w 0x135c038412992b2 0xd2c0b3818102fa 0x3044094841d161a 0xdd41dc8ea912e6) (w 0x3c6a78a411a82 0x3a6c75382350492 0x4a649983cf128e 0x185c04084dd1529)))) (q (q (q (w 0x169c0da81cb03b6 0x2bac4a3897101f6 0x29b43848a0b12ea 0x101c32481290682) (w 0x2ac41d88a168253 0x2b7c1748493056a 0xd1c384823b0ebe 0x1d942498a5e89af)) (q (w 0x1ce4165881503fe 0x2b7c17486e1061e 0x24cc384823b09ae 0x1a9c48e83471d36) (w 0x3a8c34e812912f2 0x1ebc23289f68253 0x12cc62380810342 0x13ac27984f7084e))) (q (q (w 0x1cb439787270e8a 0x157c4b844d78baa 0x1ebc23285130aa2 0x12cc4ba8c470b4e) (w 0x1b943878a11193e 0x17544be8765084e 0x25c0e580808a2f 0x25c42af8a2a812f)) (q (w 0x10841db894701f6 0x28243d78465012e 0x145c40f873b188e 0x1fc42ea83d909ae) (w 0x1cb44be87b70fde 0x101c38d87270e5e 0x19447244097868e 0x256226bcba90abe))))) (q (q (q (q (w 0x2c141d889091d0a 0x145e56983d90842 0x2b0c13b82e10565 0x107c0e581db0102) (w 0x311c56983d90a2e 0x1edc4b884d712e6 0x1b944be8d7b193e 0x25d43b1875f102a)) (q (w 0x1852170c3471d56 0x1edc2ee8517036a 0x277c55f880289af 0x251a28bc7a9102a) (w 0x6844b88a9301f6 0x15442ad855f0932 0x9dc25980810bf6 0x2ea434a878b0c9e))) (q (q (w 0x135c4b987af08ca 0x13ac27b851712fa 0x3aac4ba82e109ba 0x25e1a38407012e) (w 0xb8652189d91a99 0x37dc0ef8abf196d 0x25c46bd84230856 0xf3c4a383b705c2)) (q (w 0xd1c04b89330dde 0x1a7c3568979123a 0x3a8c34e812912ee 0x3a7c55a8e70812f) (w 0x4a61e689331ba2 0x390c02b82770569 0x8dc6a783791482 0x25d42b18afc89af)))) (q (q (q (w 0x3f408481c112e6 0xd40628139027a 0x9cc1af82b506f2 0x2a8226bc23709ae) (w 0x135c4bc47458f6e 0x242409489770d3e 0x32ec1d683bb12b2 0x3a8c34e8237067a)) (q (w 0x25b41e689331ba2 0x192474f4129812e 0x1a9c356897912ee 0x25c4b68129123a) (w 0x126457e40978d3a 0x206c5518e9912de 0xad407e810912e6 0xef448483b112b2))) (q (q (w 0x4a634e83390566 0x22544ba81bf1091 0x63c21383d5103a 0x4ec17e83d9036a) (w 0xd44094838d0716 0xef401a89591212 0x1a7415982b50762 0xce4166809712f6)) (q (w 0x1c9c6f8412992da 0x2a8c2758cb10eba 0x1aac4b7881b0e1a 0xce4094823b12ee) (w 0x25b404b897b0d3a 0x25c42af8afc8253 0x2a2408480d112e6 0xf640d6895911be)))))) (q (q (q (q (q (w 0x72c21584270762 0x387a24cce971212 0x11944b88973188e 0x1a5428b8d7908b6) (w 0x13cc27b80810e5e 0xec463144d789d6 0x2040ed8bf7084e 0x135c3b18b270e5e)) (q (w 0x3a644b783470932 0x1dc42a344998d3a 0x25da26bc1091d02 0x206c6fa8499043e) (w 0x25c4bd81291266 0x8b4656412992da 0x3a2224ccd4d13b2 0x242415c842b006a))) (q (q (w 0xdd406280dd068e 0xedc34e89d906c2 0x27de1db8e868a2f 0x251c4fb881b0a2d) (w 0x25c4bd869d0252 0x1f04585412992da 0x1aac4b7881b1402 0x9dc11f829f12ee)) (q (w 0x84578451784f2 0x145c5f083731482 0x37ca28bc69d076e 0x36ec10f89f78422) (w 0x28061a880d11512 0x4045008d7912e1 0xd1c21183bd1212 0x28064b6897b1036)))) (q (q (q (w 0x2852536c6491549 0xa842108a158396 0x28044bb8a6d053e 0xd44621838d07b2) (w 0x9e44ac8517128e 0x25ec094825704ee 0x3792094c96d012e 0x1ab428bc9771036)) (q (w 0x1a7c28b4a018d3a 0x280448e812912f2 0x25c4bd869d12da 0x38b43258df08253) (w 0x8ec19e8b5f154a 0x14a228bc7051582 0x10b41bc8971018a 0x1e34325859d13ea))) (q (q (w 0x8fc5528e2d0cfa 0x145e3828517128e 0x145a4facb4712e5 0x340456345178d3a) (w 0x7dc5708ea89403 0x13f43d78b470f22 0x1f645c5852312e6 0x10b42258a010b3a)) (q (w 0x3414575867312e2 0x1c146f286491b3a 0x1a9c358897912de 0x25ec34e8517123a) (w 0x256228bc129012e 0x9e43f88a0187be 0x11945d486970e36 0x1dc427f89730f5e))))) (q (q (q (q (w 0x151422d869494db 0x2ea44b98c471c3a 0x29b42de84b30e4e 0x20344be85cf12e2) (w 0x37b44bc896f1032 0xcf45af4a6d8ba2 0x1fc41398d0e952b 0x25641bc83df1a9e)) (q (w 0x2a545608e33128e 0x1a4c1ef8c209543 0x12641d682a112b2 0x1d7c3978a089547) (w 0x251c560833d00de 0x12cc2758aa11546 0x1ed43e287c312fa 0x1f8440687890efa))) (q (q (w 0x25e44b78a6d0fc6 0x193c4e687e094db 0x29b64bc8a6d0f0a 0x1a5425284650ae5) (w 0xde412a82a1055a 0x19443358d4f085a 0x12641dd86390f1a 0x25cc62384d69543)) (q (w 0x10441698aa11752 0x25d44be83df0382 0x1cec3a789591212 0xeb41dd8819101a) (w 0x27343e284990fbe 0x24cc56084b3128e 0x1b94386870b0df6 0x135e4bc896f14da)))) (q (q (q (w 0x24723a7c45b1c3d 0x1aac34f86ad09ae 0x25ec094851712ee 0x247204bc69d012e) (w 0x1a4c4b782790d62 0x1a52094c69d1752 0x25bc48e846504f2 0x19244bb86ab0d5a)) (q (w 0x25644be872d0252 0x1e6c3ca897912e6 0x25c3c987970f32 0x193c34940978d3a) (w 0x193c5d441298e4e 0x1c2c3f044d78e4e 0x1acc19f45178ba2 0x29b6108882a867f))) (q (q (w 0x2a6640687a91531 0x20c2550c8731061 0x185c30980930336 0x6840ad4aa385ea) (w 0xed44ea4ac382be 0x1cdc1fa8802958f 0x208c451843c95e3 0x2bf62ce87e29147)) (q (w 0x2912578c7a915e1 0x2c9e08e87b30ac2 0x306c0408119074d 0xe9e1de83450666) (w 0x1dea608c63d1b7d 0x308645c884b0f7a 0x318e29387750cc9 0x86c1aa80c706d9))))))) (q (q (q (q (q (q (w 0x32de5e287d4995b 0x2992687c6fd1475 0x29e2532c3610772 0x13645c94a79846a) (w 0xc3418882049727 0x2ef62d38bbc9af3 0x1ebc35e84650d31 0x1a243b787ee8d33)) (q (w 0x35ee22e879f0bba 0x119a1cfca87073d 0x8bc007448d891a 0x2e3a6dfc241150f) (w 0x27415b4b8f86ca 0x341284df18566 0x1abc7294df38012 0x38ce1b1800e9c3b))) (q (q (w 0xa0a724c02508b1 0x840ae4e538016 0x9f41d24e7182b2 0x1c9c34d4e8186c6) (w 0x1f244024e858c9e 0x15745234e878bde 0x3a660e08b76948f 0x2cc43ee87850cf5)) (q (w 0x17415d4b318e0a 0x3a8e02f82ba9d3f 0x2114753c5e10fe5 0x200a755c7a11ac2) (w 0x3a756c3f50e62 0x3ac629a8eaf81ca 0x29ea759c8c109c9 0x90415d4a7b86be)))) (q (q (q (w 0x1fc202bc0571d6b 0x3ade3ce83e10e42 0xaea6e2cdc50a91 0x8c15c4eb98472) (w 0xfe41d04ebb8566 0x133c22b4ebd84ea 0x12ca75fc5370a6a 0x3b0e2e68ec18b76)) (q (w 0x14444ec878f06ed 0x383e1038e0e9d8b 0x2852093c365024d 0x3b1e215842307ea) (w 0x1d8c26580a309f5 0x1edc3f74ec98eba 0x3b3657b855a9d97 0x3b3e1d281ad0741))) (q (q (w 0x177456987710a89 0x10c421b89ec9da3 0x3b5627184809da7 0x2ed6350863b1769) (w 0x185a76bc4e30c29 0x156a76cc4e30386 0x115a76dc5150242 0x115c29c4edd895e)) (q (w 0x33663508cd89dbf 0x19e41828649050d 0x84722802f0576 0xccc50a4ee18016) (w 0xaea771c423084a 0x1542028c34500a2 0x17443f14ee58f1e 0x37c403182b69dcf))))) (q (q (q (q (w 0x306c59580809be3 0x1f40318a7e9dd3 0x3bac01182b29dd7 0x3bae53f82750666) (w 0x378a776c59d16f5 0x37dc60d4de38d6e 0x38c0074df79dc6 0x2cee3618b3a9ddf)) (q (w 0x36ce2ee85d91b65 0x156c713850d0af1 0x3bce1a28e9e9de3 0x378e13c87b11bc5) (w 0x180277ac77f0ce9 0x199a77bc1b10b22 0x19a277cc63b0d42 0x12ca77dc4370446))) (q (q (w 0x11744cc4efd8b7e 0x1c0e38187dc9dff 0x182780c4470a6d 0x26c0324f03813e) (w 0x18ec3508ce29e0b 0x3c1e2ce852299c7 0x39ce021803d1ce5 0x28ea784c1ff0505)) (q (w 0x193c6464a3b8466 0x3c2e40d8cb0991b 0x31d26b4c70d1ad1 0x1ae426b4f0d8e0a) (w 0x3b6e3d98eda89af 0x2e625c7c7b3171d 0x19246824b998e0e 0x280e1b08a029a0b)))) (q (q (q (w 0x2e125c8c6491721 0x1eac74a4b858f66 0x3af63d68ebc9d2b 0x15a756c8151d59) (w 0x1a845df40578d86 0x28ee3808a3a8d43 0x3aa205ac3590169 0x1ea45884bbf8d6a)) (q (w 0x2a563878a949623 0x2d32754c3b11dd5 0x1ecc6764b3b9676 0x211e1448846969b) (w 0x1d0a676c00b1c85 0x1acc75047438eaa 0x37de1d88df69c87 0x380a624c7a71891))) (q (q (w 0x1e9c4e44e038f4e 0x3a863cf8ed09393 0x291a746c8131d19 0x32405a4a478a1a) (w 0x111c2b68d7c816b 0x1e2c3394ed195d6 0x235e38788d69dd7 0x874193831f1785)) (q (w 0xe3c59f829b06ae 0x97c3d28049141e 0x36ae3d08daa9e1f 0xd443d2825f0719) (w 0x1247348f0e9e23 0x3242734c25f0f4a 0xe45074c918d5e 0x8c4121800e9e1f)))))) (q (q (q (q (w 0x218643081c69e27 0x3c562f985650c61 0xa0278bc3b30745 0x1e143288a8b15e2) (w 0x2bc63d486950d22 0x3c6610c820b1055 0x44a78dc0490275 0x44a78ec84910b2)) (q (w 0x3dc29c4f1f8156 0x30ae28a8c2a9e43 0x1094183809d183d 0xd7c1ba4c1f8856) (w 0x1bec2594f23801e 0x1f7428b85bd1e4b 0x3ca640d8f278fbe 0x5b2795c5bd0fbd))) (q (q (w 0x1f0c7944f2d8352 0x1f8c77385bd0966 0x1f147954f299036 0x3ca438586fb0966) (w 0x167464f470b9036 0x28763728a1c9e53 0x3622795c6ef193d 0x362633d8675099e)) (q (w 0x3732797c2c505d5 0xd2c55f4f31840e 0x2592799c42b084a 0x1e447b4f358dde) (w 0x3ce652083789e6f 0x3cee0df80430275 0x3cf63f983010fdd 0xf4279fc06b05dd)))) (q (q (w 0x1cb44034f419132 0x3d1647183789e87 0x3b9a7a3c23506f1 0x10cc6314f499036) (w 0x2fc27a6c6ab1e97 0x31127a7c5d507b2 0x1bbc6224f359e6a 0x3d4e18682e69ea3)) (q (w 0x132e3b184cb0eb9 0x3ab27aac45111c5 0xb0c1734ead8f12 0x3d6603782ea9eaf) (w 0x3d6e062820706f5 0x169c71c8cb70cce 0x1ebb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,222653386473476),(27,12645524643845),(28,69825297104947),(29,8523395679382683590806),(40,70124818809616195195641989),(43,8449514110450958409861),(60,222654191878160),(75,105),(80,12819243169),(90,382836206641291283),(125,53199119357137852752724021),(127,8117522247922920652841),(129,26295833830209098598187012),(131,69823436044575708728975513),(147,7896030720696392024215),(148,1108014716520554662),(154,46733807747091),(188,995364242830393397),(200,572024230804463647),(256,9224480046622017118371),(294,1026919682631073957),(297,4706083584322330994628697533776004),(298,1139531116543770772),(310,14647174191377277050914),(351,1062955626542694545),(368,117110337872041),(380,6815199141156370048997045548818448),(388,77380624464303882124443856),(393,1076460377775333538),(408,77077802664042572501409952),(415,127008962420909),(429,481942341511651369),(463,855785096552431766),(467,74356059173768196061970585),(502,4648863263041232551952),(511,139650863194294),(512,71032730632416633300484259),(523,77682560577619534917451926),(582,119311374540937),(588,12349513897),(597,200667986346060),(612,1153052361323290800),(613,1153052362061488304),(619,129208120172745),(628,77379554481080115515695264),(632,1153052360249286801),(645,14647120165776485146642),(651,16980590797),(681,999917878962077846),(684,4686035998007800537113),(726,3911142140323983687756),(784,8781713156156256133296),(803,14499618279578013556770),(827,8707903660212067082409),(842,1071984270166769830),(844,8781690628810659405990),(848,486445391383535689),(879,71635348849802178288959628),(890,130307497607372),(897,1153060609606901933),(901,2072769),(917,15906676954),(922,414377898519330841),(927,72241767348670681707782182),(929,1148546013185188017),(930,4686036009554215968823),(935,896281203341713493),(1005,1153060609606852828),(1018,69826371108926),(1019,468414498119122961),(1027,1153061708313116862),(1028,62870636635070971071570060),(1041,213857293451268),(1042,213862125879372),(1043,216056316706820),(1044,25692736069540179337207812),(1045,218255339962372),(1046,220454363217924),(1047,220459195646028),(1048,217706389553168),(1049,224852409729028),(1050,153388986351692),(1053,3252489),(1054,3285257),(1055,3350793),(1056,3285261),(1057,213858098855952),(1058,215507366297616),(1059,8117522243524337041449),(1060,220455168622608),(1061,14757800630218742456338),(1062,224853215133712),(1064,3219733),(1067,3252503),(1069,3350807),(1071,3350811),(1072,3541982045879048273936),(1075,3318049),(1077,3252517),(1078,3285285),(1081,3252519),(1082,3285287),(1084,3350823),(1085,3219755),(1086,1044961020786016300),(1090,574474001664461016664517189785),(1091,14905257468874591666192),(1092,3350833),(1093,15052948535398095282194),(1094,3187039),(1096,3219773),(1100,3350845),(1102,2361466997901248151568),(1103,3350847),(1104,423386199433338905),(1105,25390246441303525124358148),(1106,3219781),(1107,3252549),(1108,3285317),(1109,178672921362436),(1111,3252551),(1112,3285319),(1114,4021867644610805334060),(1115,31435797935126603150729241),(1116,217710416576588),(1117,436879402505281544),(1118,3219805),(1119,224307486343244),(1124,3219821),(1125,216061149134924),(1126,7951019037066774338459338620928004),(1127,3285359),(1131,15906586797),(1135,531458844581601302),(1137,990909029164671124),(1139,1416263397510015110796392331549878651709440004),(1141,62870636635070970534658181),(1142,3837377677625946963973),(1145,1067470223769706644),(1146,218256615301124),(1149,7416383839136856023180),(1150,9224480051571094864050),(1151,8191327264458147430550),(1153,9408902454662783312048),(1183,292185285143130409415026720791),(1205,4381456084685895986383111464607794),(1248,17047535735),(1250,99517749076121),(1251,8449599696438547857609),(1252,423386197889835030),(1253,436896996973273119),(1254,16980459741),(1255,391858252256043033),(1256,4058752127206357917737),(1257,1026937276695543890),(1258,8523224525002375504008),(1259,815244452360896658),(1260,99517145063570),(1261,9261373514976482222246),(1262,15100919969),(1263,17114816716),(1264,828761849185280169),(1265,4501537039771236974642),(1266,1807988108998335512592),(1267,9445602257235738886297),(1268,9445804950009054306449),(1269,9445872513899808170197),(1270,3911115109376611991556),(1271,262473817026242664836754456580),(1272,139103926231261),(1273,4353823444802960932889),(1274,1040457421494206550),(1275,307039657481141533968456368132),(1276,16624242828372074685399044),(1277,1026915284316102803),(1278,3984965149814423920681),(1279,486445391383207977),(1280,100064081485887),(1281,12148048019),(1282,9445746397716004733073),(1283,101167217918105),(1284,8707917141872414662796),(1285,1044961022799421613),(1286,1031423831544447122),(1287,463904850171019305),(1288,123708011561121),(1289,1153027620231028896),(1290,12953436321),(1291,126456052408487),(1292,7416383846284151431313),(1293,3763523139640452431888),(1294,130306959974522),(1295,4058752127205888016406),(1296,117110136520868),(1297,21762362033678585266511876),(1298,126457260343401),(1299,123706736386201),(1300,990910679572750483),(1301,9076798002144061595846),(1302,900825486979563565),(1303,15705317597),(1304,35667370430758769427669033),(1305,5071152112789361013399245108461742),(1306,75566055071195379099230367),(1307,139105000063189),(1308,100617327755396),(1309,1058471818326024355),(1310,572010485164728352),(1311,99517815996548),(1312,12148170884),(1313,117110337872019),(1314,9076770979996407218326),(1315,1139534415213011092),(1316,140204713017537),(1317,140754468946133),(1318,3911115109377417396240),(1319,9445804950007913652393),(1320,833265447134036008),(1321,1049449226176331828),(1322,8412440461270913384512),(1323,7859114700806403817619),(1324,959355791340642436),(1325,833258850064269364),(1326,139104060407987),(1327,69218419556783805007446152),(1328,97318120980524),(1329,7121258459103539544200),(1330,106115020038291),(1331,101167217713299),(1332,7859128224799693914259),(1333,9408839395470833500310),(1334,14647169687227289714692),(1335,47834460618772),(1336,69219378967641615043338372),(1337,574473094970082794893887996036),(1338,990912329042010260),(1339,140754468946093),(1340,125906430894243),(1341,101167217844387),(1342,106114751733918),(1343,8560158545546373832840),(1344,869295345141883030),(1345,74355727132375418508853392),(1346,125906430894228),(1347,1031417234474549380),(1348,30240126828564),(1349,9445881521099196866743),(1350,56631627382820),(1351,9076626847213192241302),(1352,8560320698775009566884),(1353,8560158544446727987336),(1354,112711553065124),(1355,8523368657784919367830),(1356,140204712976574),(1357,1153061709319864540),(1358,1153060609606656197),(1359,8560118012050081652872),(1360,162181052350480),(1361,14610258206123582955552),(1362,1139536614974103716),(1363,101167217877155),(1364,9335097462319832473764),(1365,99517413482644),(1366,1062977070912282820),(1367,70126146975189502417723528),(1368,1031425481348817032),(1369,138550008356917),(1370,1044961019779457187),(1371,1134990673343586328),(1372,824251651749822608),(1373,74355727132375419045830806),(1374,8560118009301034098824),(1375,140200686117008),(1376,11543257141),(1377,7969822189595405746312),(1378,1153060607928901785),(1379,8523220017553987543176),(1380,16980598988),(1381,101167217844373),(1382,101167217918121),(1383,12349513875),(1384,9408708773487305965718),(1385,572024229395619902),(1386,1062977070777532579),(1387,106115020243113),(1388,1139529467410686100),(1389,1139529467410686105),(1390,563003285440069652),(1391,1044961020786090148),(1392,12282388612),(1393,9445881521098324631742),(1394,8302034753246343725209),(1395,869299194036560032),(1396,1044961020786090153),(1397,8707908163813708046537),(1398,70124745022643749386526856),(1399,1026915276597567525),(1400,633902377916810274564417790120),(1401,74355948493304303560368272),(1402,531476438915391510),(1403,139653010940059),(1404,499958389490360388),(1405,35738288791561),(1406,140754468831325),(1407,140754468954332),(1408,17181941980),(1409,128107467563177),(1410,7121298991500185829529),(1411,255041944517008945423063318532),(1412,59380540940324),(1413,77380661420840772978475182),(1414,12953460894),(1415,9408879932814141145254),(1416,9445881511203122495678),(1417,8560248627436069265541),(1418,7969952822025031721093),(1419,129208187396292),(1420,11879653534),(1421,1062976521021759651),(1422,824254399589310608),(1423,9076798003793396162758),(1424,9076811514592278274246),(1425,1108014716520554694),(1426,9445872507302671352016),(1427,968391031162069145),(1428,74357129233564152391524505),(1429,7932955736791659724959),(1430,8560320698775009304709),(1431,1040457422299799716),(1432,140754468774052),(1433,125905692565650),(1434,3099206139966084235268),(1435,97318457319582),(1436,122607426191521),(1437,70126147164348933305843845),(1438,9445602264932320223377),(1439,3800358072196287201288),(1440,3800484172986323378212),(1441,69823915520289693616095396),(1442,9445881489759491457198),(1443,1040457422434017446),(1444,74356870835014338048475289),(1445,74357129233564152391721113),(1446,628941247846624910751009652919),(1447,9076838540034976899143),(1448,554002134774620196),(1449,8560320698774203957381),(1450,328785314464317460),(1451,14631002263),(1452,141304223744096),(1453,15704875175),(1454,9261256435132012273865),(1455,1062962223813861540),(1456,3837138964855463813125),(1457,8707894651364686012580),(1458,9445795929614049476777),(1459,455615133428830169469295992983),(1460,140754468774108),(1461,382835108740366361),(1462,16980345025),(1463,382851052867067929),(1464,8707903660214080315556),(1465,16980598910),(1466,9261328500421825994916),(1467,328785314934104084),(1468,3984965149814021595204),(1469,454914145604149268),(1470,3837377677627759034388),(1471,436884899660742676),(1472,752158315597078564),(1473,3579096243393221804052),(1474,7969961829224420925593),(1475,9261238420732495978649),(1476,486445941273698372),(1477,50583374045252),(1478,17047142519),(1479,968375087236694163),(1480,129757876101284),(1481,1031448573240443021),(1482,1031423832416952468),(1483,1130529413504868521),(1484,125909249663177),(1485,50583374045204),(1486,74357461157846844609806505),(1487,100617462104233),(1488,1139523417479159972),(1489,122610177499282),(1490,77380513734289947086135456),(1491,9261256434031359631513),(1492,8781695141208057897161),(1493,117110337872050),(1494,959367887847833753),(1495,4353927054535982620742),(1496,391843406298685460),(1497,106114751766686),(1498,4353895527688249614374),(1499,391847256133091353),(1500,9371972879432282349605),(1501,414377898519330836),(1502,69219341839917901845012500),(1503,69823915659915026832359586),(1504,454893802491289620),(1505,16624427273292065200537604),(1506,67626139820052),(1507,9076793500193768792262),(1508,563003285440184340),(1509,3800475185030400983044),(1510,77077323026176458893041824),(1511,382835107532316680),(1512,9076870067984168173734),(1513,74357129229057803381031049),(1514,3837359656632313847816),(1515,990910129817329812),(1516,1139529467276443796),(1517,531454996156563478),(1518,283744370790965268),(1519,1144019866925113397),(1520,869294245227561108),(1521,76472823191347002126565524),(1522,628947897159993720095179522198),(1523,1148545463832297670),(1524,4612154448320548675625),(1525,108308070047826),(1526,70125113957525223174881433),(1527,990887036046180497),(1528,572025880072405054),(1529,531478088451285062),(1530,70125113957525223174881425),(1531,905324691513983121),(1532,9076770979996205047831),(1533,9445602264933326987424),(1534,140203236565190),(1535,9445881521099734048990),(1536,9076798002144061571095),(1537,9445602261633785397393),(1538,531472590490353686),(1539,67626139820100),(1540,129208187396260),(1541,129207985578148),(1542,4648867771588662247440),(1543,140200551833744),(1544,3726688208735562776580),(1545,3837386668332527419400),(1546,1026913077574344741),(1547,12214247475),(1548,8560262142083443769413),(1549,106115691372688),(1550,8560284664479895593158),(1551,9445602261633181343881),(1552,544517586435451098012144985773925164531730),(1553,1076465322825826422),(1554,131407546130650),(1555,9445777922363506688176),(1556,74355948497810652570968233),(1557,9076798002144061104275),(1558,3837377677628765667349),(1559,572025879401341013),(1560,454892702778335252),(1561,334877398370301189759007086386948976476322),(1562,8560262142083443769353),(1563,1153027619828375712),(1564,77380661420849021329350871),(1565,1153027620231053345),(1566,1153027619291398207),(1567,117656267792479),(1568,130307229196461),(1569,531458844581601318),(1570,563017030879158357),(1571,139653010866271),(1572,391847256132993049),(1573,869295345208918142),(1574,4381396661448279423332175472566308),(1575,14362787959),(1576,1115653860228999157785186401443844),(1577,382835107532316694),(1578,463904850171043881),(1579,8818075149170713051174),(1580,7969714099905477402633),(1581,65289410679062857581273236),(1582,7969822190145161560087),(1583,8523395679932774949014),(1584,77380661420849021597835454),(1585,3984965149813551693844),(1586,2361390425161636970512),(1587,3984965149813551734820),(1588,9076838540037124382759),(1589,29620711947609596695445539),(1590,15436677225),(1591,1491063),(1592,4990047236500343923828957760905298),(1593,292183169190877664491053064261),(1594,129757876101316),(1595,4353927054535982620710),(1596,9408708773487305949344),(1597,11543748661),(1598,31435797966661147397750805),(1599,633883637500336694137533497496),(1600,38387305910397901178519568),(1601,3911092595229584539652),(1602,1130524467246309524),(1603,10256772556582583205911),(1604,117659959255191),(1605,17248559230),(1606,1148547113166889158),(1607,9445602264933259804825),(1608,3726571092053426774024),(1609,869299193969508505),(1610,4095654622005155168302),(1611,11879686302),(1612,572024230268117079),(1613,3984965149811403948052),(1614,74356870862036485904154771),(1615,69827377856604),(1616,486445941139071012),(1617,9261373541367982907558),(1618,8449410519962276364451),(1619,4612122914324044087316),(1620,3837170490052855488520),(1621,16624242828369326241873924),(1622,454892702174224403),(1623,17248559200),(1624,140754468700333),(1625,3984951630217771032612),(1626,9076820523440800456902),(1627,563009333223923732),(1628,609138438975003869461706629321),(1629,12349055041),(1630,74357571982444069276713110),(1631,4095654622002202001424),(1632,572024229194113079),(1633,1139541012484030637),(1634,139104127500461),(1635,50583239294995),(1636,139104127631578),(1637,3837107435809445978117),(1638,136187308481103552499790544900),(1639,436862909092601864),(1640,436871705521192977),(1641,38387305919409498479771664),(1642,3837377677628094578708),(1643,3726625148992582090772),(1644,4353895527687310065702),(1645,463926291654434857),(1646,3763460089245669244944),(1647,38387305919409498815537198),(1648,1837526928593756245),(1649,463926292661215268),(1650,32040113307019470929412117),(1651,887266307975430180),(1652,101167352160420),(1653,8560320698774204096645),(1654,792729203540041861),(1655,3837377677628564643848),(1656,83014805782536),(1657,586837986629301299864293244969),(1658,139105067180261),(1659,3911115112128210075664),(1660,1783495275789672464),(1661,9076843046387409870919),(1662,9076653868811559428119),(1663,9445602261634725028000),(1664,139103993372892),(1665,40878588658345829868817308748528033828),(1666,1062976521022054601),(1667,53332421550100),(1668,114905475432480),(1669,1153027619828457632),(1670,828761848849531013),(1671,1058442681066487971),(1672,101167217672339),(1673,2028451431934207563698445750501380),(1674,58337054090500026745225269),(1675,688333048816540419273290604562),(1676,52232909922324),(1677,427877700808679444),(1678,292768063391211537),(1679,14462679751585358856222),(1680,1139548160047939757),(1681,141304223744064),(1682,797194311400996900),(1683,4501537032623337676850),(1684,105784551419031454325391380),(1685,8707854109071898083501),(1686,106115154485412),(1687,46734747738132),(1688,572025878461554743),(1689,490942942623146004),(1690,802215371812533100444062482436),(1691,174274874851332),(1692,184665178586120197),(1693,46734680629268),(1694,7084364968207005712532),(1695,101553347930352102320373776),(1696,106115154485396),(1697,4353900032386247475235),(1698,436900847009046560),(1699,3837251552646923583513),(1700,4686022498752112500783),(1701,257511175503540295367609491477),(1702,12349513892),(1703,12148031637),(1704,468400752277372933),(1705,8707917164962293063844),(1706,71335257415373853759479971),(1707,743151116342337574),(1708,17249050750),(1709,292756517445337105),(1710,486445941138989091),(1711,3984965149811403989012),(1712,1765480877145907216),(1713,100067638698036),(1714,9445872497404179644460),(1715,3837138962656105013265),(1716,139104126533676),(1717,9445746397716005068960),(1718,51682885672982),(1719,1139541009933041716),(1720,9445746397716005101728),(1721,3837125451857222836232),(1722,8707921645472109142180),(1723,3837386668332997222408),(1724,8338788606713825362083),(1725,38387453524891685003911241),(1726,1022435876964696212),(1727,40877614981350712323733611348555407368),(1728,4095645585116200509448),(1729,3837377657284981891077),(1730,70126147119328882098208916),(1731,216057726263300),(1732,71335072983983906331328644),(1733,14610114065644726239257),(1734,3911101602428839280644),(1735,30225064149928122012286980),(1736,572022031244574771),(1737,3837170491702391414819),(1738,982955825293259964260374749202),(1739,1153027619761332384),(1740,9224480046622621491378),(1741,8117522247922920652924),(1742,1062976521022021796),(1743,17249067104),(1744,99517816127620),(1745,31433584114150981452881941),(1746,77380661308244186231382176),(1747,4686022498755132506159),(1748,564567156804165031984178462917),(1749,571992890495377430),(1750,50583642480708),(1751,220690126978818056),(1752,179777265418316),(1753,38387305919409498479984711),(1754,257510570782376071020819980296),(1755,1071984270166646947),(1756,58336574317506131696984108),(1757,454892702778163205),(1758,9076798001593969721415),(1759,125905424130194),(1760,4989943235330579381097316714094628),(1761,1153061708850094302),(1762,35667149065317487313469462),(1763,3173164278886158188548),(1764,486447590608248900),(1765,4095654622005155168305),(1766,499956736397221924),(1767,4501537032622934736915),(1768,12080619585),(1769,1153027619090071615),(1770,53332488216599),(1771,9408852910109280886809),(1772,2393537275542229060697059556999172),(1773,7859258841836089974932),(1774,626473226191728028211454714004),(1775,1031430429688012948),(1776,990910679572963476),(1777,1040457421293019305),(1778,140754468798693),(1779,4685972947612547407904),(1780,139105067049173),(1781,436884902143983641),(1782,17181941996),(1783,1026930672377978965),(1784,574464631308560197744541761668),(1785,1026919682362613907),(1786,17181941989),(1787,140750441865385),(1788,572010485164728400),(1789,140754468700204),(1790,584377824689863854081204355237),(1791,896281203341713430),(1792,1807965587151371051028),(1793,423386197889835033),(1794,7969952822025367265413),(1795,572022031244836955),(1796,9335038908376978964628),(1797,65289853518022462789566597),(1798,9224480051571229081778),(1799,6789163018730732920869),(1800,6789163018732611969033),(1801,999917878962077719),(1802,4686026979260921790480),(1803,990910679707459780),(1804,10256632927401948676119),(1805,4686004471159463534630),(1806,3726625148993387438105),(1807,531476438915391558),(1808,125347882672165),(1809,125356405497893),(1810,8117540287063797440665),(1811,5152341173534668555019712390946966),(1812,122602056712224),(1813,534850852836411352306643288212),(1814,9335115478367811109028),(1815,99517748903973),(1816,139105000038620),(1817,100617327624324),(1818,1040435979809480854),(1819,8375794705194437501081),(1820,68726725304412),(1821,10256632915856673923093),(1822,125905155538988),(1823,14295515285),(1824,6494037635399687618700),(1825,127008962355369),(1826,8560118005452541960325),(1827,117112149655684),(1828,1026937276964839561),(1829,990909030103941189),(1830,38387305887873854989656080),(1831,3984965149812410720297),(1832,121501739794452),(1833,1035923583082487941),(1834,4612172464368527310916),(1835,972894631594459229),(1836,32040113316027771239383056),(1837,6789090952341407989793),(1838,869295894963937313),(1839,14610384314612012785740),(1840,990910679573102745),(1841,571992890495377446),(1842,4685936901221664596009),(1843,14499672296930857369604),(1844,257522661737785275280213221401),(1845,1769961385082691605),(1846,3800421139085892444185),(1847,2535571101913720717392102952157188),(1848,7969822190145161576581),(1849,16624611794784794387357705),(1850,563003286044188704),(1851,4612122919273994133529),(1852,1044961022799544357),(1853,959382179283705925),(1854,4353895523839958917142),(1855,1071984267951915110),(1856,9076838516946373992598),(1857,9445804952208547356841),(1858,1108014716453175462),(1859,9445881518899301408958),(1860,88512363921416),(1861,4353895523839958990921),(1862,77077802713584915503775918),(1863,35667149065321336745279526),(1864,53332622319625),(1865,1153061709118496927),(1866,1148555359906701527),(1867,1153027619291472025),(1868,3578997148809330630676),(1869,1031430428882346029),(1870,1044961022799421484),(1871,70125113957525223174865041),(1872,572010484829044798),(1873,70125113957525223174865049),(1874,12953329760),(1875,4686022498754461417503),(1876,70125077104573321095487640),(1877,118479416344720865891827728),(1878,1148553157863170223),(1879,959366237305086084),(1880,66498890031626628634001540),(1881,1747441190741540880),(1882,70126146975193350909526149),(1883,572024229798092847),(1884,70124486732196270763475077),(1885,8560118009301034123397),(1886,9408668240540568248489),(1887,68916741670855888258367620),(1888,128657693253836),(1889,15705284821),(1890,7859263336088862007444),(1891,1153061705292906672),(1892,77380034150473625203245217),(1893,572025880072536158),(1894,628947897159989213746773057686),(1895,9076626847213796245663),(1896,71335183677954748685951124),(1897,32040260867454665727688722),(1898,3837359656632179630088),(1899,436900845800652817),(1900,436899746289295377),(1901,999917328065290387),(1902,1058471270181019780),(1903,564567156693471053444235296900),(1904,574473396020810952250481614981),(1905,1153027620231119017),(1906,9076798002144061472947),(1907,140754468831437),(1908,64986884076261718724296848),(1909,1062977070777917636),(1910,995351048690933780),(1911,117108861214852),(1912,345767763096353326624439670753715155042454),(1913,70125113998062017867710609),(1914,1112518865903722660),(1915,1144037465621422271),(1916,486445391383437348),(1917,3837377684774920298501),(1918,1053966022695665877),(1919,9371846778646071795783),(1920,8449581680390569533588),(1921,941344691298836612),(1922,900812295256481924),(1923,121501739794500),(1924,1035923583283822759),(1925,139102986444973),(1926,139103724937412),(1927,4685936917165052977193),(1928,463901001746030614),(1929,99517413499026),(1930,77380661308244735919653017),(1931,74356059205296692592320662),(1932,1787958191875989522),(1933,328785314934104086),(1934,25993897577256564964868112),(1935,10256777044239291965461),(1936,990909030104334517),(1937,828761847171793028),(1938,139104127500492),(1939,17181942010),(1940,121504558719084),(1941,572025878931537965),(1942,119859586490514),(1943,8707921645472109142156),(1944,743154968391180329),(1945,1153061705292906656),(1946,564555668651161381895395524653),(1947,201763470950416),(1948,99516809379972),(1949,436871705521209361),(1950,572024230804963375),(1951,1062946280693858437),(1952,224854423273516),(1953,1153061707843354814),(1954,8117526766917120196756),(1955,1031423832416870548),(1956,139104060285121),(1957,3984965149813551734804),(1958,486444290798067732),(1959,1004407728787923062),(1960,4612235513113774563373),(1961,7047448965910344532108),(1962,8449599694786998206597),(1963,6494042138999314997388),(1964,1062962223813861546),(1965,101167216762901),(1966,455616642962529967501560520789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x331a7afc41f01fd 0x33c4764f618192 0x3d9606885249ec7 0x19ec33a86c308a9) (w 0x1f827b3c78b0a1e 0x2f527b4c7130f8a 0x29741bc4f6b808e 0x112407a853694bb)) (q (w 0x3dbe38a84b29edb 0x24127b8c2311441 0x2eda7b9c1c1156e 0x1c047b74f7586a2) (w 0x3dce7b984109edf 0x2d8a7bbc7b715a5 0x256a5b1c2330e2a 0x2ac4fc4f798796))) (q (q (w 0x9b61368cf89ef7 0x1fca7bec0cb104d 0x1da41c44bf997f2 0x10cc4cb4f7f8eee) (w 0xe3c3b683869f03 0xe3e074837a870f 0x3e0e4cf80d11221 0x3e164a886ad1231)) (q (w 0x3e1e1ac81010719 0xa627c4c0ab0719 0x1246484f8b8436 0x2b4c72e86129f1b) (w 0x3dc6a04e5d8bba 0x3e462a0868c9f1f 0x3cfa7c9c6ef1611 0x97c1c34f3f8472)))) (q (q (q (w 0x3e5e0e1884c9f2b 0x10427ccc3af06e9 0x32d434d4f9b8632 0x13441d8830996b) (w 0x3e7e40687dc9f3b 0x1a2a7d0c5c90fc5 0xd747cc4fa38ede 0x3e9608a83a49f33)) (q (w 0x152a7d3c23f1549 0x7fc1404fa981fa 0x3eb631f81f49f57 0x3ebe11a82491c8d) (w 0x3e627d8cf191171 0x3c47cc4fb381d2 0x5f400f80649f6b 0x3ede42d8ce0803f))) (q (q (w 0x366416885301b1 0x6127dcc42d0cd9 0x8927ddc0f300d6 0x3ea7dec00710de) (w 0x22641ea4fbf8672 0x3f0e00b8a229f83 0x39e27e2c43316dd 0x3445b7836d085a)) (q (w 0x1f8273cc76b0eda 0x3b0c4d14fc79ad2 0x3f2e42b81129f93 0x12e630984b90c29) (w 0x3f3649c8d21133d 0x25027e7c4470a75 0x2b827e8cd690e12 0x13cc24d4fd3805e))))) (q (q (q (q (w 0x112c0074fd58d72 0xac5c984549faf 0x86c3b68b6a9727 0x3f6e3b6836c9fb3) (w 0x271a7eecfd91375 0x3141b64fdf8abe 0x1e427f0c76d0a6a 0x29415c4fe38b26)) (q (w 0x1dac7b24fe5813e 0x36fc59d8df09fcf 0xbc29a4df18c92 0x1adc6f8402f8a66) (w 0x3fa60688b7e9be3 0x14ea5a1cdbf1685 0x2f7c4e14dbf885a 0x26241e789349fd7))) (q (q (w 0x2bdc2aa4fed9566 0x61c2c7816c9fdf 0x3de44b44ff182fa 0x19243848aea9ef3) (w 0x3f7e2868fde9fe7 0x3fd630b857d0bd5 0x245a7fbc8e10bd5 0x292a577cc1515de)) (q (w 0x167429d4c158f82 0x3fee39686929ff3 0xe7a7fec1f70501 0x5fa7ffc25707b2) (w 0x10b47fc50018b3a 0x65c09d4ff9818a 0x330e2de8cc2a007 0x40164cb8a77126d)))) (q (q (q (w 0x1dac4ce8fc51361 0x26f470e89a4933b 0x3f9c4d249b1925a 0x26c44cc4e1d8f2a) (w 0x3f9e23485509363 0x17f4803c7310101 0x402660788051006 0x271c4de821b1fc1)) (q (w 0x14345158b4d0b12 0x27042328b8d0f26 0x2d363ca8799135e 0x3f45a68c531349) (w 0x2e343c984651c4e 0x7043cc89af1382 0x2d363ca898b136e 0x3144d28ad91fd5))) (q (q (w 0x26640248e99179e 0x7043cc89af169a 0x2b663ca898b136e 0x112c2598ae11b31) (w 0x135c78686491732 0x30c63b68c30969b 0x2dcc6188b4d1379 0x269406883cb1386)) (q (w 0x27045c687930abe 0x314e3ca8799135e 0x44c2bd81890c01 0x22f442d86130b62) (w 0x3bc445688b30baa 0x11f426f845b08c6 0x1f345f1842d0902 0x31c7f580fd0a32)))))) (q (q (q (q (q (w 0x12474c813b018a 0x314c4cc85790d62 0x1e4c4db81c115b2 0x1e5c4c58b8d025a) (w 0x1e543cc89af0f36 0x2b6622184b2936f 0x158c23284d71faa 0x270423285631642)) (q (w 0x1e4c3ca8799135e 0x26f435688b697c7 0x2dcc7ea8b4d085a 0x27042328b8d0f26) (w 0x1e543cc89af0ac6 0x1e545f189a51fd6 0x3f6c3248bb8916f 0x3145b98ae10f22))) (q (q (w 0x1e4c2e08a47005e 0x157428689c1171a 0x3fac3ca8799135e 0x3792523c795136e) (w 0x27045ac8b4d8d66 0x291c4d88feb0f2a 0x24b44db8607116e 0x4b41b383c70f2a)) (q (w 0x24b62238f0c916f 0x30524dbc6fb1991 0x25ea523c8b7101a 0x11342594bb98796) (w 0x3c0a60ac53917c7 0x1194250849b1eda 0x143422386b50abe 0x36665dc896c98a7)))) (q (q (q (w 0x1a745f34a47948e 0x2f9e35c8be69de3 0x25c2781c6571f8d 0xf24781859d1eca) (w 0x25da781c7c10ed6 0x291c4b880d11862 0x26847ec89b89f8f 0x3c0c7e34fdb8f2e)) (q (w 0x3c0e5dc8a47116e 0x348449a4fc7923a 0xdb47b282130b3a 0x3f86068876b0eda) (w 0x1f047f08c311309 0x2f244c44fe181a2 0x247c0688fe11fd7 0x22dc3b58fc71302))) (q (q (w 0x1d6a523c975148e 0x11fa7f0c72d0d72 0x2ff43ad845b09ba 0x26aa805c72d0d66) (w 0x2682806c46717fa 0x17bc664500f8e5a 0x13cc59288011fc2 0x26ac3e086b90e5a)) (q (w 0x1e643cb8793135a 0x1c143ee4b259026 0x13cc7f050118f82 0x170c6df847ca027) (w 0x1243588b55018a 0x116c23280fd12fe 0x14342ae8a2b14d6 0x17cc3cb89870f26))))) (q (q (q (q (w 0x2ffa515c7991306 0x261c3c987c1101e 0x1e644c185f30f2e 0x201427a8c0e96ab) (w 0x15443c388130c5a 0x261c3c984650ac6 0x17cc3cd895b0f2e 0x26240bc87991306)) (q (w 0x2ffe515898116aa 0x1243968e890661 0x26240bc8bff12fe 0x28ac4c080d116aa) (w 0x3c0c4c3898312b6 0x1e643cb8a47116e 0x1cb474a43318f36 0xcc47e3891e916f))) (q (q (w 0x1cb435c8af08663 0x1e42515c81508ca 0xbc0074a478c9a 0x2d5640d8a4a95e3) (w 0x2a2a5ffc79512f9 0x1cb45454dbf8e66 0x314c4b94e89902a 0x3a246274c538f32)) (q (w 0x3f1e27286109e07 0xcc2515ca2b0661 0x2ffc3cd89591d12 0x12ca80ac79712f2) (w 0x405e34e86730e0e 0x205439580492015 0x1e14198901712de 0x314c3e387c917c6)))) (q (q (q (w 0x25e45ff9015025a 0x1e644b94c538f2e 0x264a515ca2b2017 0x277a80bc6b10d5a) (w 0x31421685390b9a 0x1da410d8c310cd2 0x405c4bb90198f0e 0x314c5ff90151456)) (q (w 0x26e435690189457 0x40543cb8c531456 0x3872515c97117fe 0x101c69187df0b3a) (w 0x1e545b985190662 0x314e3ca89c31456 0x404270ece8912d1 0x40463cb89bf1022))) (q (q (w 0x1f7c37f85bd1991 0x404470e88111492 0x1bfe629879b0662 0x1e5c4df86b31cf1) (w 0x28ac37f87850f82 0x14647ed46ff98a6 0x1e6c7448958937f 0x28ac62986ff137e)) (q (w 0x1f047ee49bf8662 0x28ac62986ff137e 0x3443b58bc88dff 0x1c5638a8d04937f) (w 0x28ac37f89bf12e9 0x3a1c39984b2937f 0x313c4d583f31516 0x205c3cc87970f26))))))) (q (q (q (q (q (q (w 0x158c2168fd49457 0x26c40688b7d08ca 0x3c0c4d549b1934a 0x2a2e2ae8ba49493) (w 0x13a25d2c27f0101 0x3bf2629c5bf0ad2 0x2f45e68da511fa 0xfdc1fa81251422)) (q (w 0x29ac40b8ae307e6 0x166a05ec55d0be6 0x2e9434d41258a26 0x17dc3fc84ef08ce) (w 0x1e14318863709d2 0x205c5718a4889d3 0x2f23fcc7990f2e 0x2ffa05ec95f0a1a))) (q (q (w 0x1fe619889bf0ff2 0x17cc5088a050101 0xfcc1fb83f5189e 0x2ffc40b87f911fb) (w 0x266a3fcc331137e 0x1e645158a058b7e 0x2b8c1f980bc9457 0x1e4c3fc81791456)) (q (w 0x205c37f8407025a 0x1e6c19889bf17fe 0x14cc2b4900c817b 0x2e642ba47f997c6) (w 0x1e4c3fc81df09d2 0xcc44df8817025a 0x26ac62787870f0a 0x1f243e384b30f2e)))) (q (q (q (w 0x13a63cc8bff017a 0x12cc27481791409 0x1bfc4df8331080e 0x2f43e487c70f32) (w 0x1cb44bc44e997fe 0x17cc40387970ff3 0x26fc5ff881709d2 0x5e431944e98662)) (q (w 0x284454584ef12be 0xfd462784b30102 0x13a43fd83f307ee 0x1e6c05e87c70f92) (w 0xcc42038bff102e 0x14ea05ec6ff137e 0xdb43b480c519ce 0x1574356821b0eda))) (q (q (w 0x13a63ca8799135e 0x86c4e089b1137d 0x26bc05e89bd0d5a 0x13a2277c7950f32) (w 0x1e544de84ef0b86 0x36fa274c0bd137e 0x9fc74644ef8f8e 0x2c4458788f30e86)) (q (w 0x119c78187870e5a 0x30c406281df18a6 0x26ac4d484ef0966 0x205c3c98e87189e) (w 0x2f32277c7990f2e 0x77e277855d03be 0x1e644d48fd91335 0x1d0c2f98f428e87))))) (q (q (q (q (w 0x13a440b80bd03be 0x1e5c4bc89bf0662 0x26fc274881711fa 0x13bc4cd41df8662) (w 0x3bf480744ef8f32 0x17cc57188070f8e 0x205c3c98e8709de 0x13be20381790f2e)) (q (w 0x3bf43e387331001 0x259c4af85f30b66 0x5e427783f3189e 0x205c0ef87970f36) (w 0x26fc37f80bd09d2 0x247419884070f26 0x77e28a8790817b 0x3f22198cbe30cf1))) (q (q (w 0x1f7a274c5190b9e 0x13a43c2897b101a 0x1aec39681290d26 0x1e4c4ac897904f2) (w 0x2c2a274c79b0f2e 0x3a4c1fc84671632 0x1f044068a990d2a 0x1e6462789ad04f2)) (q (w 0x12ca277c6bb0e5a 0x20041a485f90996 0x2ffa1a4c80d2012 0xd22274c0bd09d2) (w 0xd2635d872d0252 0x121629a84850a71 0x13a64b683cb09d1 0x1bfe13c8ebb15c1)))) (q (q (q (w 0xe843a1c7891d11 0x9e43fdc3f30762 0x256405e879311fb 0x26c63cd84e917fe) (w 0x26fe3cb87991355 0xfcc1d888151dc5 0x26c43cb879b12ce 0x13a65ff80bd09d2)) (q (w 0xd224d8ca9917fd 0x2f413c900b0f26 0xd263cd895917fe 0x27064c083cb1345) (w 0x3443b58bb91fd5 0xd261a484e91382 0x25e24e0c7c11b31 0x1e5c5ff89c10692))) (q (q (w 0x2644324899c8693 0x1aec39686990d26 0x26cc4d3896304f2 0x2ffc05e87930692) (w 0x1e6c3cc879709d2 0xd2447e89588693 0x1e6c3c980bd17fe 0x402a1a4c79712f2)) (q (w 0x25f44e0880f1872 0x36641a487950f26 0x13a43cb897889d3 0x1a666518e9489d3) (w 0x23f634d8b030d25 0x1a6639686bb0d31 0xfcc1d889db1009 0x17dc093496384f2)))))) (q (q (q (q (q (w 0xec44b1839f0742 0x31e2093c27907e6 0x3af47748a11068a 0xd2440f8df6868b) (w 0x207e05e84e9171a 0x205c3c98127189d 0x17cc4b18958824f 0x4b43c98127102e)) (q (w 0xd2440f879b017a 0x1e241a2412789d2 0x17cc1f983b1100a 0x205c09389bf12ce) (w 0x13a43cb879b103e 0x2f63c980bd0692 0x19a2093cab71215 0x2f8a1a2c4330d5e))) (q (q (w 0x1da41a243498f8a 0x28401682b0868b 0x13a60298e7102b6 0x55240fc6b71675) (w 0x1bfc72289638142 0xed413c839f074a 0x7540af499180a6 0x269e02d8080933b)) (q (w 0x19a24cec05b1339 0x9c455749b38ed2 0x276e6078af2937f 0x3f82502c27d0d2d) (w 0x1c1478684670906 0x2943ae448397fa 0xd0c0ea8a18814b 0x28662e78e609423)))) (q (q (q (w 0x245a515cb1913a9 0xdac3344a499986 0x1dae3b587690a4e 0x57c08d80590101) (w 0x158456d4a6b82b2 0x2a6611d8aa89517 0x2aa63e485f91001 0x1a42557c6bb1d05)) (q (w 0x3afa2a7c8010a9e 0x20255bc537004a 0x19ea581c1e1039e 0x174a585c451048e) (w 0xd2c3b24b0f899e 0x2cee3e38c609623 0x11fa5c6c279074d 0x114458a4ba59436))) (q (q (w 0xed413c839e962b 0x2e3c71983a4979b 0x306a4c8c6bb1322 0x2f44844bfd80b2) (w 0x2ffc7e88f9e981f 0x36641e483cb0cae 0x1d7a61ccbff1382 0x16745f54c53813e)) (q (w 0x1e546918b4c97d7 0x25c25a6cc391b32 0x30e68058c0f15b6 0x2ffc2328e3717cd) (w 0x30e661c8d9897cf 0x184c0da840f1899 0x30c43b580c50a42 0x3bc42ea89770436))))) (q (q (q (q (w 0x2ffc2328c5f1c6e 0xd144b7476b823a 0x25d43b589770436 0x2d34607879b12b2) (w 0x260a3b5cc392016 0x256a618c79915b6 0x1e644c1879b17ce 0x25fa5f3c76b181e)) (q (w 0x30c44c08be7068a 0x1dac4c2821b181e 0x120a3b5cd99169a 0x1dac241cbff101e) (w 0x1ab410d8666969b 0x27ac3728b4d1352 0x203c3e087990ed2 0x263a3b4c76b17fe))) (q (q (w 0x86c4d98433164a 0x266c24189a90d5a 0x1f345ff87990ed2 0x27c478a44838ed6) (w 0x20043998737144e 0x1f0440784830be6 0x1dac6078bff0f26 0x35a47cf44839b32)) (q (w 0xf245ff89c10cae 0x25c41a289768e6f 0x159c39b856112de 0x38848058483181e) (w 0x2e421a2cd990e6e 0xd144b644838e26 0x4743a18f16868b 0x2ffc3c983f32016)))) (q (q (q (w 0xd166378c0f068a 0x2ffc3cc84ef1249 0x2472277c7cd068a 0x207c5704737868a) (w 0x3a3a1c78d04f2 0x1da608e85611c16 0xd8c00780531455 0x9e45c783a50ed7)) (q (w 0x26c41fd8737076a 0x2ffc3c984ef023a 0x17e458f44ef981e 0x323425184c70966) (w 0x119402f86bd110a 0x3c943ae481f8ace 0x3a4c58c84cb1552 0x1f0439686bb101a))) (q (q (w 0x1e4c2778c4f1236 0x13be1a28bff0f36 0x26c623e87f70095 0x49e27780bd024d) (w 0x2e3c1d283fb0ed5 0x49c08e83b5179a 0x9e48058bff0f26 0x1cdc13c87fb0e6e)) (q (w 0x3de2093cbff0f26 0x13be3cd812709de 0x240c2658aa90de9 0x1adc40a872d068e) (w 0x246c6278bff0f26 0x13bc3cd8345024e 0x153c0168a6a8e6f 0x1bf41fa82bb04a6)))))))) (q (q (q (q (q (q (q (w 0x13ec04f87c70c9e 0x1d8c55484b30852 0x1aec48184cb1d92 0x1cdc40a872d068e) (w 0x246c40f84ef077a 0x1e4c0938c4f120e 0x2ffc3cd80bd06ce 0x2ca404044ef868a)) (q (w 0x27a440387870622 0x1aec40988b70d32 0x246c2b285f30e5a 0x13bc0938c4f120e) (w 0x2f43c98bff068a 0x2f63cb89790f36 0x3a093cabb001d 0x5f21a2c0e501f2))) (q (q (w 0x2f942a981ab034a 0x13be3288a04834b 0x2e446ee8d010691 0x3c3438285310a5a) (w 0x153e3e18e0c8693 0x14540908fef0185 0x2bdc76d469986ca 0x1cde28a81210186)) (q (w 0x5443b5c1d51505 0x1fee4e681808f27 0x61c01985d108a5 0x207e073800e88a7) (w 0x51c3b548b781b6 0x3cf464a87ee8ed7 0x3b3c0a48a2a9367 0x1aec34b878d074a)))) (q (q (q (w 0x5261da82790f62 0x5544e0c02300c9 0x7a0d1c07b0346 0x9fc201807b0352) (w 0x1dac1d283a302aa 0xc45c8401f8f62 0x27a6786870508aa 0x1c346168f070fc1)) (q (w 0x2b0410d843319ae 0x213a4f5c94712ee 0x27a44f5484f9046 0x25bc28c86b10a2e) (w 0x7c3c4891d13d7 0x7e28c8571023a 0x27c66e88d9912a9 0x6ec309401f803e))) (q (q (w 0x10d621a8522940b 0x289e2198c7d16f5 0x28ae31e863f19c9 0x10cc3348a2719ae) (w 0x1b40c34aa98436 0x1f143e184b30ba2 0x24744f5800f00db 0x2aee2e889e893d7)) (q (w 0x27aa58fc7050fc2 0x251a4f5c01f02a2 0x61c0378b259582 0x30c0b584b30ba2) (w 0x27ac1b285150a9e 0x14642b8811d0f62 0x1f724f5c01f02a2 0x3314277869b0e82))))) (q (q (q (q (w 0x1ec43c885130a9a 0x9f41b186510ae2 0x3cb43fd4b29964a 0x2d3600687c30f8a) (w 0x4744f58e351652 0x7c0a885190ae2 0x27ae51389ba803f 0x24ba594c2571a49)) (q (w 0x2ace5598955079a 0x3a0200fc01f13e1 0x39c0078be78f62 0x47400f814d01b6) (w 0x156a00fc5190ae2 0x2aa44bb4bff8c02 0x303e48e901712de 0x1a6a618c70d0fc1))) (q (q (w 0x102438d821b1702 0xd245698c9912ee 0x1f843c287870f6a 0x25c23389730e1a) (w 0x25c459285610b9e 0x2f8c26984568693 0x1f0c3e2806d174e 0x1b62e780eb030e)) (q (w 0x247400f87b10691 0x31c200fc97d128e 0x7c4f843498d66 0x38542398d80803f) (w 0x102c5698ea10fea 0x184c26f840f0376 0x2e062ee8ed90c22 0x10425d3c59d1861)))) (q (q (q (w 0x30e64188cf9063e 0x22e2626cabb1a41 0x2b4c6838d2f0f7a 0x13fc0dd840b1c76) (w 0x1dec1aa810e989f 0x326456986d107c6 0x12e42cf88cb0f7a 0x22bc42d8c4f0c26)) (q (w 0x151423088ad1166 0x1774630c4ff1ada 0x36c2637c3c91276 0x1ef43df8461096e) (w 0x2b4c7508b8b0c22 0x311c6304c8d8bba 0x19fc1be812d12e6 0x15b44b8856708da))) (q (q (w 0x387a630c01f12fa 0x38643bd4ca38bba 0x326456986d107c6 0x167c4654cc38f7a) (w 0x313c66bc6130972 0x22cc457885b1986 0x35b4627c461115a 0x25342ee84ff1946)) (q (w 0x15b46308957129e 0x4b400f846d0ace 0x25b44ba867f06fa 0x16c42548722803f) (w 0xac246ac8d511f2 0x8e4073805312c6 0x2f345f38b25001e 0xed413c811d171e)))))) (q (q (q (q (q (w 0x31bc19e82b892c7 0x15c4236805f0d7a 0x19fc1be812d0a32 0x522630c3b504f2) (w 0x31844b8856d08ce 0x7e4be801f12c6 0x1c6c1d0878d11f9 0x1ec456987ef07b2)) (q (w 0x2cd20a4c5dd04f2 0x4744c848fd8156 0x258e1da82790f62 0x25b44ba801f128d) (w 0x1edc2ee89ac803f 0x7a4c8c7f10fea 0xd74503401f9f66 0x2cd61e68932940f))) (q (q (w 0x17746b64c6192f6 0x283611a8a0c98df 0x33967f881a902f9 0x3fc41d4807f0505) (w 0x1ac0074ce799ca 0x1ecc6738b251a4b 0x11a439b8151029a 0x339e0a6801f0ace)) (q (w 0x274a6c0cc9705dd 0x1e443f084fd0b3a 0x7f611981fd05ca 0x36962ad8af70ff5) (w 0x35e4174878b0db6 0x100236dc30d060e 0x6a42ad87fb0f16 0x7f436d84030362)))) (q (q (q (w 0x1ecc1ca8ce5169a 0x1d1c37141fd8e6e 0x1f7417489cd0db7 0x1e442898cc50fc2) (w 0x1e1c3e18da48ff7 0x7fc10187fa969b 0x2d340fe83a903ee 0x11a42b08b250f66)) (q (w 0x5440a6801f0ace 0x34940be41fd99ce 0xd8c2ad8b2515ee 0x5440fe878f06ca) (w 0x159c23487b3029a 0x1e1c3fd41fd803e 0x2c9420181b10ab6 0x7dc784856708d2))) (q (q (w 0xe8c18882830406 0x1ecc0fe83a5003e 0x25c46908c0e969b 0x6c430085bd128e) (w 0x18042de8c3099cf 0x339c1cf828300fe 0x1e3c1b1855b164a 0x11a40fe8b4d0f12)) (q (w 0x7c3d985610ace 0x1c1435f867483fb 0x70c42b8cf8969b 0x2e6c6b686131c76) (w 0x33da673c3e30bba 0x104425c8615064e 0x34bc42c8e3a9a4b 0x251a6d2ce151092))))) (q (q (q (q (w 0x70c6d24dbf8792 0x35b46928ddd8376 0x1dc43de87bf0e42 0x2b4c3fa897912e2) (w 0x3eda705c9730bba 0x5ac259810f0d92 0x1ac037800f0152 0x5340a881870302)) (q (w 0x30c2087c59d025a 0x1f0c36d4e198efa 0x331425987e305d2 0x80c037808102d2) (w 0x60413d81f703fe 0x534087818717de 0x38643c983a90746 0x25c46b68ce70b3a))) (q (q (w 0xf641f18c4712e6 0x4b46df89331c16 0x15c4236801f06fa 0x3252087c1fd123a) (w 0x12e4692831f08ba 0x1b461846db8822 0x61c035806502aa 0x15b45f78e190f26)) (q (w 0x43c59285cf01d6 0x1c846ee86da821f 0x2b4c3fa87bd0f7e 0x339a3c9c4ff0bba) (w 0x24cc4b98971174e 0x15c46df846d1c16 0x173c6188b2497df 0x24745f7c12d17de)))) (q (q (q (w 0xdf40fe810f0f12 0x2182087c97d003e 0x43c4ba41fd8112 0x311c6b68970821f) (w 0x1f145ab486192e6 0xdf42e78bef0302 0x51c0a1811d003e 0x47407e8861021e)) (q (w 0x25d44be891d021e 0x50e38287e0821f 0x5f22dec5bd0c01 0x1a0c3bd48618392) (w 0x43c4b64bef9932 0xa726eecbb9021f 0x102c3094e0b9d22 0x37444aa4e1d97e2))) (q (q (w 0x37760878ddd1c8b 0x2522738c09118c9 0x43e0878ddd1b32 0x38726c0c7091b01) (w 0x3ecc0874ddd8b4e 0x39e622e8ca2821f 0x9c40aa8053001d 0xed41d2876b0e6e)) (q (w 0x16f239bc11d0f66 0x1ac0aa81850392 0x3c5928af700a6 0x1e3c1b283630ab6) (w 0x4743d983b50e6e 0x16f628c857108d2 0x39c71987b3024d 0x4741da85bd01b6))))))) (q (q (q (q (q (q (w 0x1a2a093c5190ae2 0x43a2dec76f0fce 0x552093c01f024e 0xe94138876b116e) (w 0xae239bc05f076a 0xc1e1cb8403060e 0xc1a3b5cab9073d 0x7540e4876b0d8a)) (q (w 0xc1e087805f076a 0xed4183881f02a9 0xd8c1b2810f00be 0xc1e093810f0e6e) (w 0x149430980c51cb5 0xf244998e190b3a 0x251c4b98c4709fe 0x49c02f8567076a))) (q (q (w 0x25ca183c307021e 0x159c07e8c3f1ada 0x49e4f88127060e 0xc1e4a783cb1359) (w 0x55239bc56112e1 0x11f23f3c05903aa 0x25cc6368ab988ba 0x1e0429c842d12de)) (q (w 0xd4029800f151e 0x11747504e33876a 0x1dac4b7897307b2 0x38cc0aa81c90ed7) (w 0x38ce1da80eb0fce 0xd9452b81670ed5 0x3ac2e787e71c66 0x43c1da87370ae2)))) (q (q (q (w 0x7c4bc801f024e 0x1dae2b689708e6f 0x25ca39bc1270e6e 0x311c4bc896f1cfa) (w 0x1cdc07e811d0ed6 0x7e4f88127003e 0x202093c71d1931 0x39c3f381550392)) (q (w 0x7c4b6473780a6 0x1fcc7ff868c803f 0x1dae2a287710eea 0x43c503c3b5140d) (w 0x27641bd401f803e 0x209c4388266821f 0x15e58c80569c67 0xac200fc01f12e9))) (q (q (w 0x1cdc196823904ea 0x17746ee473780a6 0xcb419d80809bbb 0x25f2196c22b0562) (w 0x2ac2a4401f803e 0x394c032433b8a0e 0x72477b81570752 0x154c3c7807f00f6)) (q (w 0x1ecc2348b8517ca 0x1afc4bb4e53823a 0x20943df8d269cb7 0x1bdc47488e511ea) (w 0x1a24546871d0872 0x239631d83cb1612 0x44103824d059a 0xf24472424d8cae))))) (q (q (q (q (w 0x934019806b15de 0x1a740088e5b0cae 0x1ecc5f2848708b6 0x239421d8a8c849b) (w 0xba44bb8207090f 0x36641e4870d0d7e 0x284186869d164a 0x2b84007827b0752)) (q (w 0x2f9422d8081049a 0xebc0ab81c903aa 0x394c3d98699023a 0x2472126c01f0cfe) (w 0x388448e48e58532 0x1a7435f88e511d3 0x1e3c77b83a904ae 0xd42478b850aa6))) (q (q (w 0x394c3d9811d049a 0x4002126c01f0cfe 0x11147b7852300e2 0x1c633c8675085a) (w 0x239448e86a312ed 0x7dc03888e911cb 0xd402a82570506 0x2bdc77b81570752)) (q (w 0x144c03f807b0392 0x2f942a9878f09fa 0x1ecc22d8b851c6e 0x23a633f8e53023a) (w 0x1554289816d0309 0x185430b85d50b3a 0xc401484a509ba 0x121c4bb4be58f66)))) (q (q (q (w 0x2c9404b83c90466 0x7241038be5001e 0x4741d78157036a 0x19fc72987b30d32) (w 0x24cc386875e890f 0x2f961e5897b0792 0x3c77b81f70751 0x1ecc5c285530f1e)) (q (w 0x1c6c5d74d27823a 0xc64119875f12ee 0xf2414e89330e1a 0xf2c48e897b0d4e) (w 0x349c245800f040e 0x1a64243803500aa 0x7c33f8e530f66 0x325c38682ee890f))) (q (q (w 0x27c41e4893300d6 0x116468484a49a4f 0x15542ea8601095a 0xea46bc878b0c9a) (w 0x349c0078ae104f6 0x6d40e481d50102 0x4741d7851902ae 0x19fc72987b30d32)) (q (w 0x602684c487003e 0x2f4c57b86010b12 0x9ec1d48d790f16 0x4744d38ae1001e) (w 0x53c24387b30d32 0x19fc7298d0900aa 0x1b845f24bd3803e 0x3392164c34d0592)))))) (q (q (q (q (q (w 0xb241638cbd00de 0x1e2c007848b040a 0xe540d885550aa6 0xb2603f87b30726) (w 0x1fec495821b1375 0x2bdc03888e515de 0x2e1c2a984fd0a26 0x394c08e87b3170a)) (q (w 0x1a7c34640718cfe 0x122433c89770c76 0xa0c784820300e2 0x16c02a83a904ae) (w 0xf2c03f801f1ca6 0x19fc3d9811d006a 0x1ecc34c811d0592 0x2f4c02d814f090e))) (q (q (w 0x394c684805515c2 0x934474801f0cfe 0x17646a24071803e 0xb2626e8616849b) (w 0x25cc03883af128d 0x229c71d8d3480e3 0x1ef467088b910b6 0x86c10c86870fde)) (q (w 0x11742ee829d0536 0xd362cf85a50d4e 0x3a446d281271499 0x10242d2859f069a) (w 0x1e4c1f183e119ce 0x328c2ee8d6d09fe 0xdf4096891d024f 0x1c603883af128e)))) (q (q (q (w 0x25b21a6cb990965 0x16740a1407180e2 0x167469089768727 0x1dc41b685250436) (w 0x1f82243c7730f6a 0x1c3427e87871ca2 0x121c3f985d50aaa 0x25da245c3c91266)) (q (w 0x1f8c10d87551c5a 0xbb418c817b052e 0x7fc592870d05d2 0xf641d4825703ee) (w 0x49c4b987b30916 0xf2c4bd891d0d4e 0x122e1b180c506fa 0x39c06d800f128e))) (q (q (w 0x5041d7801f025a 0x1852038c96d00e2 0x321461841418126 0x1fee1e485cf1266) (w 0x1c400f88e592e2 0x23a61d789471b32 0x23a45c3c0eb12e1 0x1304451407180e2)) (q (w 0x23a635f8ed08983 0x2f4e2e78c850fc1 0x2a0a038c07112d9 0x4740ad81590136) (w 0x154570409b8f66 0x394c04d815b00ab 0x49c4b94be5823a 0xdf40968be5123a))))) (q (q (q (q (w 0x1c44b8867f003e 0x32f67d9894697cb 0x37744b94be597ca 0x122433c4ce792f6) (w 0x18ec0ae8a5312a2 0x1a9c201868d0392 0xc4412b820303ee 0x122c1d183a51232)) (q (w 0x39c06d800f15c2 0x116c08e87b3025a 0x389c7d9867f08d2 0x2e1c00f811d0f66) (w 0x25cc09389468407 0xdf40968fb3123a 0x2f94038820312e2 0x111c35f849a824f))) (q (q (w 0x3ecc47289468407 0xc460938519003e 0xc444f8835d06e9 0x1c609380eb00e2) (w 0x26c0ad805508d1 0x1563d9811d1c4e 0x1c64ba807112d9 0x120a04dc50d1629)) (q (w 0x49e5928c0f1666 0x3bdc0358e35001d 0x2a5c2328c5f034a 0x1a645928979024e) (w 0x7c08e80710f66 0x7c56d8971128e 0x1ed41a441a593e2 0x2e04324859d0286)))) (q (q (q (w 0x13fc04b896f181e 0xd266618cd68623 0x13fc188846d189d 0x311c4b98af51946) (w 0x25e43d8897112f2 0x4b43fd831186fa 0x6944a38071003e 0x69648e8fb313e2)) (q (w 0x100e27f8c731715 0x1fcc2ea8c5f024d 0x251c4b88b25090e 0x3c4bc8e3507b2) (w 0x1c400f80e701b6 0x3ac08e81a5018a 0x3ac1884127834a 0x694038812d128e))) (q (q (w 0x69407489f1024e 0x3a4414d4071923a 0x1c6038896c824f 0x696075870d17a5) (w 0x389a038c07112e9 0x13f42a24311823a 0x12267d4876a8907 0x2a5456f805308a9)) (q (w 0x69411d86c11562 0x1c41da801f164a 0x1a6622e84888917 0x264c2ee876b8d4a) (w 0xc4424589a91372 0x1c41da801f08d2 0x45406d815a8917 0x39c56180568ff7))))))))) (q (q (q (q (q (q (q (q (w 0x1fec36189bf001e 0x207a02bc3b500be 0xed408e8055151e 0x122c02b897680ab) (w 0x1a6202bc071003e 0x17744bc896f18da 0x11a418883b512e6 0xc4603883b5003e)) (q (w 0x3f4547881f02b5 0x25cc2ee89711ada 0x122e1da805f0ff6 0x2bcc05086c504a5) (w 0x57c29a84490f1e 0x173c50c81a5133a 0x1fec02a848b01d6 0x15c32b83b5003e))) (q (q (w 0x156038831100be 0x25cc4b88e7912dd 0xe4c20140578f66 0x26e44d589950bba) (w 0x1ecc3be80571342 0x3ac5ec405780aa 0x1543c080570143 0x2a644994057803e)) (q (w 0x1c44bb86c30792 0x26fc7eb42538efe 0x94c4a886c30942 0x7c02b805f0ff6) (w 0x1ecc2358071076a 0x1ecc4b9405780aa 0x122422e896e84a7 0xed434f82530bba)))) (q (q (q (w 0x2e6a188c97900e2 0x3f42ce815b018a 0x25c45608d6d1c32 0xed400f82530bba) (w 0x251c038831100be 0x1e0400f80a100ae 0x13a451c405580aa 0x3f45e68a8f074a)) (q (w 0x17740a487710a8e 0x9e43d883b512e6 0x7c038805512c6 0xf2c4cb401f92da) (w 0x25b400f89f080ab 0x25f40388a0712ea 0x15e0628c5c803f 0x14da038c2f10101))) (q (q (w 0x30a0a4cebf0062 0x94e00785151d9a 0xc4642483271aa1 0x44442a88591b0e) (w 0xd6401c87210bc2 0x97c5078f9513a2 0x247435489590913 0x122e00f812d1402)) (q (w 0x25b2274ca0d06f1 0x2894244448b8916 0x1a664ae892107be 0x1dfe35383df0911) (w 0x1a642b38961124a 0x159c4c14699825a 0x7c245869912fe 0x1e4c4af448b92f2))))) (q (q (q (q (w 0xe43b88a0f0a8e 0x1e4e2ee8ad31d42 0xe2465186870fe9 0x1e4a3fdccc10ee6) (w 0x207e00f8a01025a 0x246c49183df0ff5 0x122c40f87fb8bba 0x1fa4345481f803e)) (q (w 0x207c4b648e58ef6 0x258e12d8c94903f 0x1efc2d287f50712 0x32344cec7730f7a) (w 0x26844b383df1982 0x11b440f8929130e 0x122c29e85dd0ae2 0xc9c422448b803e))) (q (q (w 0x1fc446584111b9a 0x1dbc31e85a50c16 0x17642198669144e 0x259e717881f8bc2) (w 0x3c32129c7af04a5 0x12cc2e8818709a6 0x15343c8854f0f8a 0x26fe3d7864904a6)) (q (w 0x12bc36e845518e9 0x1e4406185990f96 0x26fc129854d001e 0x5342b387af0c92) (w 0x8d44b9814b02a2 0x94e0a683790492 0xe2c0dd81c31ef5 0x26fe01c86130712)))) (q (q (q (w 0x281e49e8433126d 0xc8414b82571d09 0x13f42a68523140e 0x1ebc2e884b30a9e) (w 0x24da2a7c59d202e 0x265a51cc93d144e 0x153c51c83cd13d6 0x61c0be859d0b1e)) (q (w 0x81c80b80290486 0x1dbc660454f86f2 0x281c40f89eb8cd2 0x281e80b893d126e) (w 0x1c6c3c8854d0d35 0x1ebc66087f50f6a 0xe2c05585248a9b 0x28e64138d870a06))) (q (q (w 0x4c00b8b7d1325 0x182c4228a390082 0x6ec0e1825b0a9a 0xc842088297053a) (w 0x7ac32881f7140e 0x7ae1039017049e 0xf5c44a88cf0e45 0x2fc43de8dcd0a9b)) (q (w 0x25da467ccc10fea 0x233c4b78207103e 0xd9c2a781eb059a 0xde410390170cfe) (w 0x163c58741eb92e2 0x1ac0c3817d0066 0x10441498a268a9f 0x11e423e860d0c12)))))) (q (q (q (q (q (w 0x159c0f5460d8866 0x7ae4ac8151029a 0x20ec026801311d9 0x6ec0e1825b1062) (w 0x1ab42088297053a 0x23b621d86689077 0x4441c587771b0e 0x20c442280a910ae)) (q (w 0x90c11885e1001e 0xc7c190893b119e 0xd9c103883b064e 0x26a423683790d5a) (w 0x4b40f585711336 0x7ae4ac867f029a 0x33043fa87bd197d 0xefc12981ea919f))) (q (q (w 0x21120f5c48b003e 0x50c12d859d1472 0x70c1c48d930022 0x2564007897b0376) (w 0x24cc19083cd0822 0x2902129c96f0d62 0xd3c1298c4d0a9e 0x25c41af83610f12)) (q (w 0x1ad45a9800e84a7 0x5440a6801f04a6 0xd7c1b0878d02a6 0x96c467425386de) (w 0x25dc1c48217103e 0x6ec80b895912de 0x281e19084110386 0x29042a7806b08a5)))) (q (q (q (w 0x5342b38a071266 0xdbc1a7815302a2 0x94c4b8867f12e6 0x7c1df81eb003e) (w 0x7ae00f8a010916 0x323445685a51195 0x2b4c23087bd0f7e 0x1ae434a42539946)) (q (w 0x1fd412b845b0e36 0x1dcc3b883890a8a 0x94c4af85dd1982 0x1492229c46d0cfe) (w 0x42c4fc454f937e 0xde24dfc3890716 0x7c2294a538486 0x7ac29e85710916))) (q (q (w 0x70c42d834888a7 0x118466e88ad1166 0x257c27f8af51946 0x114c1ef83e307c2) (w 0x14f42ee857108da 0x19fc00f812d03d6 0x21cc13441eb8916 0x3dfc45c87f105fe)) (q (w 0x167c3b7863d0c7e 0x19b451386690986 0x337c23c43498866 0x7ae0f5891c88a7) (w 0x1dbc7bf89630fe1 0x289c33485a50b3e 0x122e219821706b6 0x25b20a0c08f0281))))) (q (q (q (q (w 0xc4441341eb83d6 0x1c84088885510b2 0x27441ab83590332 0x97c5078f0f1f2a) (w 0x1e24626431187be 0x81c3344a99972a 0x3e547bf893e9587 0x24fe12f86a71e1e)) (q (w 0x1a5c34881f70625 0x2b7e261866c8627 0x25d2579c4391716 0x408841eb83d6) (w 0x21144188a3910ae 0x25e2000ced91baa 0x91c22a4af58912 0x2d4e0968af4961f))) (q (q (w 0x254c4ca8aa91371 0x14f45a944898912 0x289400f89590ae2 0x1a6634c89aa9373) (w 0x148a554c79304a5 0x1e4c4d04b53896e 0x11b42b386991552 0x1a6600f812d1372)) (q (w 0x145c38d87b50fe1 0x95c35989e90d26 0x30ca4d0c6491886 0x1fc4592871b0466) (w 0x19d426385170f6a 0x1acc786870513d2 0x15c43d7801f0c92 0x214c06a49b98d32)))) (q (q (q (w 0x83410e8503105a 0x10cc5138b7b0a46 0x3304103881e90a7 0x1d543da8ac916be) (w 0x25443868b011c62 0x1fc467d860c903f 0x30c43c287b51982 0x24bc429859d103e)) (q (w 0x26e460789510916 0x15c43d7867f025a 0x207e00f869912b2 0x207c4a589a1181d) (w 0x1a644ac85710f5e 0x2c3c556481f803e 0x22d43598b91096a 0x1b942ec86cb12a2))) (q (q (w 0x31145f887f110a6 0x255416687b70b4e 0x4b46cc8ab31296 0x19a240fc699103e) (w 0x10cc5e08a271456 0x36f430649b98436 0xe1c01c80fd0baa 0x268402a460d8712)) (q (w 0x207c80b86b11296 0x15c43d7801f12b2 0x183c20840558d32 0x207e23e8479051e) (w 0x25ca02ac05512e1 0x27a6236867f04a6 0x70c4674a2b8ace 0x272c692825b161f))))))) (q (q (q (q (q (q (w 0x33043de87bf1886 0x257c4a6899b0bba 0x15423685671456 0x25b400f86990cfe) (w 0x90c503893280ab 0xd3c5078a410492 0x3a44ac837506f6 0x2aa44b9469992e2)) (q (w 0x1a642b3846d025a 0x7ac00f805512e2 0x1564b6801f1402 0x7ae3098e710c21) (w 0xd2202ac0551239 0x1aac2198349951a 0x15602a89748d33 0x12ca515c02b08ad))) (q (q (w 0x136437d8a2b04aa 0x1b43f081870286 0x173c075856d02a2 0x1e1c3e28c1480db) (w 0x2d4226cc1431a02 0x24f43728cc1202e 0xf2461887e115de 0x2d443da8cc096a3)) (q (w 0x33cc3f04b518bba 0x33043da876f1862 0x13645a88f8512a2 0x25642e789730bba) (w 0x1542b0856d01d6 0x30c41274b51803e 0x1e241af88e30062 0x173c5d5837b09b2)))) (q (q (q (w 0x2e1c5a8891c970f 0x1b602a80eb00da 0x96c46781c30db5 0x2e1e2b0897296a3) (w 0x1ef43df8b510711 0x2b4c75080390fea 0xf7c49f8bcd9396 0x2e1e4ac8b870bba)) (q (w 0x24ac5e9c5dd1a61 0x2e1c5ecc91b124a 0x1542b0801f00da 0x1fc202ac97512da) (w 0x1efc692406d980e 0x2e1e1ef8cc10f7a 0x258a5f2c1bb1f2d 0x1ef43df838909be))) (q (q (w 0x3c3c01c87f50c22 0x1b6c3fa49638fe6 0x1dc43de87bf0a8a 0x1b6e2ee83df1982) (w 0x3b9260ac01f12b1 0x12ac37b4c338f06 0x12ae5848a8d0872 0x1ad432483131699)) (q (w 0x26825a6c4650f5e 0xf7c4a589950f5e 0x1ebc4d08946988f 0xf7c62386b115ea) (w 0x25e257ac53d0efe 0x7c57a8b4d969a 0x2bd6096853d0efe 0x122c4298ba7125d))))) (q (q (q (q (w 0xf7c0968c0f12a2 0x17845c3448ba02e 0x34c193840f13f2 0x86c5e0883b0196) (w 0xf7c4a589931886 0x207c12b8b4e881f 0x10cc429860d0fe2 0x25443c287870f6a)) (q (w 0x1ebc2078c0f0916 0x4b429e877f0912 0x305457a901707be 0x1c6c65a448992e2) (w 0x1dcc01c87f10baa 0x1ebc1c3838b04ae 0x1fd463483888917 0x2a5c2ea878b0072))) (q (q (w 0x119424580fd18be 0x1dfc24489790f5e 0x14f41ef8055025a 0x21540884489982a) (w 0x27c4244891c8c1b 0x207e2d28c948913 0x2e043fa87bd0f7e 0x26ac4ca85dd15a6)) (q (w 0x1df458f483b944a 0x310c12d883b1342 0x20ee4a383df18aa 0x27a4554877f1355) (w 0xf7c00f812d08da 0x272c58786da9357 0x26e412d89a90bba 0x1b6e1ef8c551886)))) (q (q (q (w 0x26724dcc2ff0711 0x214c2ee8ad30f26 0x103c36d894f12a2 0x4b44d5883b202e) (w 0x30541ef8489003e 0x1ef43df8b50881f 0x2b4c3c98c430fea 0x25342ee89cb1d42)) (q (w 0x339a36dc3df1336 0x7c09686db081e 0x1042207c489182a 0x207a36dc1b5064e) (w 0x310c20187f505fe 0x94c66087bd0f7e 0x249448c85dd0ff6 0x7c244840f1246))) (q (q (w 0xe4a207cc1507be 0xf7c66089630f6a 0x30cc08b84e88727 0x26541c985d50aa6) (w 0x4b429e877f08d2 0xde41908d568913 0xf7c1c4834f1266 0x361c3bc84348f27)) (q (w 0x3b6400088450716 0xc9c1478ba48003 0x430586090822 0x1e4c000c25b04b2) (w 0xf7c35883930bc2 0x122454c896f0efe 0x2d3429e80e9025a 0x4b429e877f00aa)))))) (q (q (q (q (q (w 0x2e9c4994393803e 0x1ed43b88a0713a6 0x10d61ef8cc10072 0xe241a7896712ed) (w 0x10d42f083df0002 0x4b429e877f01d2 0x10d64b79017003e 0x2a5a244c0fd0915)) (q (w 0x3f43d7846517a2 0xe2c38d897904ae 0xf7c01c87f50712 0x14f43bf89788917) (w 0x11942448c5e9077 0x122c2ea883b10a7 0xf7c02a8393086a 0x305429e877f081e))) (q (q (w 0x2fc44bd4393825a 0xd3c5ca443587be 0x1ac400083890f26 0x25bc2f0877f07be) (w 0x14f4074812d086a 0x25e42ea88528f27 0x1dfc1ef87930916 0x2122245c12d0a7a)) (q (w 0x116c7b583791e62 0x1fc4088855310b2 0xe1c3b9835901fa 0xf7c29e80010712) (w 0x132000c5e10baa 0x20dc3c9c29b1aa2 0x20946e5807504b6 0x1bb43f886e7192a)))) (q (q (q (w 0x265c4c987b7188a 0x1dfc1ef90170002 0xe2a000c5d90a7a 0x20ee1a7878f1802) (w 0x1ebc41d88530001 0x122c21a89790baa 0x154096877f0726 0x103c0748c1507be)) (q (w 0x1b2c76940018a7a 0xd6465087f10cd2 0xe4e3b9877706ae 0x23b2000c00112e1) (w 0xc4250440f843a 0x116c346443594e6 0x12dc5f288be8917 0x167430886130a46))) (q (q (w 0x1efc1c4814305fe 0x1fd43da87710f7a 0x23b61ef87f30072 0x184a41dc7831075) (w 0x1f8445f859d17ca 0x2c2425586e50de2 0xc9420844ab8f9a 0x448e49638386)) (q (w 0x259e61f88ec8003 0x1ef4554881f0805 0x26563fa87f30f7e 0x1ab4207881f0a9d) (w 0xe2412d89951352 0x1dbc3b887bd0f7e 0x1fcc78780390fea 0x4b44b38c3f07be))))) (q (q (q (q (w 0x25c40008c15003e 0x266c7bb89a28a9f 0x30541ef854f19ce 0x1d2c34a454f8002) (w 0x1c6c12b87df0fc2 0x1fd41c484670b3a 0x1dcc3da846d0806 0x2f64660892904a6)) (q (w 0x248c49285dd0ff6 0xf7c00f80010a9e 0x24c4f24001982a 0xbdc6c883888807) (w 0x3044334454f85e6 0x34c3a5c5210d2b 0x1fee10d8bc10196 0x25b240fc25f18ed))) (q (q (w 0x116c70940018002 0x97c353868f143e 0x23f612c88fc9253 0x331a4b3c0ed1a19) (w 0x2b6c00049958196 0xd9c4f8499d80aa 0x24fc3bf49ab933a 0x173c26c477f87be)) (q (w 0x27aa4f4c0eb09b3 0x24ec57786ad0bba 0x28640d2842d127a 0x26ac60a83c913d2) (w 0x69648e80550002 0x398c2a28b511321 0x1dc43de87bf021a 0x26b42ee8cc111be)))) (q (q (q (w 0x3de41ef877f0796 0x26ac0d28bd9025a 0x16e45f141a5803e 0x26ae1e6897a9323) (w 0x9145ca8a03147d 0x143458a89ab1266 0x119424449e981e2 0x21843004489952e)) (q (w 0x1ac510883b15ee 0x143429a85bb0486 0x122475f893301e2 0x1dfc1ef89ab12f2) (w 0x27a4078850d025a 0x15400f89591c8a 0x24744ce8001034a 0x12262ee8bcc834b))) (q (q (w 0x1e1c28789b70fc1 0x154050c0a10b9e 0x138442640018002 0x1563918c9511f2) (w 0x1fd430a82ff0d0e 0x1efc1c489cb0a8a 0x33043b987710f7a 0x3dda430c5dd07be)) (q (w 0x23e64b489611402 0x26764aa8bd3129d 0x1dfc4b983df0911 0x45ec88f9025a) (w 0x64b6801f034a 0x3a3a0d2cbf911bd 0xdea244c6a908ba 0x44ba477f8292)))))))) (q (q (q (q (q (q (w 0x1a9c49f83108003 0x8c4007431187be 0x24fe1dd849891f3 0xd224f4c23b1de9) (w 0xf244b643498d56 0x1b0471649eb9266 0x104420186169407 0x3df413088490386)) (q (w 0x3754088885510b2 0x34c0658a030b3a 0xf7c1a8828906da 0x2152503ce631b56) (w 0x14a4088801d1472 0x280c2ce89951baa 0x8ec50381ed06d6 0x36ac1ef82cd0e26))) (q (q (w 0x2bec5ea4a079cc6 0x98413184631062 0x216442b88271162 0x338250cc11110aa) (w 0x10443de83291112 0x17840dd8dd51982 0xf7c50c807700e6 0xa2409680971113)) (q (w 0x34c065896f059a 0x159c29e835106da 0x89a50cce631b56 0x222400386ab10de) (w 0x88c4bb422783da 0x149c219897690df 0x4b411380cb0a06 0x398c6d582cd0512)))) (q (q (q (w 0x281c50c886f12de 0x30544f58001025a 0x23b2113c5670a7a 0x2c1a444ca070bba) (w 0x218412989cb0386 0xd4406988ed92e6 0x23b250cc3df08da 0x222450c8a8910de)) (q (w 0xf7c1a889eb025a 0x89c2b8846d182a 0x1ef467042278002 0x1cc6ea8eab1113) (w 0x209c42c811100ee 0x4d2476c833105a 0x89c4b641358196 0x8fc4a3422792e2))) (q (q (w 0x251c1dd837293d7 0x41c5834f13d6 0x6c0364a1987be 0x214442480d505fe) (w 0x2ac088885510b2 0x216417f884880db 0x14943b88c870fe2 0xc9449b406d80da)) (q (w 0x28e60e18ed90822 0x148c292801b11d9 0xe243bc835706b2 0xf7c6ea8a3900da) (w 0x50c67a8a0280db 0x28644f5806d0b3a 0x1b629e8001025a 0x252c4a886ab0725))))) (q (q (q (q (w 0x27ae16d86648727 0x25441c986ab0866 0x17643bb892f1296 0x27141ef838b0072) (w 0xe4e1ef838b069e 0x23b428180ab0a4d 0x10cc1a4820f0442 0x24fc497894b12a2)) (q (w 0xf7c144812d0726 0x159c000806d0a7a 0xe22036cc15044e 0x328c3fa80390d0e) (w 0x94e1ef85dd04a6 0x43e0748acf021d 0x11b4129893f129d 0x89c000806d0ae2))) (q (q (w 0x89c4a3406d982a 0xe4e11b838e8693 0x41a4892f8776 0x43c4a4406d80da) (w 0x4036810f94b6 0x24fc4a6406d844e 0x1b6000822700da 0x2a22113c0d31b75)) (q (w 0x185a1a4c0d310de 0x21be0e184110126 0x23b442c82611092 0x36ac4ca8dd50222) (w 0x692476c3df1cc6 0x386461887870f6a 0x281c1a488ed0b3a 0x1b4000812d1582)))) (q (q (q (w 0x1b629e8c1507be 0x11741a4c2ff119d 0x272c65187f50386 0xf7c2ee886104a6) (w 0x398c036897304a7 0xbcc201406d982a 0x185c17b8402919f 0x178450244038822)) (q (w 0x27161108a8c91db 0xf7c2ee82531c35 0x1044467861684a7 0x1b60368946919f) (w 0x1b6036893f0001 0x289a502c1ed04d1 0x1a7c5d74a078d56 0x1b6036896c9433))) (q (q (w 0x25c21a4c6870691 0xf2c4a2406d80da 0x3cd44984a398776 0x3a41bd8237047e) (w 0x1edc51c83cb128a 0x2aca539c95b12d2 0x1a644dd4a998776 0xa241ef8b35132e)) (q (w 0xdec559823f040e 0x1a665598a9901d2 0x3912554c3bb1c89 0x1a641c9caa90726) (w 0x24fc4ce4aa98ace 0x2bbe11b837a933b 0x29cc5dc8aa91339 0x29ce6cc810e933b)))))) (q (q (q (q (q (w 0x3141bd499d933a 0x8dc1e689309553 0x251451c80e906f6 0x24c64ad89690796) (w 0x8b411e8117001d 0x17c074837b02b6 0x1a6634c8ab31532 0x24c434c8bb90725)) (q (w 0xf3411b893a8727 0x26b41dd80e906f6 0x24c41c98253060e 0x400f8a73133a) (w 0x24bc49c401f80da 0x268c1e583cd129a 0x4036801f1302 0x1fd40e18348803f))) (q (q (w 0x398c43089cb1d42 0x1b64b985dd07be 0xc1e60a801f0ac2 0x305400f8adb00d9) (w 0x36a470b406d860e 0x238c28b8456860f 0xdec1ba823d0f12 0x1b603689468693)) (q (w 0x3ac1dd84d90691 0x7c2b6806d0b9e 0x1b600f80a10002 0x1b60368e451b32) (w 0x2865218a7b13ad 0xd261dd80f106f6 0x600f800100da 0x25b200fc8331115)))) (q (q (q (w 0x1aac57c40018002 0xe4e2878e0880db 0x3761b080dd06ed 0x1fc2000c00112e9) (w 0xf7c3bd8e630d0a 0x14fc5f844d986a2 0x1edc1ef84d911be 0x6000897c89b3)) (q (w 0x29c228bc04713f1 0x3ebc29b453f81de 0xdea342c447165e 0x1dea34cc0ed0492) (w 0x21866ae863f0f9e 0x3d9410c820b1051 0x3702498c7351fd2 0x25c249cc3d90812))) (q (q (w 0x447689091262 0x260625f8ade9263 0x26763df85d90fe5 0x3da468087850699) (w 0x3a9c61c49d78286 0xdb41a788f51272 0x25bc4eb89770436 0x121c74c8cd1007a)) (q (w 0x7040688bcf1c32 0x24244b880971582 0x41b38289078e 0x121e1be89310b3a) (w 0x24c67b08f190e69 0x21bc39a8f191871 0x28044b881c11ec2 0x333249cc8ed1212))))) (q (w 0x3e0c0e08bcf007a 0x1ab43fd49119222 0x1fee2d2859f1222 0x2f0419380cd1955) (w 0x1fec4868fcd1bd6 0x96c2ce83c90286 0x91184b2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(3,222653386473476),(15,27204004159657835187290116),(23,990910679573217413),(27,12645524643845),(28,69825297104947),(29,8523395679382683590806),(40,70124818809616195195641989),(42,274854729019146898384798203934),(43,7969822190145160536085),(54,499958389288804420),(56,10604380207),(60,222654191878160),(75,105),(77,8449581681490282094725),(80,959367887847760037),(82,9445804952208547651729),(90,382836206641291283),(94,974901),(108,3099287210256935043076),(110,828761848245592211),(125,53199119357137852752724021),(127,8117522247922920652841),(129,26295833830209098598187012),(131,69823436044575708728975513),(135,864784047455862836),(146,9224371956933029716122),(147,31435650401695414199042065),(148,1108014716520554662),(154,46733808017427),(160,53332622581777),(161,139105000005852),(164,68916741670855888258506900),(188,995364242830393397),(200,572024230804463647),(209,4056954869442127651517530127909012),(210,40878142403238242036869424700306415669),(239,9224480046622352752787),(245,29319919527906968059756568),(254,3541982045879048273929),(256,9224480046622017118371),(257,8449581680390435315910),(275,454910295165779973),(294,572010485097603104),(297,38387748641262870066634807),(298,1139531116543770772),(310,2576118579079145463128063090114576),(351,1062955626542694545),(356,114905475416096),(368,117110337872041),(380,6815199141156370048997045548818448),(387,564567156804174040833103331528),(388,77380624464303882124443856),(392,38387748668272371189489688),(393,609136625549358428175966994597),(406,55616971036922052972101768),(408,70730720768154582065520804),(413,531472589483319315),(415,127008962420909),(418,117110136389781),(420,117110136447129),(422,1053968222054465737),(429,481942341511651369),(451,34088551759894),(455,101167217803417),(457,1139531116745236628),(463,855785096552431766),(467,74356059173768196061970585),(502,4648863263041232551952),(511,139650863194294),(512,71032730632416633300484259),(513,2251587654180648987944897420197918),(519,3837377684775725506565),(523,77682560577619534917451926),(538,574473094970082794893888233608),(553,2576128494387741050672339195822126),(577,950324398870159430),(578,8117526774615044055188),(579,2832539043191397356937967879003405020750585897),(580,35667112131296943449382950),(581,7342335623273948921894),(582,119311374540937),(588,12349513897),(597,2821384567595405048300251029292286458890403876),(604,53332622811168),(608,32946327961800136819097604),(612,1153052361323290800),(613,1153052362061488304),(619,129208120172745),(620,314474553264245066976278798389),(628,1031423832416747666),(631,9076843046385531412643),(632,1153052360249286801),(645,14647120165776485146642),(651,180755869978493892209957478404),(671,69219378967641615043338389),(678,37480796062675507020677164),(679,4686004453566807679023),(681,999917878962077846),(684,4686035998007800537113),(726,3911142140323983687756),(734,38387933203288546393972774),(774,14462634679850527547410),(784,8781713156156256133296),(803,14499618279578013556770),(827,8707903660212067082409),(834,69823915664425224804671636),(842,257522056869060610790890029060),(844,1031425481885556869),(848,486445391383535689),(877,725115278295638033),(879,71635348849802178288959628),(890,130307497607372),(895,70126220762173494709846185),(897,1153060609606901933),(901,2072769),(906,1040457421762928813),(917,15906676954),(922,414377898519330841),(923,55617339989819574268903557),(927,72241767348670681707782182),(929,8523427187535832834217),(930,4686036009554215968823),(933,17282012698857926440773156638615027716),(935,896281203341713493),(948,532378599941069271115811201170),(949,455617247499271786557034127433),(959,564565947767651436614963863700),(969,653663775470538107444107870224),(1005,1153060609606852828),(1011,6789163011584847675537),(1018,69826371108926),(1019,468414498119122961),(1020,17114718310),(1021,2542573537336939537879584001024471082918551586),(1027,1153061708313116862),(1028,62870636635070971071570060),(1039,35667370430758769628995625),(1041,213857293451268),(1042,213862125879372),(1043,216056316706820),(1044,25692736069540179337207812),(1045,218255339962372),(1046,220454363217924),(1047,220459195646028),(1048,217706389553168),(1049,224852409729028),(1050,153388986351692),(1053,67103352950424095817187383),(1054,3285257),(1055,3350793),(1056,3285261),(1057,213858098855952),(1058,215507366297616),(1059,8117522243524337041449),(1060,220455168622608),(1061,14757800630218742456338),(1062,224853215133712),(1063,152284642295812),(1064,3219733),(1065,4685786329110905841208892808740919),(1067,3252503),(1069,3350807),(1071,3350811),(1072,309520676970401376262718562339),(1075,3318049),(1077,3252517),(1078,3285285),(1079,436899745752399889),(1081,3252519),(1082,3285287),(1084,3350823),(1085,3219755),(1086,1044961020786016300),(1090,574474001664461016664517189785),(1091,14905257468874591666192),(1092,15053115188926145601621),(1093,15052948535398095282194),(1094,3187039),(1096,3219773),(1100,3350845),(1102,2361466997901248151568),(1103,3350847),(1104,423386199433338905),(1105,25390246441303525124358148),(1106,3219781),(1107,3252549),(1108,3285317),(1109,178672921362436),(1111,3252551),(1112,3285319),(1114,4021867644610805334060),(1115,10872889493),(1116,217710416576588),(1117,436879402505281544),(1118,3219805),(1119,224307486343244),(1124,3219821),(1125,216061149134924),(1126,7951019037066774338459338620928004),(1127,1967621532168772704276705341341726),(1130,1010196552852914960480541966382),(1131,15906586797),(1135,531458844581601302),(1137,990909029164671124),(1138,2576158204948905274243567503949862),(1139,1416263397510015110796392331549878651709440004),(1140,8707894644217054699668),(1141,62870636635070970534658181),(1142,572010485164548127),(1145,1067470223769706644),(1146,218256615301124),(1148,815246651384021124),(1149,7416383839136856023180),(1150,207990550842772254959538970628),(1151,8191327264458147430550),(1153,9408902454662783312048),(1160,23112782522029423170488196849488470313780451270679),(1172,549710667369599468961834393641),(1174,1139537714687418569),(1175,99517413531801),(1176,14647129172423903354905),(1180,4300321492092321063547257171124265),(1183,12148088985),(1201,436884902143959057),(1203,828761848849571973),(1205,4381456084685895986383111464607794),(1216,468429892825489444),(1224,9335106469518751998149),(1226,50583239565331),(1230,572022030372397118),(1232,344406633770663770250003176112629999919157),(1235,905319193217540233),(1237,16911966253),(1240,653663775507530689626870317060),(1241,314473646569893875051563532364),(1243,16980484314),(1244,4353931535042644164655),(1247,2393539753538112337270991728279556),(1248,900812295524974729),(1250,463926291520135173),(1251,8449599696438547857609),(1252,423386197889835030),(1253,436896996973273119),(1254,16980459741),(1255,391858252256043033),(1256,4058752127206357917737),(1257,1026937276695543890),(1258,8523224525002375504008),(1260,99517145063570),(1261,77078097622773474673238160),(1262,15100919969),(1263,17114816716),(1264,828761849185280169),(1265,4501537039771236974642),(1266,1807988108998335512592),(1267,9445602257235738886297),(1268,9113754549483296104617),(1269,3837377684774584688677),(1270,3911115109376611991556),(1271,262473817026242664836754456580),(1272,138551351476289),(1273,4353823444802960932889),(1274,1040457421494206550),(1275,307039657481141533968456368132),(1276,16624242828372074685399044),(1277,1026915284316102803),(1278,3984965149814423920681),(1279,486445391383207977),(1280,100064081485887),(1281,9335115476717939269796),(1282,10847144907794660253733),(1283,454914145604149284),(1284,8707917141872414662796),(1285,1044961022799421613),(1286,125906229436562),(1287,463904850171019305),(1288,110512529678481),(1289,1153027620231028896),(1290,12953436321),(1291,126456052408487),(1292,531485236082286662),(1293,3763523139640452431888),(1294,130306959974522),(1295,4058752127205888016406),(1296,117110136520868),(1297,21762362033678585266511876),(1298,126457260343401),(1299,3837377681477190885412),(1300,990910679572750483),(1301,1026932878649893005),(1302,900825486979563565),(1303,15705317597),(1304,35667370430758769427669033),(1305,5071152112789361013399245108461742),(1306,75566055071195379099230367),(1307,139105000063189),(1309,1058471818326024355),(1310,572010485164728352),(1311,99517815996548),(1312,12148170884),(1313,117110337872019),(1314,9076770979996407218326),(1315,9224480048271284650147),(1316,76473302842723912737194024),(1317,140754468946133),(1318,3911115109377417396240),(1319,9445804950007913652393),(1320,833265447134036008),(1321,815249400699977861),(1322,8412440461270913384512),(1323,7859114700806403817619),(1324,959355791340642436),(1325,833258850064269364),(1326,9335115471767519658132),(1327,69218419556783805007446152),(1328,97318120980524),(1329,7121258459103539544200),(1330,106115020038291),(1331,101167217713299),(1332,7859128224799693914259),(1333,534855083523274103454310801556),(1334,14647169687227289714692),(1335,47834460618772),(1336,69219378967641615043338372),(1338,990912329042010260),(1339,140754468946093),(1340,125906430894243),(1341,101167217844387),(1342,106114751733918),(1343,8560158545546373832840),(1344,869295345141883030),(1345,74355727132375418508853392),(1346,125906430894228),(1347,1031417234474549380),(1348,30240126828564),(1349,139102651064473),(1350,56631627382820),(1351,9076626847213192241302),(1352,8560320698775009566884),(1353,8560158544446727987336),(1354,112711553065124),(1355,8523368657784919367830),(1357,1153061709319864540),(1358,1153060609606656197),(1359,8560118012050081652872),(1360,162181052350480),(1361,14610258206123582955552),(1362,1139536614974103716),(1363,101167217877155),(1364,101167217803285),(1365,99517413482644),(1366,1062977070912282820),(1367,9445804952208480247977),(1368,1031425481348817032),(1369,138550546104385),(1370,1044961019779457187),(1371,68916741670855888258367625),(1372,3837386685926861209608),(1373,9335092958719869878472),(1374,8560118009301034098824),(1375,140200686117008),(1376,11543257141),(1377,743151119899574340),(1378,1153060607928901785),(1379,8523220017553987543176),(1380,16980598988),(1381,101167217844373),(1382,101167217918121),(1383,12349513875),(1384,9408708773487305965718),(1385,572024229395619902),(1386,1062977070777532579),(1387,106115020243113),(1388,1053962173867958469),(1390,563003285440069652),(1392,12282388612),(1393,9445881521098324631742),(1394,8302034753246343725209),(1395,869299194036560032),(1396,1044961020786090153),(1397,8707908163813708046537),(1398,70124745022643749386526856),(1399,828761848849703060),(1400,8117540287063797285010),(1401,3837377678728411848740),(1404,499958389490360388),(1405,35738288791561),(1406,140754468831325),(1407,140754468954332),(1408,17181941980),(1409,106114550341785),(1410,7121298991500185829529),(1412,59380540940324),(1413,8707894651364685750405),(1414,12953460894),(1416,9445795942808658911377),(1417,8560248627436069265541),(1418,8449581680390569140357),(1419,129208187396292),(1420,11879653534),(1421,1062976521021759651),(1422,824254399589310608),(1424,9076811514592278274246),(1425,1108014716520554694),(1426,12081004609),(1427,968391031162069145),(1428,797228950245154852),(1429,7932955736791659724959),(1430,8560320698775009304709),(1431,1040457422299799716),(1432,140754468774052),(1433,125905692565650),(1434,11543748673),(1435,97318457319582),(1436,122607426191521),(1437,9445881518899972595902),(1438,9445602264932320223377),(1439,3800358072196287201288),(1440,3800484172986323378212),(1441,69823915520289693616095378),(1442,9445881489759491457198),(1443,1040457422434017446),(1444,74356870835014338048475289),(1445,74357129233564152391721113),(1449,414377900465856589),(1450,139104999874753),(1451,14631002263),(1452,141304223744096),(1453,15704875175),(1454,9261256435132012273865),(1455,1062962223813861540),(1456,3837138964855463813125),(1457,8449626716386507464867),(1458,9445795929614049476777),(1459,455615133428830169469295992983),(1460,140754468774108),(1461,382835108740366361),(1462,16980345025),(1463,382851052867067929),(1464,8707903660214080315556),(1465,16980598910),(1466,9261328500421825994916),(1467,328785314934104084),(1468,3984965149814021595204),(1469,454914145604149268),(1470,3837377677627759034388),(1471,436884899660742676),(1473,3579096243393221804052),(1474,7969961829224420925593),(1476,486445941273698372),(1477,50583374045252),(1478,74357461171357093333377177),(1479,968375087236694163),(1480,129757876101284),(1481,69219342056131922356371597),(1482,1031423832416952468),(1483,1130529413504868521),(1484,125909249663177),(1485,50583374045204),(1486,74357461157846844609806505),(1487,100617462104233),(1488,1139523417479159972),(1489,122610177499282),(1492,8781695141208057897161),(1493,117110337872050),(1494,959367887847833753),(1496,391843406298685460),(1497,106114751766686),(1498,4353895527688249614374),(1499,391847256133091353),(1500,16911966261),(1501,414377898519330836),(1502,69219341839917901845012500),(1503,69823915659915026832359586),(1504,454893802491289620),(1505,16624427273292065200537604),(1506,67626139820052),(1507,9076793500193768792262),(1508,563003285440184340),(1509,3800475185030400983044),(1511,382835107532316680),(1514,3837359656632313847816),(1515,990910129817329812),(1517,531454996156563478),(1518,283744370790965268),(1519,1144019866925113397),(1520,869294245227561108),(1521,1053968221517553861),(1522,1842025578270933025),(1523,1040432681274597526),(1524,4612154448320548675625),(1525,121509256011858),(1526,70125113957525223174881433),(1527,2576168112700459921436119235354674),(1528,572025880072405054),(1529,531478088451285062),(1530,70125113957525223174881425),(1531,905324691513983121),(1533,9445602264933326987424),(1534,7121303500597371281545),(1535,5152341173534742342002605238239382),(1537,9445602261633785397393),(1538,531472590490353686),(1539,67626139820100),(1540,129208187396260),(1541,129207985578148),(1542,4648867771588662247440),(1544,3726688208735562776580),(1545,3837386668332527419400),(1547,12214247475),(1548,8560262142083443769413),(1549,106115691372688),(1550,8560284664479895593158),(1551,9445602261633181343881),(1552,544517586435451098012144985773925164531730),(1553,1076465322825826422),(1554,131407546130650),(1555,9445777922363506688176),(1556,74355948497810652570968233),(1557,9076798002144061104275),(1558,3837377677628765667349),(1559,572025879401341013),(1560,139104999932077),(1562,8560262142083443769353),(1563,1153027619828375712),(1565,1153027620231053345),(1566,1153027619291398207),(1568,130307229196461),(1569,531458844581601318),(1570,563017030879158357),(1572,391847256132993049),(1573,869295345208918142),(1576,1115653860228999157785186401443844),(1577,8781713156152967176329),(1578,463904850171043881),(1579,8818075149170713051174),(1580,7969714099905477402633),(1581,65289410679062857581273236),(1584,16912842817),(1585,3984965149813551693844),(1586,2361390425161636970512),(1587,3984965149813551734820),(1589,29620711947609596695445539),(1591,572010484829167638),(1592,4990047236500343923828957760905298),(1593,292183169190877664491053064261),(1596,9408708773487305949344),(1597,11543748661),(1598,31435797966661147397750805),(1599,633883637500336694137533497496),(1600,38387305910397901178519568),(1601,3911092595229584539652),(1602,1130524467246309524),(1603,10256772556582583205911),(1604,117659959255191),(1605,17248559230),(1607,9445602264933259804825),(1608,3726571092053426774024),(1609,869299193969508505),(1610,4095654622005155168302),(1611,11879686302),(1612,572024230268117079),(1613,3984965149811403948052),(1614,74356870862036485904154771),(1615,69827377856604),(1616,486445941139071012),(1617,4686004472810408943686),(1618,8449410519962276364451),(1619,4612122914324044087316),(1620,3837170490052855488520),(1622,454892702174224403),(1623,17248559200),(1624,140754468700333),(1625,3984951630217771032612),(1627,563009333223923732),(1628,609138438975003869461706629321),(1629,12349055041),(1630,12282175540),(1632,572024229194113079),(1634,139104127500461),(1636,139104127631578),(1637,3837107435809445978117),(1639,436862909092601864),(1640,436871705521192977),(1641,38387305919409498479771664),(1642,3837377677628094578708),(1643,14499618276828831719456),(1644,4353895527687310065702),(1645,463926291654434857),(1646,3763460089245669244944),(1647,38387305919409498815537198),(1648,1837526928593756245),(1649,463926292661215268),(1650,860275499691294860),(1652,101167352160420),(1653,8560320698774204096645),(1654,792729203540041861),(1655,3837377677628564643848),(1656,83014805782536),(1659,3911115112128210075664),(1660,1783495275789672464),(1662,9076653868811559428119),(1663,9445602261634725028000),(1664,139103993372892),(1665,40878588658345829868817308748528033828),(1666,1062976521022054601),(1667,53332421550100),(1669,1153027619828457632),(1671,1058442681066487971),(1672,101167217672339),(1673,2028451431934207563698445750501380),(1674,58337054090500026745225269),(1675,688333048816540419273290604562),(1676,52232909922324),(1677,427877700808679444),(1678,292768063391211537),(1679,14462679751585358856222),(1681,141304223744064),(1684,105784551419031454325391380),(1685,8707854109071898083501),(1686,106115154485412),(1687,46734747738132),(1689,490942942623146004),(1691,174274874851332),(1692,184665178586120197),(1693,46734680629268),(1694,7084364968207005712532),(1695,101553347930352102320373776),(1696,106115154485396),(1697,4353900032386247475235),(1699,3837251552646923583513),(1700,4686022498752112500783),(1701,257511175503540295367609491477),(1702,12349513892),(1703,12148031637),(1704,468400752277372933),(1705,8707917164962293063844),(1706,71335257415373853759479971),(1708,17249050750),(1709,292756517445337105),(1710,486445941138989091),(1711,3984965149811403989012),(1712,1765480877145907216),(1713,100067638698036),(1714,9445872497404179644460),(1715,3837138962656105013265),(1716,139104126533676),(1717,9445746397716005068960),(1718,51682885672982),(1719,1139541009933041716),(1720,9445746397716005101728),(1721,3837125451857222836232),(1722,8707921645472109142180),(1723,3837386668332997222408),(1725,38387453524891685003911241),(1726,1022435876964696212),(1727,40877614981350712323733611348555407368),(1728,1031419433430794380),(1729,3837377657284981891077),(1730,70126147119328882098208916),(1731,216057726263300),(1732,71335072983983906331328644),(1733,14610114065644726239257),(1734,3911101602428839280644),(1735,30225064149928122012286980),(1737,3837170491702391414819),(1738,982955825293259964260374749202),(1739,1153027619761332384),(1740,16913006645),(1741,8117522247922920652924),(1742,1062976521022021796),(1743,17249067104),(1744,99517816127620),(1745,31433584114150981452881941),(1747,4686022498755132506159),(1749,571992890495377430),(1750,50583642480708),(1751,220690126978818056),(1752,179777265418316),(1753,38387305919409498479984711),(1754,257510570782376071020819980296),(1755,1071984270166646947),(1756,58336574317506131696984108),(1757,454892702778163205),(1759,12080128045),(1761,1153061708850094302),(1762,35667149065317487313469462),(1763,3173164278886158188548),(1764,486447590608248900),(1765,4095654622005155168305),(1766,499956736397221924),(1767,4501537032622934736915),(1768,12080619585),(1769,1153027619090071615),(1770,53332488216599),(1771,9408852910109280886809),(1772,2393537275542229060697059556999172),(1773,7859258841836089974932),(1774,38388006990260991867658305),(1775,1031430429688012948),(1776,990910679572963476),(1777,1040457421293019305),(1778,140754468798693),(1779,4685972947612547407904),(1780,139105067049173),(1781,436884902143983641),(1782,17181941996),(1783,1026930672377978965),(1784,571997516532545009258778001554),(1785,1026919682362613907),(1786,17181941989),(1787,140750441865385),(1788,572010485164728400),(1789,140754468700204),(1790,584377824689863854081204355237),(1791,896281203341713430),(1792,1807965587151371051028),(1793,423386197889835033),(1794,7969952822025367265413),(1795,572022031244836955),(1797,31435650401695414199025681),(1798,9224480051571229081778),(1799,6789163018730732920869),(1800,6789163018732611969033),(1802,4686026979260921790480),(1803,990910679707459780),(1806,38388006990260992337477697),(1807,531476438915391558),(1809,125356405497893),(1810,8117540287063797440665),(1812,122602056712224),(1813,534850852836411352306643288212),(1817,16322195845417702990692356),(1820,68726725304412),(1822,125905155538988),(1823,14295515285),(1824,6494037635399687618700),(1825,127008962355369),(1827,117112149655684),(1828,1026937276964839561),(1829,990909030103941189),(1830,38387305887873854989656080),(1831,3984965149812410720297),(1834,4612172464368527310916),(1835,972894631594459229),(1836,32040113316027771239383056),(1838,477900472245684997228256264279),(1839,14610384314612012785740),(1840,990910679573102745),(1841,571992890495377446),(1842,4685936901221664596009),(1843,14499672296930857369604),(1844,257522661737785275280213221401),(1845,1769961385082691605),(1846,3800421139085892444185),(1847,2535571101913720717392102952157188),(1849,16624611794784794387357705),(1850,563003286044188704),(1851,4612122919273994133529),(1853,959382179283705925),(1854,4353895523839958917142),(1855,1071984267951915110),(1858,1108014716453175462),(1859,9445881518899301408958),(1861,4353895523839958990921),(1864,53332622319625),(1866,1148555359906701527),(1867,1153027619291472025),(1868,3578997148809330630676),(1869,1031430428882346029),(1870,1044961022799421484),(1871,70125113957525223174865041),(1872,572010484829044798),(1873,70125113957525223174865049),(1874,12953329760),(1875,4686022498754461417503),(1876,70125077104573321095487640),(1878,1148553157863170223),(1879,959366237305086084),(1880,66498890031626628634001540),(1881,1747441190741540880),(1882,70126146975193350909526149),(1883,572024229798092847),(1884,70124486732196270763475077),(1887,68916741670855888258367620),(1888,128657693253836),(1889,15705284821),(1890,7859263336088862007444),(1891,1153061705292906672),(1893,572025880072536158),(1895,9076626847213796245663),(1897,32040260867454665727688722),(1898,3837359656632179630088),(1899,436900845800652817),(1900,436899746289295377),(1901,999917328065290387),(1902,1058471270181019780),(1903,564567156693471053444235296900),(1904,574473396020810952250481614981),(1907,140754468831437),(1908,64986884076261718724296848),(1909,1062977070777917636),(1910,995351048690933780),(1911,117108861214852),(1913,70125113998062017867710609),(1914,1112518865903722660),(1916,486445391383437348),(1917,3837377684774920298501),(1919,9371846778646071795783),(1920,8449581680390569533588),(1922,900812295256481924),(1925,139102986444973),(1926,139103724937412),(1927,4685936917165052977193),(1928,463901001746030614),(1929,99517413499026),(1931,74356059205296692592320662),(1933,328785314934104086),(1934,25993897577256564964868112),(1935,10256777044239291965461),(1936,990909030104334517),(1937,828761847171793028),(1938,139104127500492),(1939,17181942010),(1940,121504558719084),(1941,572025878931537965),(1943,8707921645472109142156),(1945,1153061705292906656),(1947,201763470950416),(1948,99516809379972),(1949,436871705521209361),(1950,572024230804963375),(1951,1062946280693899397),(1952,224854423273516),(1954,8117526766917120196756),(1955,1031423832416870548),(1956,139104060285121),(1957,3984965149813551734804),(1958,486444290798067732),(1959,1004407728787923062),(1960,4612235513113774563373),(1961,7047448965910344532108),(1962,8449599694786998206597),(1963,6494042138999314997388),(1964,1062962223813861546),(1965,101167216762901),(1966,455616642962529967501560520789),(1967,636367678935053049599792185385),(1968,50583239335955),(1969,3837377677625947004933),(1971,584376917626496703240326119556),(1973,3837359656632314044433),(1974,972894631594893445),(1976,959366238379024547),(1977,76168968148188647481917488),(1978,391847256133115929),(1979,572025878663061566),(1983,54429986775078),(1984,9298059801251587727429),(1987,531454995149824019),(1988,4353679326865300561939),(1989,3837377660033761067016),(1990,3726571092053426774041),(1991,117110941868213),(1992,292185285143130405016711774231),(1993,563006585048506404),(1994,463904850170945558),(1996,100617461899412),(1997,97311141642272),(1998,21762361988639290457923588),(2000,140754468831457),(2001,4538430527368699109414),(2002,74355727132375418844422291),(2003,1139536614974202025),(2005,819750801170038951),(2006,3726467505962992566307),(2008,32039854976023652339064850),(2009,12282405017),(2010,117110270763161),(2012,887268507200036900),(2013,990891435434918021),(2014,15717659148632994053505028),(2015,477897147441575260402257231925),(2016,224858449903660),(2017,21763210610933072167829513),(2018,3726625153942532038681),(2019,101553347939368097936900112),(2020,1135035763789889620),(2021,14647102133782165250066),(2023,8449599696438547783828),(2024,1067479014090506284),(2025,108314177724565),(2031,1031445275377049801),(2033,9076816020391130185906),(2034,8560230603689764896913),(2035,74357424408491479600349384),(2036,3579051192005664382998),(2038,138551351410741),(2041,8560329707623531749549),(2042,866596112242180292797012377630),(2043,15053110669932885622814),(2044,972894623742074901),(2045,9408947490659057287334),(2046,819750800968704165),(2049,283744370790965256),(2050,9445858975605617917996),(2051,140203772854416),(2057,9445881513402145972425),(2059,125357748199465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12cc3fd87151341 0x1f0c4b88ac112f2 0x964488877d0f8a 0x398c6d58c5504b6) (w 0x121c49c895907be 0x20f402744878002 0x14a4089847510b2 0x2e6c30b8015011a)) (q (w 0x3fa40688f610e6a 0x24244b881c1179e 0x1c5600088ed090e 0x24223fdc8ed119d) (w 0xf7c73187fb0382 0x121c1e480010e2a 0x1cc68b8e908e2b 0x209c41c8855009e))) (q (q (w 0xd547e28b6f0876 0x232a039c77906a6 0x20e43bd83538f7a 0x3f145b7804f0cbe) (w 0x1dc4753882886ab 0x3fa45e78afb06aa 0xdb410882270382 0x1fac3bd47fb81a2)) (q (w 0x2dbc1aa865f1d22 0x8443fd83e31052 0x2f3c039822706da 0x1ce0e080d11fd2) (w 0xd5611d87131405 0xf0420882571c1d 0xdf41ef8e631512 0xd41aa897700e6)))) (q (q (q (w 0x2b040e08bcf01a2 0x16942cf8909123a 0x25c42ce83670002 0x2422039c4870e2a) (w 0x384420843558002 0x1cc4ba43c1827a 0x121e20187f080e7 0x14a2039c0731b31)) (q (w 0x23442d7465f8872 0x2aec3ed45af9056 0x1c5601a82b48e27 0x177453784b9087d) (w 0x1f6e68980050226 0x1fae47a850b0ef5 0x231a3fdce910275 0x11d4272804f107e))) (q (q (w 0x185c09e808d1a76 0x1cc4b6404f8a52 0x20a617e868a80e7 0x213466988c71f8d) (w 0x341c7b08fb0907b 0x8fc50148cf81a2 0x22541eb49118e0a 0xc8418f89399092)) (q (w 0x23b43e68deb10de 0x275e03989469343 0x1fca501cc190a45 0x1f341eb88991112) (w 0x3a6429084809113 0x222430480490d62 0x26840e084110642 0xf5a444c07306aa))))) (q (q (q (q (w 0x185427288c31122 0xcfc7f34a398f9a 0xd342bc8937131e 0x1e143c3877d0f8a) (w 0x24e2539c1431a02 0x222451c8a998bc2 0xc7c19389a10b4a 0x1f3403984110642)) (q (w 0x3242444c3550382 0x1ef46d349a18642 0x230c46088cb1086 0x335c4614a3989ca) (w 0x18543f984e50f7a 0xf5c44c88be9577 0x2472560c7bd0f7e 0x35244f248899112))) (q (q (w 0x1b043af4adb9582 0x1fc438d89770e0a 0xc6456d831d1c2a 0xa243e68a070822) (w 0x137c26e8ed911da 0x70444480730c2e 0x98c0894adf86aa 0x215c415813b03ea)) (q (w 0x20c402a8a23059e 0x1dd43f882f70806 0x148c06787790ee2 0x28e425384b71a76) (w 0x185c476824d1ec2 0x70420886130bba 0x222456f828910de 0x1f3456042cf86aa)))) (q (q (q (w 0x116c2a989a88807 0x3f4240847b0d56 0x2bec09e813b0a42 0x178430482f713ca) (w 0x1fcc56987f10baa 0x70420885a50806 0x3254255897688f7 0x1fd43f987b50f7a)) (q (w 0x1674488859f0b4a 0x10cc35586648957 0x178452686d112ee 0x12ac2f08e150fe2) (w 0x11ec4b182d7063a 0x1cc000846d0af2 0x24442cf85a50512 0x275c44482cf0b3a))) (q (q (w 0x11ee1aa81c10822 0x44c1ab86450ef5 0x225442b882b105e 0x304433544ab9126) (w 0x30c43f0893d0dca 0x12cc275875e9473 0x332411b82af126e 0x1f143e1837906ea)) (q (w 0x3242908a390f12 0x2bec09e80c5019e 0x178438d82f713ca 0xa2420187f30fe2) (w 0x1674488859f0b4a 0xabe0e084110632 0x148421d8a230279 0x334c36889770cd6)))))) (q (q (q (q (q (w 0x2aec2f08e150fe2 0xabc4b182d7063a 0xa24039841108f6 0x24442d283550382) (w 0x275c44482cf0b3a 0x1dc45a98ac0855f 0x1fc417b8938859f 0x23b44378411059e)) (q (w 0x24e223dc1c10c2e 0x2152444c3e107c6 0x4ec08983d71122 0xf8c1ef8889011a) (w 0x184c2ee86171ec2 0xeb44f049118382 0x1cc48849e186ba 0x24461aa82af0f9a))) (q (q (w 0x1dea34ac69512ed 0x22241574a398162 0xa72444c0730f9a 0xc9c55dc043012e) (w 0x1182444c3551112 0x44c6708ca30e3a 0x23427187ef0276 0x25c34a46098c12)) (q (w 0x17542ee804514e6 0x19c3048615012a 0x406780c90a42 0x16742d284030b3e) (w 0x224c42b88af1132 0x1f341eb88951082 0x18f421f406780e6 0x2c4281877b0a4e)))) (q (q (q (w 0x3a4401b85dd0226 0x4dc09e8ce1008a 0x2264453885700ce 0xf7c1eb84031126) (w 0x24444eb89390b4a 0x70415783e307c2 0xde03987cd06aa 0x1c3452e82371239)) (q (w 0x22c09e80c51266 0x1cc4448939006e 0x7041f083e30f9a 0xabc488859d06aa) (w 0x9ac0fa403793ae 0x148c033c6890ef2 0x11d423984770c13 0xaf432284e50092))) (q (q (w 0x25c14b469599a6 0x12ec51182dd03e2 0x185c34a84df097a 0x213446388730fda) (w 0x2dfc73580cf0276 0xf7c67c88570226 0x21147b086130bba 0x12f60e083e307c2)) (q (w 0x148c15e864500cd 0x11d466f847308ee 0x39ac25e83211446 0x44c5bf813b019e) (w 0x33e4422885710e6 0x3d841f083e307be 0x184c3f685dd0c2e 0x1a2413540678382))))) (q (q (q (q (w 0x1de40fa8097053a 0xb74374843f0a46 0x22c415e864508be 0x22944658e6b10ea) (w 0x33c089885510b2 0x234043813d0276 0x19c76c84e1064a 0x184c30b85dd0fda)) (q (w 0xf8c1ef8f61049a 0xd5415781c107c2 0x7cc14b4067806e 0x19141d6877b123a) (w 0x22fc70a8e6b06ea 0x1474500809706ba 0xf84422884d018a 0xf43ed42bd87c6))) (q (q (w 0x4dc09e835b16ee 0xc945cf891c864b 0x2934500809706ba 0x33e44538857057a) (w 0x16941f083e307be 0x247215ec1c10b3e 0xd741ba83ad1ace 0x29ea192ca01012e)) (q (w 0x28046a7891d075a 0xaf419280c519a2 0xd741d68374857b 0x24741ae8b9e864b) (w 0x19c15e83211402 0xabc1aa89d7006e 0xc3c504403792ea 0xabe476848680cf)))) (q (q (q (w 0x1edc23d85a51581 0x1b941648760857b 0x1fca164c5a7188a 0x1c6c16482bd1532) (w 0xc7c0e082bd0fe2 0xb266f58319064e 0x121e3db85a7055d 0xb260e082c91256)) (q (w 0xf3449583211bd5 0xdc41089090592 0x1392164c00100e6 0x215c46381131e36) (w 0xf8c1ef8cf9109a 0x185c25d8abb07c2 0x311420485591ec2 0x12f62d387b70382))) (q (q (w 0x1f52270c6ed0fa9 0x138452686458dce 0x1a562d387b7049a 0x4ea25ec4bd12f5) (w 0x1b9c04688b91f96 0x93430b86950dda 0x12f625e891c8d2b 0x210602486b10539)) (q (w 0xdc16484bd1211 0x12ac1eb42c98002 0x33c064851d0957 0x2b6c045813d0276) (w 0x2b4c3f984110bc2 0x11ec2d2859f057a 0x70424381c10512 0xaf64d582891212))))))) (q (q (q (q (q (q (w 0x11dc23986091cd5 0x139409d8b7f08ea 0x215c43988c10226 0xf7c67c8843108a) (w 0x3d840e083e107c6 0x1a2434e830888ef 0x1de40fa826b0cfe 0x22c421f845f0a46)) (q (w 0x21644528e6b10ea 0x4ec067811310aa 0x11dc0468ed9027a 0x22d436486cd0d9e) (w 0x1b941f083e307be 0x12ec26e824d1ec2 0x1a52089c1c10c2e 0x3d843f681130b4e))) (q (q (w 0xa246228e1d1bba 0x7041f083e307be 0x24244bd85a70f6e 0x208416482bd1356) (w 0xde0008073006e 0x44e28a81210aa9 0x34e2135c7090ec9 0x1e3450542bd819e)) (q (w 0xb447c42c9972a 0xc261b98375159e 0x1f942038519006d 0x11de5548528806f) (w 0x11ee3f2840706a9 0x33445bf8f611e39 0xf841ef85a71bba 0xa2469e80c507c6)))) (q (q (q (w 0xeb45004487880e 0x1f940008487123a 0x32ec01b8207080e 0x12ec669448788f6) (w 0x21bc30b86cb063e 0x1fcc64f87f11bd6 0xabc2d387b70382 0x11ec0e08487079a)) (q (w 0x1152243c5a70f6e 0x121c6e844bd8056 0x81c6748a00890f 0x1f6c10b83d68c13) (w 0x211445388571122 0x2ddc5bf8cd119f2 0xaf41f183e107be 0x1a561bc80c50382))) (q (q (w 0x1b3e4b483ad1255 0xd741d686951239 0x430489091402 0x1f94203851900e6) (w 0x18262438037040e 0x3140e08e011bd5 0x410382891a7a 0x182423d84070fca)) (q (w 0x2f141574695806e 0x1fcc2f08ada8fb7 0x2bec3ed85a51582 0x1f6e0e08411027a) (w 0xabe15782cf0c2d 0x4ea167c6d11929 0x178456d8afb0956 0x169428e8ac10fe6))))) (q (q (q (q (w 0xdec3678253055e 0x1f6c06280c9019e 0x81c208824d05a6 0xb4c20842538382) (w 0x1f6e3ed84ab8382 0x182423d8695018a 0x14640398037090e 0x24f243ac7e5080e)) (q (w 0x100c0a1877b1822 0x16742d2851d1862 0x33c255824d055e 0xd3c3c487db0192) (w 0x94c0e0820706f2 0x121c304847b0d2a 0x101c28c8073006e 0x1cc4a388750fca))) (q (q (w 0x25d43f284070a32 0x94e11a8ad4806f 0xabe4ec8f13122d 0x3a2a201c7b11739) (w 0x1d40e3447b89fe 0x121e02c815e80eb 0x202255c7af1971 0x14763628b191d3e)) (q (w 0x182608f81670185 0x2c6428e82750565 0x12414d451d8d8a 0x1f6e0db8d8a8d2b) (w 0x12cc2e287170fc5 0x401449b87c30f8a 0x21c413448758f9a 0x372431f8f7f1196)))) (q (q (q (w 0x3a40ac48898cca 0x231e3d98b48914b 0x4ea270c5ab09c1 0x148470048ed99fa) (w 0x372c31e8dc90cce 0x23e627087d50b46 0x27c4488c92f1265 0x34645264917880e)) (q (w 0x346c68f492f9a36 0x19942d185211196 0x2ec249cc4e10faa 0x18ec33289390a42) (w 0x1edc3ea871d0d3e 0x24e66c3838a8a43 0x3eaa4ebc1230101 0x134c515430b8616))) (q (q (w 0x29ce1af8f709457 0x13ba53dc6571fa1 0x1ea459d44ef8f62 0x27c620389f09533) (w 0x310a089c7b30225 0x2f446f4aa9817a 0x2aee3268b6291bf 0x404a560c6b31fe5)) (q (w 0x157c0834ad59026 0x2b6e3d18bb4820f 0x11ea56fc56d1c09 0xd94304447b8f46) (w 0x2bd640a8f328c13 0x2f6a57bc4ad1ecd 0x159c4424b07817a 0x292626a8a48910b)))))) (q (q (q (q (q (w 0x328a587c7b11719 0x1a8c40f4b1f8f3e 0x16f63b385bc8d47 0x3b8207fc28901fd) (w 0x14343b447678482 0x68e0d681a28ed3 0x21d20d6c79f09b1 0xa247af44d99032)) (q (w 0x12263d18488903f 0x39a2429c7a110a5 0x1e9c4df48758d5e 0x69605e81a4937f) (w 0x276a442c6bd1109 0x1e9435149db8f5a 0x245e1e689168d47 0x24a259dc6ab18cd))) (q (q (w 0x14042c349298f4a 0x64c01c838a8b0f 0x1dcc1c54b49832a 0x25ba5a6c18d0322) (w 0x27d64bc897713ea 0x3a5a7c9a70939 0x6f47e14b51805a 0x4dc09c8c631e96)) (q (w 0x26b408e891296a7 0x2dbe376866496c7 0x2e06352869f1325 0xdda5c3cfb31211) (w 0x3afa5c6c0ed0492 0x1f825cec05f00a6 0x10428b4b9f998a 0x9b61f0826c8a2f)))) (q (q (q (w 0x13bc5d2c031001d 0x19243598b910ce6 0x2a4429f8d84974f 0x11f229fc4470d86) (w 0x1c3c6954baf886e 0x28ac0c34bb189da 0x2f162828546976b 0x3bba5e6c7ed0d15)) (q (w 0xbc7584bd1805e 0x2f4e515853a805f 0x3afa4a0cf131281 0x3d40c34bd98a22) (w 0x2f465e8853497b7 0x19ca039c0bd00e5 0x23042734bf98e0e 0x2bc09b44e79086))) (q (q (w 0x194401740af818e 0x3acc30a4c018f16 0x17747014c0f8972 0x306611b83c4982b) (w 0xe2c13282631785 0x2e1c5004c338712 0x232c68f89b29873 0x2a7e02f8a9e987f)) (q (w 0x243261ccc3913e1 0x1f942038001006e 0x2e1c4f84c438f2a 0x2b0e5618376970f) (w 0x2c92562c8191589 0x311e40c85c91962 0x30e462189091f66 0x1b143b14c399402))))) (q (q (q (q (w 0x313e4db8760989b 0x318a562cac509b1 0x10cc3558b3b06d6 0x148c1b58c2c98bb) (w 0x1b943f1859d0a52 0x2064355843318ba 0x31741e48ac498bb 0x24245c38c43197a)) (q (w 0x32c41e4893c958b 0x20647d985c912a2 0x310c5c38909158a 0x2b1611b8a94927b) (w 0x2e1e61f80771929 0x317640c85c91601 0x1042188c7950621 0x372c64a886500ea))) (q (q (w 0x1d62f185e7105e 0x2e1a2f1c5a31b59 0x178c3ca87f100ea 0x13845f8843315f2) (w 0x21963ca87b70fe2 0x361c57286db1089 0x1f54207877b0b3a 0x1d4373863d0e3e)) (q (w 0x1fc427084ff0bce 0x25bc5f885d50f6e 0x1e54356831110ca 0x25e442989730c0e) (w 0x25bc2b78bf10baa 0x1e54356831110ca 0x1d64ac897b0c0e 0x16d42088319189d)))) (q (q (q (w 0x13cc31a862d036a 0x136640c84d90ade 0xa7412d8b4d03f9 0x85c19082970822) (w 0x34da0fec6ad0f2a 0x35441eb820d06b2 0x96c18f8dcd0712 0x10cc57c854c8bcf)) (q (w 0x1ab40fe85e70622 0x7f43e684d90f2a 0x181c484807512b2 0x1fcc2ea871b1886) (w 0x18f439144d98f2a 0x30b4003877b11ee 0x89c6e682590196 0xd4410d8e631782))) (q (q (w 0x1ab44ac831109b2 0x86c1eb40078f2a 0x10e447786691122 0xe2412d8c950e46) (w 0x1dcc3b787bd0f7e 0x7f418887cd000e 0x242403a860712b2 0x1e3ca8c430d5a)) (q (w 0x20ac446810b0bd1 0xc460cc8893111e 0x2f0433480cb13dd 0x96418883d70436) (w 0x1efc1c58389081e 0x1fd43b9876f0f7a 0x25640fe80070fe2 0x181c35680750f9a)))))))) (q (q (q (q (q (q (q (w 0x1e48487951886 0x24244bd89171239 0x1d661c893d000e 0x7f64a98465129d) (w 0x2474188c93f1649 0x17246fd43d7859a 0x1c03a83d71032 0x24f461c8c431212)) (q (w 0x1b1454f400792ee 0x1c4b840758776 0x1c1440c8fa0800f 0x136635f8de487af) (w 0x12f22a6cdfd0ce9 0xf5c01b44bd89a6 0x6d45bb43d78f2a 0x362435f80ff12de))) (q (q (w 0x3cc6a7864d156a 0x1c241228d3d018a 0xa2428c8407025a 0xb222f3c3d718c2) (w 0xb266308ab51a9e 0x179c16486c11239 0x2e6c69445e787ae 0x212449788dd0b56)) (q (w 0xdc3038d5b1a36 0x179c4f845e98f2a 0x17544d943d787ae 0xdc62389f08bcf) (w 0xc9c14e46db8f2a 0x1f4c6ae47738086 0x214e3568b9b0206 0xf8420581371e3a)))) (q (q (q (w 0x1ab47b183df07c6 0x39bc33248659ab6 0x22362f18c110cd2 0x1dec67c81f31055) (w 0xa7414b851f0086 0x3d8c446840910ca 0x1e543db84e10d5a 0xe1c0848c3e8a3f)) (q (w 0x1fc439082ff0e3e 0x223e116837890cb 0x147247ccb0911f1 0x140c51c451d875a) (w 0x9b441581370c76 0x33e41ef87951cd6 0x9b61f183e1108a 0x34f248bc2431a79))) (q (q (w 0x44c4ac492f825a 0x127422d846b19b6 0x1d8435c861f12f2 0x1fc42ea871b0c42) (w 0x18432d851f17e2 0xb9403482e30faa 0x4b407f817d0b3a 0x13cc2168c610a32)) (q (w 0x2a4446843312de 0x138448e80971ec6 0xdc1eb89770f6e 0x9b2171c2070f2a) (w 0xa5c14e863f0086 0x3d8c3db84090a3e 0x1274089846a84db 0x1d7c3b086b90c56))))) (q (q (q (q (w 0xb7c18b42e589e6 0x18941ff8285030a 0x1d7c3b082e50d72 0x175438d88f90dca) (w 0x9b45f887f10822 0x7344ee8061192e 0x81c17181b503ba 0x10cc4b784f3125e)) (q (w 0x3c054888d085a 0x4b448e8f63122e 0x318401b87e5080e 0xf5c4bb84e1012e) (w 0x1b6c6a787950f6e 0x3eec6208f3e80c3 0x18411b8f39067a 0x1e5436d80371a9e))) (q (q (w 0x2ca4102406198c2 0xb1c687888d0cc6 0x16745178f610faa 0x28bc3298f6309c2) (w 0x277464b8f56840b 0x3fc0e6817704db 0x4b448e8aab040a 0x8161af82310a32)) (q (w 0xac415986c500c5 0xa1600583ad04e2 0x2d4c3bc87d30a49 0x1e545f88d1b0716) (w 0xb0c1378316858f 0xb1c07e81b30102 0x175468d871b10ca 0x25641ff8bf10fe2)))) (q (q (q (w 0x60c03482851402 0x181c3f28407025a 0x25dc2708097006e 0x15ec14487b707ae) (w 0x343c2598379018a 0x8c41af8a95067a 0x9be3ca86db18c2 0x5dc142cf5713b9)) (q (w 0x343c517837904de 0x8c41af8205067a 0x318436d803700c2 0xf5c4bb87950f6e) (w 0x37342f44061812e 0xc645f887f11a96 0x196c17786630a3e 0x1f5436486fd111a))) (q (q (w 0x167451781751ec2 0x1edc2708c61006e 0xf5c4bb8f6300c2 0x24ba0bbc795012e) (w 0x81636d8d4f080e 0x3204247855312e5 0x373404180a70c3e 0x20431087610baa)) (q (w 0xb143708bf10fe2 0x1bf432d82eb0a3e 0x28bc0ba87d50d92 0x146409680ff0b3a) (w 0x25bc279806118c2 0x25c7b1888d0866 0xf5c4bb87b709c2 0x3cba0bac795006e)))))) (q (q (q (q (q (w 0x27745d884b30dfa 0x10b40ba817102de 0x5ac0b38c97111a 0x90c00780a90176) (w 0x1b6c01b8205040e 0x1843db84e118c2 0xf5c4bb891d1ec6 0x9b20b8c795012e)) (q (w 0x5dc07f81cd02de 0x4b448e81710462 0x1e5436d80370a32 0x35d20b8c06118c2) (w 0x59c04084b30dfa 0x1ac034800f02d6 0x1dec0f78fbc82eb 0x2224608851b0cce))) (q (q (w 0x6d400785210022 0x12cc2d1818702d6 0x1b9437e8c9f145e 0x5d472082ef05e2) (w 0x25645f887f1016a 0x353c1bd83ad1402 0xb341b380370c0e 0xf5c4bb84e1012e)) (q (w 0xa2403081610f6e 0x5c411b8a95067a 0x58663087950db6 0x5d61af823706f1) (w 0x13e40bbc05d014d 0xb0c7a5808112de 0x5cc17782e70dca 0x12cc0b48175018a)))) (q (q (q (w 0x8dc54a833d1a1e 0x5a40b7828482d3 0x5c411b833d02c2 0xdc4bb809700c2) (w 0x31843ca86db07ae 0x1e5401b8c5d12f6 0x1864098ae2806f 0x22820b0c2c11f59)) (q (w 0x168c2c341698baa 0x3cc529416f8f76 0x5ce3cc8e1e82e3 0x1820bacb1902ed) (w 0x27746b5417787b2 0x25e45178e6d12de 0x201c3d487310e52 0x22842ea8813100a))) (q (q (w 0xf644ac820592e6 0x39ac46c417782ee 0xe1413185eb16fe 0x18ec259868b0af6) (w 0x25e4504897700de 0x1cb439887290592 0x1d0439d87470e36 0x14f43d588051016)) (q (w 0x17541ee83d9006e 0x12744b7426d98c2 0x10b4237845b006a 0x4245c589cf0276) (w 0x4b42b9897309fe 0x9b4137c4dd0a32 0x169c30b8e77012e 0x25644ba879b0382))))) (q (q (q (q (w 0x401a0bbc1770f9a 0x204c40288030bee 0xdf41f6808304db 0x5dc3d683d9006e) (w 0x35b40308972850b 0x1861ec81970336 0x1ca4504870f0965 0x200c74380690686)) (q (w 0xbc4630881304da 0xf643e68061050a 0x4ea030c1770f5a 0xea41f680fd011a) (w 0x18ec345825705fa 0xb244bc89770f2e 0x202c3a0871b0e5a 0x39dc2ea819b100a))) (q (q (w 0x7042d380970c2e 0xf6401b806112ea 0x1eb41ae837d0f9a 0x18601b897d02ee) (w 0x201c319873113b9 0x1c3c64b8f5882ef 0x13b42e3817684db 0xa1640985f302ef)) (q (w 0x25cc45085d502ed 0x204c4ac89df050a 0x1f2414284b28583 0xf6416042858f8e) (w 0x9b463042c180c2 0x35b407e83a916b6 0x25cc0bb85d50bee 0x1df43e689df050a)))) (q (q (q (w 0x5de40987890f8e 0x9b6160806107b2 0x32ec142cac50789 0x1f3420389df18c2) (w 0x25da160c061025a 0x2e644158297041a 0xfb44b788c505fa 0x10c024819b09ca)) (q (w 0xaf47b08e750c2e 0x32ec1d6891d1afe 0x7042d38409012e 0xdc4ef8975096a) (w 0x1df43c4878507b2 0x9b4160837d00c2 0x1866e8803712fa 0x197a136c18f17b9))) (q (q (w 0x171c4da42c18b4a 0x186030897a858b 0xdc163cb731e4d 0xdd2030c061101a) (w 0x3c9a16fc3791832 0x2ab2171cb73101a 0x25f2172ca9d0e22 0x35c2030c03700c2)) (q (w 0x1ca425982e78b8e 0x49425942f19002 0x200439482e7145e 0x35ac2ba8630824b) (w 0x1b3c566892a85cf 0x27740d481248687 0x1eac74a873107fa 0x1afc3ad41258be6))))))) (q (q (q (q (q (q (w 0x12543b241a98e0e 0x17602e849e87af 0x29da1f6ce390ccd 0x5c02743fd901a) (w 0xffe2d38529027a 0x24e417988810651 0x2012194c79b070e 0xb5c333448f9026)) (q (w 0x10cc17c449585a6 0x123e6eb848e893f 0x81624787ab0409 0x25cc092c8130249) (w 0xde406281370212 0x123e5208959080e 0x12cc51787311465 0x204c54a8dc31002))) (q (q (w 0x1ac7a98cec8a37 0x1842088319091e 0x147e4ac8205046e 0x146c178858b05cd) (w 0x14640968813024a 0x6d44ac8dd7046e 0x256410284070a3e 0x4e41328fc2824b)) (q (w 0x39b40db81bd070e 0x123c062810914de 0x5c41bc897312f2 0x4943c187ab0f52) (w 0xa244ac8061040a 0x11944bc4125846e 0x30cc2ad8579036f 0x4b41a7878f1076)))) (q (q (q (w 0x1eac19480fd06f2 0xffc13780c5019e 0x104443786170baa 0x25d40e085a71cee) (w 0x14641448237024a 0x25643cd82cd00c2 0x33c1e28cba819f 0x27c44bd8407025a)) (q (w 0x9c41e040cf98c2 0xeb41bd80c51a9e 0x3fa092c061046e 0xfec517808103ba) (w 0x3a545718dc30e62 0x6f640987ad0be6 0x214c4bb86bf0591 0x27c45bb813712de))) (q (q (w 0x104418f82bd1a3a 0x2f2c62b420580c2 0x17542308af31002 0x1794149828f0092) (w 0x211409d8d6d180a 0xaf44138103115a 0x315c4bc41038f32 0x274c2798ad50ec2)) (q (w 0x218437287d303e6 0x25dc0818d5d0c7e 0x81406280c9172a 0x6f44b984ff0f32) (w 0x247468e831f1026 0x4b42088319024a 0x1eb463080610a32 0x25c4f880cf06ba))))) (q (q (q (q (w 0xcb401a81388207 0x9c45478ecf01fa 0xeb41bd80c51a9e 0x35b2092c35d046e) (w 0x25cc2ea8b9b025e 0x28bc40981bd1b86 0x40c0da80ff0b3a 0x49448e8519025a)) (q (w 0x27c463080cf0f5a 0x81468d8f1c8207 0x39dc0e08d1d16fe 0x37ac18f85a71ec2) (w 0x375478e41bd80c2 0x176c37388ca840b 0x10e441588431aba 0x148c46288c31182))) (q (q (w 0xa4c0248c2d05f2 0xc7c2d38f611cee 0x2e2c460849e84df 0x3754102884309fe) (w 0x2e544bb826f0276 0x3d8418f81bd018a 0x7042d38deb057a 0x24740818d1d12ea)) (q (w 0x31840308097024a 0x33c1ae87ad06fa 0x167c3a540cf93e2 0x33c4bd41038b4a) (w 0x101c0968284819f 0x5f20deccbb024b 0x5dc1d481e90176 0x1fc1868b5b001e)))) (q (q (q (w 0xbac6aa837100fa 0xc643878b5f1412 0x184203812d0822 0x1bc0b88cbb0efa) (w 0x1f243e389df037a 0x33c4f88c610f12 0x8162e3897482ef 0x5dc0da81c101fe)) (q (w 0x277c0de89e1123a 0x31844f88519025a 0x4941844177819e 0x5f42e381e8824b) (w 0x2d6c1d480bb030a 0xdc403e807f061a 0x2d7c50482eb1e26 0x101c3878f9b00de))) (q (q (w 0x1f243e384b30efa 0x211a05dc7890612 0x2ec0da81c1058a 0x12cc092837d0686) (w 0x1f1c4f88c6102ee 0x4b406787890f92 0xdc17180610a32 0x24cc4f0891c80c3)) (q (w 0x33e1d68aee8177 0xde01b806112f9 0x3be2030c22314d9 0xaca092c6ef043e) (w 0x192c2594177845e 0x9be5f18bf8837b 0x12ca142c3651939 0x290c157428f8a1e)))))) (q (q (q (q (q (w 0xb2601b8970857b 0x400a171cf370e49 0xeac1d042e7831e 0x1a9434642f186ba) (w 0x319217cc79908ba 0x3dc19243098816 0xca63e38e0c861b 0x2cba1a1ca8d12ed)) (q (w 0x31844b643a1941a 0xfee01883788783 0x261449a8217123d 0x119615e8d2c87ff) (w 0x32c0698103144d 0x32e21986ab16fa 0xcb2081c6c104d5 0x43466e426b84e2))) (q (q (w 0x1bd2196c5470a8a 0x1e2c2878eeb1732 0x1ea47fd448f888e 0x146e40d8b30893f) (w 0xba28fc5dd0a95 0x1ebc286879106be 0x148627b8762805f 0x39ca2a9c7b90c89)) (q (w 0x3e54351838d0602 0x1aa434a457384be 0x199c26086688b0f 0x22b423085490eea) (w 0xe3412c825f104e 0x86c5e080c7019a 0x1306084879b0d5a 0xaea2c5cf290a71)))) (q (q (q (w 0x87e103821f14c2 0x171e02281bf0275 0x28122f2c5d51cf9 0x27fc4c2428b8516) (w 0x2a1a2f4c91f130e 0x14fe29f86c3165a 0xe341c481970221 0x209c020847e8c3f)) (q (w 0x3dac526884509be 0x145408b85568c43 0x1aec37f84028c4b 0x14612080508c57) (w 0xae01584d308b1 0x222cc5951745 0x144c2a88b210bf2 0x1245e74645817a))) (q (q (w 0x197e3248b708cb7 0x34439a87d31935 0x46e08d81568cc7 0x1882194c7a90651) (w 0x3dfc1c683010216 0x177c3bb86430c82 0x122417c8bf30d1e 0x1ac43cc825f08ba)) (q (w 0x188635f8aea8913 0x1a563368e7b193d 0x14d429c849107ad 0x185c049829c87af) (w 0x2102049c1bf0086 0x1f72248c2d705b6 0x138c30846cf9036 0x1cb60358bda8db7))))) (q (q (q (q (w 0x20403486df057d 0xfc453e46df9766 0x286a3a5c42b084a 0x1b9464f481385e6) (w 0x30ec30a483b8b3a 0x201c2ea84dd0eae 0x2854398875d0ec2 0x85c1f64757884e)) (q (w 0x214e35688478dde 0x21863dd85a10fa9 0xe2a432c36114d1 0x1bbc59d48f987b2) (w 0x24be0768378922f 0x1d5e40a83410ead 0x14d23f5c0bd0fd5 0x5da49ac50d0ac2))) (q (q (w 0x14c75a417784e2 0x2c0c75689da927b 0x205463c87ad167a 0x22e24a9c3b1068e) (w 0xef415d498780c2 0x51c54049b580be 0x2dc22c41479606 0x276e3c487de93a7)) (q (w 0x277608281b9026d 0x19924f7c0cd1b75 0x1fea502cb09003a 0x204c14c47fb837e) (w 0x204e0248841167e 0xa62513c0491825 0xf0a517c2970116 0x28ce21384250672)))) (q (q (q (w 0x28e61a386c10ec9 0x25e2529c6f90eb5 0x27544bc46b38d66 0x11a633f846893ab) (w 0x11aa39cc67f0e71 0x19244bc446b8cfe 0x193e32789788c93 0x25e232ac67f0ca9)) (q (w 0x1a5c4bc46918d22 0x1a4e34989788d2f 0xa1a34dc69b12f1 0x19fc14142878cfe) (w 0x285e33f8a168507 0x25e235cc6b912f1 0x1ec44bc46b58d6a 0x1b1e33f86c68f63))) (q (q (w 0x25e235ec6bd12f1 0x1aec4bc46b78d6e 0x1ebe3d789788d77 0x25e23d4c7a912f1) (w 0x19444bc427984f2 0x1c9e39389788ca3 0x25e2399c73312f1 0x9f44bc472f8e5e)) (q (w 0x9ce139897884fb 0x25e213bc27712f1 0x2a5c4bc427f84fe 0x29b65a3897894d3) (w 0x25e253bcb2f12f1 0x19dc4bc4a879636 0x289633f8a248cef 0x25e254acd0312f1))))))))) (q (q (q (q (q (q (q (q (w 0x240c4bc4a979b6e 0x2a766ce89789207 0x25e254fcd0512f1 0x3c344bc4ab598e2) (w 0x2b365c88978958b 0x25e2094c12912f1 0x2efc4bc44d789ae 0x2ab6556897895ab)) (q (w 0x25e2571cba912f1 0xcfc4bc4ae59c86 0x2bae7428978867f 0x25e201dc03b12f1) (w 0x2b044bc4aef9be2 0x2bce5a189789583 0x25e2442c88512f1 0x2a644bc44ef89de))) (q (q (w 0x2abe55789789533 0x25e237fc6ff12f1 0x1d0c4bc492d925a 0x2c3e58789788e87) (w 0x25e258dcbe712f1 0xc4c4bc4107820e 0x1c4e38989788627 0x25e2342c68512f1)) (q (w 0x100c4bc4b219bc6 0x2ca65d389788807 0x25e2255c4ab12f1 0x30044bc4b239646) (w 0x2b1e5638978965f 0x25e2172c2e512f1 0xe844bc449f893e 0x18ae31589788743)))) (q (q (q (w 0x25e22f4c67f0bd1 0xbc4bc43298652 0x197e32f8978805f 0x17233fc3b70855) (w 0x2ffa02ec6c509ee 0x1ecc5c2811d0aca 0x2d0e2af855092f3 0x6462f081910c25)) (q (w 0x350a525caff1495 0x85c59d4aff88be 0x2d4e1828280968f 0x2d6e28687af0f21) (w 0x2d7e14c82d30535 0x3e2c17a808b1f39 0xe3462a81971682 0x22e12f8351017a))) (q (q (w 0x109418281a1166d 0x1160228bd48343 0x304259bc0f11269 0xe7a069c13501a6) (w 0x106453e8b418232 0xecc6854419877a 0x254e1f9895296e3 0x18aa5bfcc1b0851)) (q (w 0xfbc5814b8597fa 0x33c25c3cb710846 0x1bfc4ea83a5006a 0x2eea1d2c2790f62) (w 0x37a43ee46ff95fa 0x2e4640d870d1e16 0x19443d883630f21 0x576581815c9747))))) (q (q (q (q (w 0x1b8a29fc56d0a7d 0x2e9e3e1864f0e4e 0x29a25d4c2d70cd9 0x1aec73f4bb18abe) (w 0x2f563fc8800977f 0x2e361d7835d1719 0x18925edc7051599 0x90c4974625836e)) (q (w 0x207e1dc881e925f 0x2e1e5c381cf1619 0x1a125eec1b10849 0x1e421d0c3a101ca) (w 0x1fe44014be78c92 0xef45f64bf98f52 0xef40eb842897db 0x2fdc60d862a97fb))) (q (q (w 0x2fde13c83b1068e 0x1a12182c3051ff9 0x78455f46858ada 0x121a57acaf50846) (w 0x1afc54841e183c2 0xa6c0218830890f 0x19243104a919b2a 0x30061b28fa497ff)) (q (w 0x1192609c6c51d45 0x2e144ea4465859a 0x9d45b38a8093ab 0x205457a4b679606) (w 0x2e161dc896695eb 0x11444718a1d0cf5 0x11c466d4a1d8f1a 0x15b45384b3f967e)))) (q (q (q (w 0x2cfc5464a71888e 0x220c3ed832a967f 0x261c45a47db811e 0x22d61e5896c9107) (w 0x184a1aac0bd06a9 0x3bbc0c349878fda 0x1f403f81e90e5a 0x2e841758a0903f2)) (q (w 0xd0a396c06f0b9e 0x136c4bb842d0436 0x1d543ac891d04de 0x12cc037872d067a) (w 0x1e143e187c50fae 0xf244998dfb1862 0x1cc2e780bd0002 0x2cac22184669743))) (q (q (w 0x1a4426d83d91402 0x1d1c3ac8411078e 0xc6419e8755192e 0x1f5c259806f0e5a) (w 0x1e243be87c30f8a 0x24cc6fd8c310f0a 0x41aa81c106ce 0x1cc2e78975017a)) (q (w 0x25ec4be83c91742 0x9b47534001916a 0x6000896c80e7 0x9b655185a91cbd) (w 0x1a5a1aac34717d9 0x21e3c7af036e 0x25d2000c80d1032 0x20744ba44db8ad2)))))) (q (q (q (q (q (w 0x1cb640b89748ad3 0x25d23a3c80f12e9 0x17044ba47599032 0x15ae2b589748b83) (w 0x25d22e4c5c912e9 0x7644ba41dd83ba 0x170e2e1897483b3 0x25d22e2c5c512e9)) (q (w 0x13b44ba45bf8b7e 0x186e30d897489db 0x25d22f9c5f312e9 0x17c44ba45ef8bde) (w 0x17de2fb89748be3 0x25d22fac5f512e9 0x18744ba46198c32 0x13ce27989748c3b))) (q (q (w 0x25d227ac4f512e9 0x13e44ba46278c4e 0x18a6314897489f3 0x25d2311c62312e9) (w 0x158c4ba456f8ade 0x15962b289748ac7 0x25d22aec55d12e9 0x16cc4ba41e583ca)) (q (w 0x16d62da89748b67 0x25d22dbc5b712e9 0x74c4ba45ed8bda 0x7460e8897483a7) (w 0x25d20e6c1cd12e9 0x78c4ba41e783ce 0x18de31b897483c7 0x25d2316c62d12e9)))) (q (q (q (w 0x18cc4ba46318c62 0x18be31789748c67 0x180a31ac63512e9 0x181c2ff46038c0e) (w 0x180630386008bff 0x15da27dc60709f5 0x181c2e945778c0e 0x7a630381e88ba7)) (q (w 0x15c22bcc6070af1 0x181c41045718c0e 0x640d80008c0f 0x6a23ebc6c115d1) (w 0xec43a541a989d6 0x18962b386248e97 0x11920f0c3bd03c1 0x1b141aa44658756))) (q (q (w 0x5d603d817486ab 0x3a2a28fc79f0a3d 0xecc5c347a38f46 0x203e1de89d4901b) (w 0x2d2240bc3bd16cd 0x12b413748198f42 0x20763548a2684df 0x3efa410c18f1699)) (q (w 0x63c1844975880e 0xc262038d14831f 0x1daa196c7a70659 0x1e94619476b8f3a) (w 0xe9635d83a493ab 0x18da2b9c7a50ae5 0x1d8a3d2c56f03ca 0x289e0408b0d0e5e))))) (q (q (q (q (w 0x12ca551c5c10fbd 0x128625184a1098e 0x1812574c4f30ec9 0x2cae2da861d17ba) (w 0x28e31880a30c59 0xe825a4c1b71685 0x143418343a189b6 0x135c56c849a860f)) (q (w 0x13cc26d85ed036e 0x37611f80dc969b 0x126a5b3c6b30cf1 0x24225c3c1b70ac6) (w 0x2f760748ba1806e 0x16643c84bed92da 0x16447f145978b2e 0x1ddc1c182f88b23))) (q (q (w 0x1ddc1c1868c9833 0x20364068b709867 0x2f8c3c287050ce5 0x14e25b8c7c30f8a) (w 0x1e1c01684b30b96 0x2cca61cc7c50f86 0x14e44b68b2501c6 0x1f0c3e28be30f0e)) (q (w 0x3aba599cac90b96 0x206c5994c3b846a 0x30e43c385391876 0x1f8c3e187c517c6) (w 0x2dc43378ac90b96 0x19bc664867a8cdf 0x1f143e1878517c6 0x2cce3c483728cdf)))) (q (q (q (w 0x207c5f6866f12e1 0x19ec2678b330fc6 0x19bc56487110f0a 0x2dc6552891e903f) (w 0x207c3378aa51245 0x2f745b84aa58f0a 0x207e3c28aa5103e 0x2e5c1dc841f1b35)) (q (w 0x1f3459987e3103e 0x1c4433d84cf0cde 0x297240fcac90f0a 0x1e14388867b099e) (w 0x354a40fc81f1592 0x19d45928b310eaa 0x1f143e187850e0a 0x43f14755903e))) (q (q (w 0x2524388867b099e 0x1f0c3c287550966 0x1c4628d881f0f8a 0x1d563828f491591) (w 0x119a40fc1e71835 0x2a965908279171e 0x2cc6004800d0495 0x32c2599c4ed0c6d)) (q (w 0xa2412580010ba2 0x8ec5924b7186ce 0x1c445b8891d172f 0xd9c3e187c50966) (w 0x119c30088fe96e3 0x5441898b5702ce 0x2b3c7d98185030e 0x25c401b89091a9e))))))) (q (q (q (q (q (q (w 0x1acc562875909a6 0x1f143be87870f0a 0x1c1454f866f0f82 0x37943ec87110512) (w 0x1f1425989470d66 0x8fc48e44d38f86 0x1f045cb89188f83 0x1f665b889468f83)) (q (w 0x215c0888f9512b1 0x17842ec871d1172 0x1d643f987f115a6 0x17447d987e31402) (w 0x1e5425a80371212 0x1f0426987d912e2 0x1c4433787b516e2 0x12cc00780a90e0a))) (q (q (w 0x25b43e187c516e6 0x2c944b644d38eaa 0x1c4412382490ba3 0x8cc2e8466f8eaa) (w 0x1d5433784d3046a 0x2cbc01744d38e22 0x126624c8944805f 0x22e22e8c0f11555)) (q (w 0x1c4621e866f914e 0x1d563d7850d1691 0x294a3e0c7a917a9 0x22c446e47d98e4e) (w 0xd743d887909163 0xdc69182c694a7 0x2d0c35c8b4c858f 0x2cbe28687af036e)))) (q (q (q (w 0x2c5c2df85b30965 0x271a2dfc4471fbe 0x12cc4e3c50f0b66 0x19242238b99162e) (w 0xcc660483309687 0x32bc0f381d3144d 0x18dc2c4834c944f 0x262c65784f30c6a)) (q (w 0x128c60e8e48869b 0x6dc5138b870c6e 0x2d2627986b90ac6 0x1ae432487d90699) (w 0x262c0f28caf09e6 0x1714259434d8ade 0x23c43914b4d8b6a 0x2e1e58c876296e3))) (q (q (w 0x18ca574c6c515d1 0x18a45bf4b978b6e 0x3a942134b7f89f2 0x2f7603e84fa97ab) (w 0x32a410a831b18a1 0x97c024881d0b0e 0x302627c863497db 0x30ee0e981e70101)) (q (w 0x2fc2620cc970ec1 0x6dc5e34c438f2a 0x29940074c478f5e 0x2c2431c8a52989f) (w 0x19c1754c518cce 0x2a745c9867a80cf 0x137471442eb8c92 0x2d9619e8b649727))))) (q (q (q (q (w 0x9e435d833d0565 0x2a7262bc237075a 0x3a942124c5d848a 0x306c0f3874a98bf) (w 0x31a60f3842a98c7 0x1daa49fc93f1219 0x306c211476b8bba 0x31c677384b298db)) (q (w 0x31d612b86390d35 0x18ca63bc5ef0f81 0x131c3ad4c798b3a 0x81425944c78ce6) (w 0x299c34c800e9903 0x37234cc3b914f2 0x182404040dd8776 0x182608a80db0fce))) (q (q (w 0x2e3415b8335050d 0xeec0058053127a 0x9e409442b7847e 0x353c1bd43358d76) (w 0x24f66578c368fcf 0x3ba2533ccaf16fd 0x2dfe3d98c1b1852 0x2e360ec856f0c6d)) (q (w 0x31641c64c2989e6 0x3a61bc3511f16 0x8746654aa7954e 0x8341ab8c6a98b3) (w 0x209a635c82b1822 0x24e41c4810104b2 0x22bc57f4c8d9b0e 0x42408288311786)))) (q (q (q (w 0x8640668a8895ff 0x77e1b081de993b 0x108a631ccaf18c5 0xec41a38c63195e) (w 0x328e1938d7698c7 0x10a2655c5dd0281 0x49a658ccaf03ca 0x3252093c5dd1956)) (q (w 0x2dc265ac481097e 0x1ef42a28461115e 0x177456987f50ee2 0x32e6048861096e3) (w 0x21604280870c29 0x1a745b88e911969 0x95c38d845b1cfe 0x151434380550c22))) (q (q (w 0xe41c482ff0ee2 0x1fd43de89c9021a 0x17743cd8ad30f7e 0x12c0018268810f) (w 0x21dc25f84810a2e 0x1e41968e15106e 0x1a7430880871086 0x116c3438e7f00aa)) (q (w 0xe242a2825705fe 0x1dc43df87bd0e36 0x1fd401c810d0216 0x17743cd89c915a6) (w 0x15b40af4039982a 0x206c5fe404b80be 0x2474484896d068e 0xe402ac3df07b2)))))) (q (q (q (q (q (w 0x1dbc3418c98810f 0x12fe7c888e4821b 0x17743ba810d0a89 0x12fe25f838c91cb) (w 0xe063bc83810a8d 0x97c35388e5097e 0x17743cd80871393 0x1a1c64c40878072)) (q (w 0x151c2a5838d0ee2 0x1e6c04381090702 0x249a043c0390bba 0x1b2c33386b30d76) (w 0x9a40f6869d0e46 0x23dc43b8775124f 0xf941f387fb00f2 0x1dc464c871b1cfe))) (q (q (w 0xe3412b80870a8e 0x152c22d80390702 0x2dc62ee81090f36 0x2dc44fc8c9d07a5) (w 0xe342838d611122 0x4241c085470ff6 0xf9c1ef85dd0f36 0x184a5b8c7cd0072)) (q (w 0x30566328bfd8b62 0xa746558d61117a 0xf9c1ef85dd0a2e 0x382a28bc03907ca) (w 0x145a65ac5dd1956 0x326466e8723094e 0x152c3b885070a0a 0x1f341c28d6d0a8e)))) (q (q (q (w 0x1e447b8b71010e 0xf9c2ee879b196a 0x185228bc03907ca 0x177465ec47318ca) (w 0x7d436a8722997f 0x15143b887751932 0x23dc0208827197e 0x3052020c5dd00f2)) (q (w 0x7d664c8723094e 0xcb470f8bf30ee2 0xa64085804119ba 0x22f447b8517071a) (w 0xf7c65a8d6100f2 0x21c3e683e507ce 0x177401c838116e2 0x32a441340418f36))) (q (q (w 0x145e149832b042a 0x147c28383850f26 0xf7c2ee8cdd065a 0x210c43f88371ac2) (w 0x7d23c9c3e707ca 0x17743b884ff0a0a 0x7d603c88f7117a 0xe1428b8cbd0535)) (q (w 0x7d42a385450216 0x3584421887f0f26 0x17741f283e707be 0x145e2d8861083eb) (w 0x129c28b809117f9 0x118445788f10e46 0x22f4413801d1daa 0x7441940919d22))))) (q (q (q (q (w 0x1b6c76a84a711aa 0x22b447784610e46 0x141c2828c990122 0x35b42a3854b0ee2) (w 0x49c748838504b2 0x1f3401c83e503ea 0x17743cd8b71010e 0x2463658722810f)) (q (w 0x19d2020c0870081 0x37fc73f40878c92 0x1020fac257070a 0x2dc402a4041812e) (w 0x184a020c0390082 0xedc48040559972 0xcb2253ca511216 0x15427f852318e6))) (q (q (w 0x14166b786ce865b 0xe42ee879b1391 0x5cc02a8cdc8a2f 0x169c1c08b1f17de) (w 0xf9c2ee879b09fe 0x15163db803907ca 0x185428f810918c9 0x22cc38e84e508c2)) (q (w 0x210c4268a4d1182 0xccc58146cf8bba 0x4245e28a4c8667 0x18443658c6509be) (w 0x1e6c64f861300aa 0xf941f383df0bba 0x3b2c4bd46db8072 0x1042ee879b0f27)))) (q (q (q (w 0x20de1ef896c9067 0xb3c3bd48c18072 0x16a429a84fd0f46 0xf9436d859d0b42) (w 0x177401c83810fd2 0x10407b897b0f36 0x23041dc85771066 0x27e2167c46d0a7a)) (q (w 0x183c28384810036 0x4ec3fd8547071a 0x1ac402481090272 0x268c491890d0db6) (w 0xe41c0804107ce 0xcb2240c79b0bba 0x228423d89130b4e 0xee41db82cf0902))) (q (q (w 0xe41f285dd0f36 0xb3e46088330082 0x20cc36d85a712e1 0x3f40eb88a48c1f) (w 0x268c4508d6d1226 0x230402085dd0c1e 0x11b429e8571059e 0x22842d389129067)) (q (w 0x24cc2ce8f2a914b 0x924121853912ee 0x1e3c1af8a41174a 0x290c07b8d4d12f6) (w 0xb3c02088331756 0x2e2c2378610859f 0x1a1c25f483382e6 0xf9c66e88e50d02)))))))) (q (q (q (q (q (q (q (w 0x12fe2ee838107ca 0x177408487fb0a96 0x9a410a88268d03 0x1b2c1e882dd03da) (w 0x224446588790daa 0x1a1c23088ad1166 0xb762a3838d0a0e 0x4343688db108c1)) (q (w 0xb742a0810d8ef6 0x21465585a90b42 0xf941ef84bf00aa 0xe043db8947059e) (w 0x1e6c2ee8ecb0072 0x25b41dc8908810b 0x25ec3cd8ecb0d02 0xf7c0208947059e))) (q (q (w 0x290216ec5dd0072 0x2eac2b6878f1eda 0x147a2a0c97112de 0x15044848109010a) (w 0xb3c020897b05ba 0x2144bd42cf928e 0x1774167804102e6 0x3f243648722810b)) (q (w 0x2a241458138859f 0x15dc1678535018a 0x3264340868708da 0x13f43b8887711ee) (w 0x151c2a589a300f2 0x42445087fb160e 0xf9c2ee853d1226 0x1e6c020803907ca)))) (q (q (q (w 0xfc41342cf810a 0x1fec34081391ac2 0xb762ee85470a0e 0x42416e81ed160d) (w 0xe40628a891212 0xb3c3cd85dd1d96 0x15dc72b42dd810a 0x151c23686db09fa)) (q (w 0xe429e81090d02 0x1e6c2ee82cf1d96 0x12e436742dd85ba 0x177425f8c6517e6) (w 0x12fe1f283e707be 0x120e22d84830909 0x151216ec2dd1211 0x1042ee88a51066))) (q (q (w 0x249c73f451f859e 0x1a1c43b88f70512 0x120412b877508b6 0x2c1c2a3854b00f2) (w 0x243408487fb0d02 0x3b2c38d82dd0a3e 0xf941f385dd059e 0xb3e042879b0072)) (q (w 0x25c216ec3bd15cd 0x432240c60f0a8a 0xb74495410d8fd2 0x26240eb83d90a2e) (w 0x10401c83df0902 0xd4c456451f859e 0x43608684611932 0xd4e3de89e31931))))) (q (q (q (q (w 0xb7449586b1024d 0x16942cf810d149a 0xd4c2ee817307b2 0x75c28f832d09fe) (w 0x26244d18d6d070a 0xf9c1ef85dd0902 0x1e6c020803907ca 0x436167808506a2)) (q (w 0x151a093c04112f5 0x2b320b9c5070216 0x145c10d89770e12 0x49c1e78933123a) (w 0xb3c16e8207010a 0x7d2196c03907b2 0x32ac65a82950d3a 0x3b2c38d80391d22))) (q (q (w 0x145c3cd85dd024e 0xcac009829c83eb 0x214443f86b101ae 0x7d46b08843097e) (w 0xf7c1f383e5079e 0x43428c8ecb0072 0x5cc09382cf025a 0x2143cd8a890bba)) (q (w 0xf6416e832d123a 0x1046cc8039059e 0x75c4604039810a 0x1d6a01cc2cf0072) (w 0x1ef44f1404189e6 0x49e2b78c5a81af 0x6020b9cfc1117d 0x13cc31b41f58b2a)))) (q (q (q (w 0x13cc2ba429d89b6 0xf1a196c6330c62 0x18d21a9c65104e6 0x1f721e3c1e309ea) (w 0x1c32b83c91ad2 0x1a240c0370a32 0xdc28c8b7309a6 0x78c0e88080897f)) (q (w 0x145e587880e89eb 0x306c1da88170841 0xa9c1d3451f80b2 0x1082153c7830a3e) (w 0xd1c1588817072e 0x304a153c3b5054e 0x16421cbc3b5068e 0x3b6c4bc84b10caa))) (q (q (w 0x11a42b8800f0172 0x554404802714b2 0xe641cd86c10ea6 0x16415882bb04e2) (w 0xb7457a8c1b07e2 0x51c15383b5068e 0x9e65783970a2e 0x108205cc5d51db5)) (q (w 0xac4153c0591836 0xac61da8419102e 0xed40f08b1d02b1 0x9c445b41e19606) (w 0xac413a81e10577 0x1e5c6e24027804e 0x1d2c19988168563 0x306c1cf4027804e)))))) (q (q (q (q (q (w 0x9c1da82a300b2 0x2a0458181548547 0x2a040ae4333876a 0x265c61c8b5482bb) (w 0xc411c8937079e 0x206c6fb4397804e 0x24dc1e789970737 0x30041cb800f0456)) (q (w 0xe5e01382a5076a 0x5241ce81470841 0xe5c3c080eb0666 0x51e01382ab076a) (w 0xe5e08a80df0665 0x8b40a3c1471295 0x51a1cec027045e 0xe74007823d0482))) (q (q (w 0x51e013898d072e 0xe760f2856b02bd 0xed41cfc76b12e5 0xe9e28b8469164e) (w 0x203440d81251385 0xe9c4de8943024b 0x9c12089530472 0x1dac4ab42398a2e)) (q (w 0x254c1ce8239129e 0x9c1da823d005a 0x145c2348b27028e 0x145c1da876a8473) (w 0x32bc6048c1a874f 0xe7220cc1e51962 0xe761da83a701d6 0x24ec1e7839b1359)))) (q (q (q (w 0x3c4ec894f0456 0x2c9c0a38027073a 0x8e41cb851708d2 0x26f409289568737) (w 0x8bc11689531286 0x3c28b80270456 0x51c1cb82390736 0x26943b58c62824b)) (q (w 0x2e3c568899b0457 0x145c1da8365022a 0x266c4a9822a845b 0xed400781fb118e) (w 0x8ae01382a50a2e 0x57c60d8a671011 0x266c3b581e51962 0xccc4a9811d134a))) (q (q (w 0x8b4115802d0052 0x145c1da8147024a 0x49601382a50556 0x4920a3c3b502b9) (w 0xe5c00741258d8a 0x8ae1f88b4082bb 0xed40fb8abd14fa 0xe64210422d804e)) (q (w 0xccc08c8a7d0572 0x9c1da815d005a 0x5761168a7f1606 0x189c02ec05d0ae1) (w 0xae44758399167a 0x47453e808108d6 0xa419981e10232 0x145c1da8031005a))))) (q (q (q (q (w 0x57453f8b03004e 0x36c199415d824a 0x8b40ae800f022a 0xaec1994125824a) (w 0x17602e8cb082bb 0x9c408a8b5103c1 0x174013827502ba 0xe645d2808108d6)) (q (w 0x57408a8119023a 0xed413a8271053e 0x49428c80270a2e 0xd542b88c6280bb) (w 0x57602e81250a32 0x162460d84f90c6d 0x10646588caf0c0a 0x8ac53e81e512a6))) (q (q (w 0x7860ae805d076a 0x8b6581841b062d 0x8e64d48cd5131d 0x8e46028c6f1dfd) (w 0x1d04116815f018a 0x1e5c1038953101a 0x29f415c869d0a2e 0x3f402e83b50456)) (q (w 0x4940f0815d028e 0x1b14013822f03f2 0xed41158a7d0572 0x75c0af412580ba) (w 0x2d440ae83b503c3 0x5740a38115024a 0x2a3c5a84125804e 0x4743d98b8f0666)))) (q (q (q (w 0x9c1da805d024a 0xa8c0a282a680bb 0x9c02e82a9076a 0x14e0298eb8804f) (w 0x231c28a82750c11 0xc4202ec365076a 0x42404125859a 0x17439b800e828b)) (q (w 0x1ecc08e8a8f164a 0xa2409280bb076a 0x174013896c80bb 0xcf4609405d92e6) (w 0x306c53e8bf48177 0x166a092c3b107e2 0x13dc0ba4147834e 0x32bc61d842882bb))) (q (q (w 0x2cc084850a82eb 0x13fc2ee8ab4834f 0x8b62168a8c83f3 0x136c1d0846b0405) (w 0x1af41a9423989e6 0x3adc2de87f484e3 0xa7e390825d07c2 0x99a151c4c30cc9)) (q (w 0xa96344868d05fe 0x172454d42a788be 0xd8c52342a98e8e 0x3a942e1829c8557) (w 0x32bc57442bb995e 0x9e435e81248623 0xc5e0da8bce824b 0x317a0d0c1a10845))))))) (q (q (q (q (w 0x134c5f34333995e 0xe5e3588d4686a7 0x24c21ccccaf0855 0x16ac699439b8fa6) (w 0xe9e752842a873b 0x28c220cc3591b9d 0xa6a240c79b0d4e 0x5a419645158632)) (q (w 0xcb61ac8f8882d3 0x4e00980190531 0x2a5228bcb6f1119 0x140c28b451f8632) (w 0x1eec45c45418eea 0x19245b345458f72 0x143407585348ae3 0x17543d145758ac2))) (q (q (w 0x23cc1fd84568b7b 0x2a8414543fb8a72 0x1f5437688be8517 0xfc23e46098aa6) (w 0x118c1ab882b1da6 0x1c844578f870712 0x17643f888b905fe 0x1e6c01c8cd307ca)) (q (w 0x158447f460f8d56 0x8b429b46278a1a 0x1a0601b80068cab 0x4f2365c0f10a75) (w 0x5e21e801b002e 0x41440c85e10339 0x209c03081608d9f 0x65c422883110f6)))) (w 0x5861a88b071552 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17249050677),(3,1026937271796375576),(9,468396903785209861),(11,97926090784102505085403161),(15,27204004159657835187290116),(19,106115154387097),(21,125358554259597),(23,75565981266202486929530982),(27,5704785945),(28,69825498636343),(29,8191322758109136601190),(32,9445804952208547586144),(34,3837359656632313913361),(37,64382716314351885700243604),(39,240188176051341563911030865924),(40,70126147015730145602445445),(41,70124486732196270763614341),(42,53332622934033),(43,7969822190145160536085),(46,100616656592982),(48,1787984580960362514),(51,8818606645399898136716),(54,499958389288804420),(56,10604380207),(57,38387896309796545851760660),(58,905323042515001497),(60,222654191878160),(66,572010484828921908),(67,1062977070777532518),(69,17282053283478733099583598636000542724),(72,1648378493828644910),(73,31435650392684366317953041),(75,105),(77,8449581681490282094725),(80,959367887847760037),(81,9445732885817342435424),(82,9445804952208547651729),(87,238708374248824851),(90,382836206641291283),(92,968382783817932895),(93,7416419875081774465177),(94,974901),(101,3726679198787327926308),(103,824258249222332564),(105,250093812170479058623748546581),(107,4686004480508332490802),(108,3099287210256935043076),(110,1031423831812808851),(125,53199119357137852752724021),(127,990908476992716841),(129,9445764404414980137129),(131,7933059328928937877606),(134,954832946501181495),(135,864784047455862836),(137,999917878961954963),(141,65289927079805032363884680),(146,7416460417374965014630),(147,60755311598650549368684640),(148,1108014716520022118),(154,46733808017427),(160,53332622581777),(161,139105000005852),(162,9335178471028568891445),(163,75566055071195379098968215),(164,68916741670855888258506900),(174,905316444572622988),(176,17614319603709528420488620353375043588),(180,348485701837885661893755951842530741903385),(183,563001636575420442),(184,99517749108869),(185,4575269961323594121260),(186,7121298997547969658976),(187,70126146975197199670255779),(188,995364242830393397),(199,283752067506569232),(200,4686022498754461663263),(208,9445602264933326971031),(209,495233748711197223085636001940),(210,4990007617582793217391283436707893),(211,119989208389033215431745559),(212,1153052361860161737),(214,38388006922701498422321205),(219,118210990497894),(222,125909316878540),(230,10805829728),(232,88521357598816),(233,106113677910112),(236,10805780576),(238,10805715040),(239,9224480046622352777363),(240,7969862735735947427976),(241,88520954880096),(242,106113677860960),(243,106113677795424),(244,7084274890716094791777),(245,29319919527906968059756568),(250,1004423677880828052),(252,4990047234985534171455083749498965),(254,7416487432919978786868),(256,9224480046622017118371),(257,8449581680390435315910),(258,14832738400),(271,574459795051730762488013561893),(275,454910295165779973),(277,7121271975399778410649),(278,108308808376356),(284,8449572673190710648928),(294,572010485097603104),(297,1062977070777671843),(298,1139531116543770772),(309,55617339989819574940057736),(310,119688268305301606727295008),(311,8634121187518869840077),(312,968384432145981542),(313,92919941062758),(315,96218610196582),(316,100616656707686),(318,100616522457190),(319,100617059360870),(321,783718705347706983),(322,9076766462650938220691),(323,819750800901554279),(325,30829305676288553679716361),(327,128657156366540),(334,9445723874768790487136),(335,4685941425712683933737),(337,3837377684776262672452),(338,5963320608758734235036160794886178),(339,443777057987330707907093976387748037460002),(340,140204713017440),(341,9224480048271284691107),(343,815242252061605928),(344,3837386685926659637270),(347,70126146961678702662951015),(349,117111478820960),(350,7859141737248580796456),(351,1062955626542694545),(352,454916894383251476),(354,1135028615890567264),(355,139096677326873),(356,14227611673),(359,684616968858951735),(366,869299193029853337),(367,58035154771594431362695316),(368,117110337872041),(369,4649079464410648657936),(370,77380587633865029775368294),(371,34636696854536),(373,8707894643664815759462),(376,9076667383459068944550),(380,463924643527991334),(386,819752450236145829),(387,68916889258322026468835528),(388,7121222423156741546037),(389,100067035119783),(390,117110270763177),(392,8707768532430694457440),(393,609136625364764877852272533606),(395,725126272807804936),(402,100617462030484),(404,1148547111690059878),(406,531454995149791251),(408,8560320698775345209508),(409,106115624271968),(410,1108014713231712358),(413,531472589483319315),(415,125906229502054),(417,125351238336548),(418,117110136389781),(420,117110136447129),(422,628942758376426354819312910400),(425,9335160512713541959782),(426,905329639316308121),(429,481942341511651369),(448,4353854987593411125299),(451,34088551759894),(455,101167217803417),(457,1139531116745236628),(459,328785315336847385),(460,869295894964732000),(461,119990499773709465162162201),(462,563009882509910036),(463,64684320575430343671947337),(464,8449568162992670687328),(466,55617340003330369727438868),(467,1153027619828400224),(480,16913006764),(483,77379443782593024921575520),(491,633896634854998738484703133844),(502,4612172464368527310884),(509,4807495643222139361526742492004500),(510,140204713132205),(511,8412580083309285474341),(512,71032730632416633300484259),(513,7010591510958326489190),(519,3837377684775725506565),(523,77682560577619534917451926),(524,4501537032622934777875),(538,574473094970082794893888233608),(553,2576128494387741050672339195822126),(556,14966546578),(562,7859182270745813557288),(564,13423403111),(565,14362927207),(571,6789217060823797243972),(573,463922444504834121),(576,495452590436704297),(577,544758000001949215288034312279),(578,8117526774615044055188),(579,1031448573777617060),(580,3800466176181677776937),(581,7342335623273948921894),(582,119311374540937),(583,1044961021927252169),(584,490932494578032665),(586,468429893160804397),(588,828762398336139316),(591,1148545463496261734),(592,70730720718609487465332872),(595,833265441161150488),(597,71939646556238516089069670),(604,53332622811168),(606,116561655931021),(607,139105065934913),(608,2048738796925753159767451591057433),(611,77380034168492423705805005),(612,1153052361323290800),(613,1153052362061488304),(617,16980599013),(619,129207046316134),(620,140754468774089),(621,119311307448416),(624,563017030409297997),(627,3542139695506580029456),(628,1031423832416747666),(630,14027432032),(631,1044943977483362406),(632,1153052360249286801),(633,14027399264),(634,95668317397088),(636,14026940512),(637,941364485729419361),(642,9335178507318828236852),(645,14647120165776485146642),(650,797194311400996872),(651,2535558722513623052041773635485700),(653,139103590424740),(654,7416415375880193605790),(655,40878588658329509370252511807982084132),(656,9445804950007443751057),(671,69219342060636069860417682),(672,309516445619280203575275626500),(674,217711691915340),(678,71335183677961896250147016),(679,4686004453566807679023),(681,68726658211932),(684,4686035998007800537113),(686,119311441764448),(689,119311441666144),(690,119311441272928),(692,141304224292960),(693,119311307055200),(695,119310501748832),(696,125907236061286),(697,255046175499060118203006107657),(698,120960709206169),(699,977398780306587745),(700,977397680794959969),(707,3800358068347996520473),(709,64383048409776860913705068),(712,1108009768114151602),(715,1108009767845380251),(726,3911142140323983687756),(727,307038147393944822735339405316),(729,121510733455456),(730,139103053766752),(731,14832853088),(734,1004359347591594057),(735,8560320692727695614048),(736,139103053717600),(737,14832803936),(738,139103053652064),(739,436889297707253777),(740,16980353120),(744,959366238043398297),(745,9298154428528259072097),(753,68725584339012),(754,8227779338261177638934),(755,552159645417589404103428751436),(756,68915856024422285364953133),(758,122610245099616),(759,140202699612256),(760,122610244640864),(761,140202699579488),(762,122609976205408),(763,140202699120736),(767,1004422578033639521),(768,1144036915529629793),(769,1144036915261194337),(771,1157564759123951713),(772,15053106181177403474010),(774,14462634679850527547410),(775,172883715272957970601425144729415633281040),(780,122610379268192),(781,141302211256416),(782,122610378874976),(783,688330328327437770552456183826),(784,1062975421309165769),(785,121510061940832),(786,9076766468696171503718),(787,8191322759758336958614),(788,119311038685280),(789,7010591510958192271462),(790,9445732885817342951520),(791,8191345279406278180960),(792,9445732885817342558304),(793,9445732885816805687392),(794,9445732883617782431840),(795,9445723876418527690848),(802,609132695986992818824632541237),(803,14499618279578013556770),(804,15369789542),(807,15772442726),(808,15235047526),(810,65289853518002668224421924),(813,3136275284443231682585),(815,1062975417483559014),(817,37782769240634788461969433),(823,178677753790540),(827,8707894634869326946406),(831,9445602259984987791520),(832,1026937271796539457),(834,69218862391235961693569126),(840,9076870068534930620518),(841,9076870068534930358374),(842,4320673225129247021761557875695652),(843,9076843043636752203878),(844,125907034874009),(845,9076870065234516426854),(848,486445391383535689),(849,495452590638030889),(857,15638241382),(858,128108474212454),(859,128108473950310),(860,15638012006),(861,15637749862),(862,128106594902118),(867,1049464070926041191),(869,8117540287062857916569),(871,38386973720368191564406809),(879,7121226933905812373662),(890,130307497607372),(895,77380587570733809074995220),(897,1153060609606901933),(901,2072769),(904,32039855012065095822385156),(905,77380587633863379367034982),(906,8560081976655523119113),(915,16040943718),(917,15906676954),(918,141304358510688),(919,16040452198),(921,140203773485158),(922,414377898519330841),(924,1144045712696524903),(927,72241767348670681707782182),(929,8449437548707738624102),(930,4686036009554215968823),(933,1153027619761234080),(935,896281203341713493),(938,999917329072070758),(939,9408902433219554943073),(940,17249050720),(947,70126146975196649444515973),(948,64987621946024666032447634),(949,55617339782617703767531593),(953,3837215523849770311697),(959,564565947767651436614963863700),(969,1134976933005475934),(977,463922444504809545),(978,77379369959587935748825184),(980,17114783846),(983,16577650790),(984,16577388646),(992,1153061709118423142),(1003,125907236135081),(1004,9445791439210440949862),(1005,14610042008051426533401),(1011,101167217803426),(1013,8052418699641302172941567645597700),(1018,69826371108926),(1019,468414498119122961),(1020,17114718310),(1027,1153061708313116862),(1030,140750441865369),(1033,17281708413190526589696146536373886992),(1036,571991241227755547),(1038,3800358072196287201305),(1039,869299743725199456),(1040,572022027553349663),(1041,213857293451268),(1042,213862125879372),(1043,216056316706820),(1044,35667370430758769427734575),(1045,218255339962372),(1046,220454363217924),(1047,220459195646028),(1048,217706389553168),(1050,153388986351692),(1051,105561639608375),(1053,130306959990909),(1054,2576128492271936313337056757792784),(1055,3350793),(1056,328789163828871193),(1057,213858098855952),(1058,215507366297616),(1059,4612154448320146022441),(1060,220455168622608),(1061,14757800630218742456338),(1062,224853215133712),(1063,152284642295812),(1065,563005484932898857),(1067,3252503),(1069,3350807),(1071,3350811),(1072,68726725288027),(1074,959366236768223379),(1075,3318049),(1077,3252517),(1078,3285285),(1079,436899745752399889),(1081,3252519),(1082,31133566426178101195382809),(1084,3350823),(1086,1044961020786016300),(1089,269902968419188923580549472274),(1090,7933005282983690838118),(1091,14905257468874591666192),(1092,147019264542846490786566762667680261849128),(1093,15052948535398095282194),(1095,815249400431665300),(1096,3219773),(1100,3350845),(1102,2361466997901248151568),(1103,3350847),(1104,423386199433338905),(1105,25390246441303525124358148),(1107,3252549),(1108,3285317),(1109,178672921362436),(1111,3252551),(1112,2875719),(1114,12885925941),(1116,217710416576588),(1117,436879402505281544),(1118,3219805),(1119,224307486343244),(1124,3219821),(1125,216061149134924),(1126,7951019037066774338459338620928004),(1127,2150175606163128568643452198494233),(1131,15906586797),(1135,34088551882774),(1137,990909029164671124),(1138,4686004476109749231703),(1139,1416263397510015110796392331549878651709440004),(1140,8707894644217054699668),(1142,609123930057148783290159931400),(1145,1067470223769706644),(1146,218256615301124),(1148,860252403705200662),(1149,7416383839136856023180),(1150,207990550842772254959538970628),(1153,9408902454660233035878),(1160,99517144965164),(1163,4612140928723895820324),(1172,67103352950386161659338793),(1174,1139536614101950566),(1175,815249400700018821),(1178,990910129816936596),(1180,14499672300780288917508),(1182,869295894763405408),(1183,954862638146945048),(1184,9297974255401676275756),(1201,436884902143959057),(1203,828761848849571973),(1205,4381456084685895986383111464607794),(1210,58337054131051667529572405),(1216,468429892825489444),(1219,4685972947613352714272),(1224,9335106469518751998149),(1226,50583239565331),(1230,572022030372397118),(1232,3726571101399275610120),(1235,905319193217540233),(1237,16911966253),(1240,653663775507530689626870317060),(1241,314473646569893875051563532364),(1242,70125113998057619821199513),(1243,16980484314),(1244,4353931535042644164655),(1247,215420307215227245216076529668),(1248,900812295524974729),(1250,463926291520135173),(1251,8449595192838920413280),(1253,436896996973273119),(1254,16980459741),(1255,391858252256043033),(1256,4058752127206357917737),(1257,14966546581),(1258,31132127499067310207008772),(1259,968374536876777616),(1260,99517145063570),(1261,140754468700339),(1262,436879402505281556),(1263,17114816716),(1264,100617462063273),(1265,4501537039771236974642),(1266,1807988108998335512592),(1267,9445602257235738886297),(1268,9113754549483296104617),(1269,3837377684774584688677),(1270,3911115109376611991556),(1271,454892702778204165),(1272,16912908353),(1273,4353823444802960932889),(1274,747653619948109896),(1275,307039657481141533968456368132),(1276,16624242828372074685399044),(1277,1026915284316102803),(1278,3984965149814423920681),(1279,486445391383207977),(1280,100064081485887),(1281,574469467897426504574728577106),(1282,3984965150914137309189),(1283,454914145604149284),(1284,8707917141872414662796),(1285,1044961022799421613),(1286,125906229436562),(1287,463904850171019305),(1288,110512529678481),(1289,1153027620231028896),(1290,12953436321),(1291,100067035111527),(1292,531485236082286662),(1293,3763523139640452431888),(1294,567040919897271695007047196794),(1295,4058752127205888016406),(1296,117110136520868),(1297,21762362033678585266511876),(1298,109962437927015),(1299,8560226105037402456160),(1300,990910679572750483),(1301,125357748953229),(1302,900825486979563565),(1303,468396903785332753),(1305,633883637795493608715499864216),(1306,75566055071195379099230367),(1307,139105000063189),(1308,9445795941159391469737),(1309,1058471818326024355),(1310,572010485164728352),(1311,99517815996548),(1312,12148170884),(1314,9076770979996407218326),(1316,9335119975916029444136),(1317,140754468700373),(1318,3911115109377417396240),(1319,9445804950007913652393),(1320,833265447134036008),(1321,9224389965831564861542),(1322,8412440461270913384512),(1323,7859114700806403817619),(1325,833258850064269364),(1326,9335115471767519658132),(1327,69218419556783805007446152),(1328,97318120980524),(1329,7121258459103539544200),(1330,106115020038291),(1332,7969961829224621981798),(1333,534855083523274103454310801556),(1334,1031442525658071142),(1335,47834460618772),(1336,8449631219985866236036),(1337,117110136479907),(1338,990912329042010260),(1339,1031441426146426982),(1340,125906430894243),(1341,130307496837164),(1342,106114751733918),(1345,74355727132375418508853392),(1346,125906430894228),(1347,1062975417483550822),(1348,30240126828564),(1349,139102651064473),(1350,56631627382820),(1352,17281079596588255268336518619606491154),(1353,8560158544446727987336),(1355,1071984266945257574),(1356,1153061708111528038),(1358,1062975419631042662),(1359,1062975419899781222),(1360,162181052350480),(1361,1153060609606721632),(1362,69218382699329952165290086),(1363,828761848849514628),(1364,34088551882790),(1365,99517413482644),(1366,1062977070777794662),(1367,9445804952204587901030),(1368,1031425481348817032),(1369,138550546104385),(1371,68916741670855888258367625),(1372,3837386685926861209608),(1373,1031441426414936227),(1374,8560118009301034098824),(1375,140200686117008),(1376,1031441426146500710),(1377,455616644918064983299867820100),(1378,139103590449254),(1379,6752301057431114416230),(1380,16980598988),(1381,101167217844373),(1382,129757741351014),(1383,12349513875),(1385,572024229395619902),(1386,69218936178212807294337126),(1387,106115020243113),(1388,1053962173867958469),(1389,463926292795432998),(1390,563003285440069652),(1391,959382182840967301),(1392,12282388612),(1393,8781695138458540515430),(1394,125905692598374),(1397,1108014714238320742),(1398,70124745022643749386526856),(1399,567036991072847916094341660774),(1400,8117540287063797285010),(1401,69217792367483099657945190),(1403,71335072952453208495915140),(1404,499958389490360388),(1405,35738288791561),(1406,140754468831325),(1407,160630559239894627827267003932194306654212),(1408,17181941980),(1409,106114550341785),(1410,7121298991500185829529),(1411,30240126844950),(1412,59380540940324),(1413,8707894651364685750405),(1414,12953460894),(1416,9445795942808658911377),(1417,8560248627436069265541),(1418,8449581680390569140357),(1419,129208187396292),(1420,11879653534),(1421,828762947690086502),(1424,1031433178601300070),(1425,1108014716520284262),(1427,968391031162069145),(1428,8707894635969509474406),(1429,5192925808547570935605493191082080),(1430,8560320698775009304709),(1431,968391031362732128),(1432,810742502202318995),(1433,9445723876418326364256),(1434,11543748673),(1435,990910129817165977),(1436,122607426191521),(1437,486444290798067748),(1439,3800484182882397790244),(1441,70126147119328882097700960),(1442,9445881489759491457198),(1443,3984951630217771065385),(1444,633894216818887559941291032672),(1445,74357129233564152391721113),(1446,139103926198368),(1447,534852968530387177594783252633),(1449,819752450236145826),(1451,14631002263),(1452,141304223744096),(1453,9224389968582357172326),(1454,9261256435132012273865),(1455,468399103009931272),(1456,3837138964855463813125),(1457,9297983254902872915992),(1458,9445795929614049452201),(1460,140754468774108),(1461,382835108740366361),(1462,16980345025),(1465,16980598910),(1466,9261328500421825994916),(1467,328785314934104084),(1468,3984965149814021595204),(1469,454914145604149268),(1470,3837377677627759034388),(1471,64986884076261718724255888),(1472,125357748199527),(1473,3579096243393221804052),(1474,869294245495906437),(1475,9445804950007913455774),(1476,486445941273698372),(1477,50583374045252),(1478,9445723872020011360352),(1480,139102516682925),(1481,122609573044256),(1482,1031423832416952468),(1483,9445732885267049873504),(1484,125909249663177),(1485,50583374045204),(1486,564565947767651419570452988041),(1487,1139548159443943597),(1488,10201243713),(1489,1126015367845797990),(1490,108312969625746),(1491,1139540463868788838),(1492,3837377668280635203620),(1494,959367887847833753),(1495,3837377671030823256069),(1496,7933059333877948137574),(1497,106114751766686),(1498,8412706199493961580692),(1499,391847256133091353),(1500,16911966261),(1501,414377898519330836),(1502,69219341839917901845012500),(1503,1071965574308085862),(1504,454893802491289620),(1505,16624427273292065200537604),(1507,9076793500193768792262),(1508,563003285440184340),(1509,3800475185030400983044),(1510,314472437127551913360682901542),(1511,382835107532316680),(1512,990910679573217442),(1513,68916889258320926084333709),(1514,1153027620231053408),(1515,990910129817329812),(1516,68916741670850387210559620),(1517,139103590187110),(1518,941364485729673313),(1519,1144019866925113397),(1520,869294245227561108),(1521,1053968221517553861),(1522,1842025578270933025),(1524,4612154448320548675625),(1525,121509256011858),(1526,257522660704686531363129729047),(1528,572025880072405054),(1529,531478088451285062),(1531,905329640255856742),(1532,1153061709118160998),(1533,9445602264933326987424),(1535,1062975420436652134),(1537,9445602261633785397393),(1538,531472590490353686),(1539,67626139820100),(1540,9445732883614561083488),(1541,129207985578148),(1542,4648867771588662247440),(1543,14315110302044345597968),(1544,3726688208735562776580),(1547,12214247475),(1548,3800421132487614685207),(1549,106115691372688),(1550,8560284664479895593158),(1551,9445602261633181343881),(1552,544517586435451098012144985773925164531730),(1553,1076465322825826422),(1554,131407546130650),(1555,9445777922363506688176),(1556,1153042464376037472),(1557,9076798002144061104275),(1558,3837377677628765667349),(1559,572025879401341013),(1560,139104999932077),(1561,35667149065308140458106903),(1562,8560262142083443769353),(1563,294030552683181666027296840680247660978214),(1565,106114550341728),(1566,1153027619291398207),(1567,21103969179243074555277377280701726750),(1568,9445804952206936744094),(1569,69827377741886),(1570,563017030879158357),(1571,8154447287659701805158),(1572,391847256132993049),(1573,869295345208918142),(1574,9445804936813304217769),(1575,869294244757708932),(1576,619033495000543447372092186660),(1577,8781713156152967176329),(1578,463904850171043881),(1579,824258249222332518),(1580,3837377653436489867269),(1582,8707894637618642919526),(1584,16912842817),(1585,106115154387040),(1586,2361390425161636970512),(1587,3984965149813551734820),(1588,9445602261634255036512),(1589,8052366703741283899272020667547652),(1590,9445602261634725052560),(1592,1153060608667369690),(1594,9076870049834910638119),(1595,9445881521097921052768),(1596,9445732879216514170973),(1597,11543748661),(1598,31435797966661147397750805),(1599,633883637500336694137533497496),(1600,128657693294688),(1601,3911092595229584539652),(1602,1130524467246309524),(1603,10256772556582583205911),(1604,117659959255191),(1605,17248559230),(1606,118781315487992128087465988),(1607,9445602264933259804825),(1608,3726571092053426774024),(1609,869299193969508505),(1610,4095654622005155168302),(1611,11879686302),(1612,572024230268117079),(1613,3984965149811403948052),(1614,247727119315181573),(1615,69827377856604),(1616,486445941139071012),(1617,31435871632023757810442248),(1618,8449410519962276364451),(1619,4612122914324044087316),(1620,3837170490052855488520),(1622,454892702174224403),(1623,17248559200),(1624,7121298997547969486944),(1625,3984951630217771032612),(1627,563009333223923732),(1629,12349055041),(1632,572024229194113079),(1639,436862909092601864),(1640,436871705521192977),(1641,38387305919409498479771664),(1642,3837377677628094578708),(1644,4353895527687310065702),(1645,463926291654434857),(1647,38387305919409498815537198),(1649,463926292661215268),(1650,860275499691294860),(1653,8560320698774204096645),(1655,3837377677628564643848),(1659,3911115112128210075664),(1660,1783495275789672464),(1663,9445602261634725028000),(1667,53332421550100),(1672,101167217672339),(1678,292768063391211537),(1687,46734747738132),(1694,7084364968207005712532),(1695,101553347930352102320373776),(1696,106115154485396),(1702,12349513892),(1703,12148031637),(1704,468400752277372933),(1708,17249050750),(1710,486445941138989091),(1711,3984965149811403989012),(1712,1765480877145907216),(1713,100067638698036),(1714,9445872497404179644460),(1718,51682885672982),(1721,3837125451857222836232),(1725,38387453524891685003911241),(1726,1022435876964696212),(1728,1031419433430794380),(1729,3837377657284981891077),(1731,216057726263300),(1734,3911101602428839280644),(1735,30225064149928122012286980),(1737,3837170491702391414819),(1738,982955825293259964260374749202),(1739,1153027619761332384),(1740,16913006645),(1743,17249067104),(1744,99517816127620),(1745,31433584114150981452881941),(1749,571992890495377430),(1751,220690126978818056),(1753,38387305919409498479984711),(1754,257510570782376071020819980296),(1756,58336574317506131696984108),(1759,12080128045),(1763,3173164278886158188548),(1764,486447590608248900),(1765,4095654622005155168305),(1766,499956736397221924),(1768,12080619585),(1769,1153027619090071615),(1770,53332488216599),(1772,2393537275542229060697059556999172),(1773,7859258841836089974932),(1775,1031430429688012948),(1776,990910679572963476),(1778,140754468798693),(1779,4685972947612547407904),(1781,436884902143983641),(1782,17181941996),(1783,1026930672377978965),(1785,1026919682362613907),(1786,17181941989),(1788,572010485164728400),(1789,140754468700204),(1795,572022031244836955),(1803,990910679707459780),(1809,125356405497893),(1810,8117540287063797440665),(1813,534850852836411352306643288212),(1817,16322195845417702990692356),(1822,125905155538988),(1823,14295515285),(1824,6494037635399687618700),(1827,117112149655684),(1828,1026937276964839561),(1829,990909030103941189),(1830,38387305887873854989656080),(1831,3984965149812410720297),(1834,4612172464368527310916),(1836,32040113316027771239383056),(1838,477900472245684997228256264279),(1840,990910679573102745),(1842,4685936901221664596009),(1843,14499672296930857369604),(1845,1769961385082691605),(1855,1071984267951915110),(1861,4353895523839958990921),(1864,53332622319625),(1867,1153027619291472025),(1869,1031430428882346029),(1870,1044961022799421484),(1872,572010484829044798),(1874,12953329760),(1876,70125077104573321095487640),(1880,66498890031626628634001540),(1883,572024229798092847),(1888,128657693253836),(1889,15705284821),(1890,7859263336088862007444),(1891,1153061705292906672),(1893,572025880072536158),(1897,32040260867454665727688722),(1898,3837359656632179630088),(1899,436900845800652817),(1900,436899746289295377),(1901,999917328065290387),(1902,1058471270181019780),(1903,564567156693471053444235296900),(1910,995351048690933780),(1911,117108861214852),(1913,70125113998062017867710609),(1914,1112518865903722660),(1917,3837377684774920298501),(1920,8449581680390569533588),(1922,900812295256481924),(1927,4685936917165052977193),(1928,463901001746030614),(1931,74356059205296692592320662),(1934,25993897577256564964868112),(1935,10256777044239291965461),(1936,990909030104334517),(1937,828761847171793028),(1938,139104127500492),(1939,17181942010),(1940,121504558719084),(1949,436871705521209361),(1950,572024230804963375),(1952,224854423273516),(1954,8117526766917120196756),(1955,1031423832416870548),(1958,486444290798067732),(1959,1004407728787923062),(1960,4612235513113774563373),(1962,8449599694786998206597),(1965,101167216762901),(1966,455616642962529967501560520789),(1969,3837377677625947004933),(1973,3837359656632314044433),(1977,76168968148188647481917488),(1978,391847256133115929),(1979,572025878663061566),(1983,54429986775078),(1984,9298059801251587727429),(1987,531454995149824019),(1990,3726571092053426774041),(1991,117110941868213),(1993,563006585048506404),(1994,463904850170945558),(1996,100617461899412),(2001,4538430527368699109414),(2003,1139536614974202025),(2009,12282405017),(2010,117110270763161),(2012,887268507200036900),(2014,15717659148632994053505028),(2018,3726625153942532038681),(2020,1135035763789889620),(2023,8449599696438547783828),(2025,108314177724565),(2031,1031445275377049801),(2034,8560230603689764896913),(2038,138551351410741),(2042,866596112242180292797012377630),(2043,15053110669932885622814),(2044,972894623742074901),(2046,819750800968704165),(2059,125357748199465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481207 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x278a368c3db1371 0x136c4e346d38da6 0x14342ae85348dab 0x14343d781a48db7) (w 0x1cde41388cc834b 0x1d723a0c4b1136d 0x2bfa3a3ca610d8a 0xc04106838d145e)) (q (w 0x22b464688271b0e 0x1a8c66d8f8708be 0x1d4e356879b04be 0xe0662483810719) (w 0x1fee2b781e502bd 0x1b3e0dc83e70d9d 0x217c057818b02c9 0x2be4f688bf016a))) (q (q (w 0x2f841ba8361055d 0x30420c5c289076e 0x31c1f686670b52 0x14342bb42af86d6) (w 0x203e0688f4c9013 0x288240bceed0fc5 0x14e4471851113b2 0x2a22428c0f71067)) (q (w 0x1ecc155485f85a6 0x21ee01c89588557 0x14ea43fc5cf16d9 0x25b2404c5391012) (w 0x2144a7488d90fe 0x22344b848a5928a 0x266c086895e911b 0xb3e167890e916f)))) (q (q (q (w 0x1f0c3e28ad90a71 0x3c140ad48c18f0e 0x29427d415b82b2 0x23bc2ed88ca814b) (w 0xbfc669872505c6 0x231e31d8cd90d12 0x148a414c3011051 0x126448d48cd9906)) (q (w 0x240454589228933 0x148a46ac92b124a 0x27ac334459f8b3e 0x3932475c63b0d56) (w 0x66474548ff9db2 0x141c03c89278a92 0xbfc1528e3310ee 0x21de3cb845d0d12))) (q (q (w 0x2c22498c5070da5 0x3a8249bc2d705a6 0x2f9439285b1130e 0x20bc45f88ef11a6) (w 0x258c422493b9196 0x209c71989cb070a 0x1e5c3d1854b0a0e 0x24c4415454b88ba)) (q (w 0x16c420888d106fe 0x21141338ed90386 0x21da1bfc2ff10e2 0x141c76c86d306b2) (w 0xdfc45e88270b62 0x10dc49b854b0bbe 0x24ec3748b09041e 0x1a245f98adb05fe))))) (q (q (q (q (w 0x23ac219843108ba 0xd6c3cb86ab0c76 0x23ac21884331276 0x117434482ff17e6) (w 0x1e5c3558adb0c76 0x3a4404a437f879a 0x2cc369450789c6 0x11bc1528d871272)) (q (w 0x66c4268ff68a97 0x18423d1c6130822 0x238443985eb0a96 0x102c0dd8be51062) (w 0x209c2d88ed90f46 0x21122a5c71d117a 0xa923d1c1bb0386 0x66c1ee861508de))) (q (q (w 0x21142f5850690ef 0x23643d1841110ee 0x83c16c854b10e2 0x18ec374871d1612) (w 0x10c41e68937086e 0x10cc1bf87970d56 0x16c447f450791d6 0x1e8c46987250822)) (q (w 0x141c465882f11de 0x10c41e68433126e 0x15f430a450791d6 0x138e76c84e30a97) (w 0x1c964788cf90e49 0x11bc3bd81f319b1 0x184c30a85810afe 0x1aac31d85db10ee)))) (q (q (q (w 0x7cc15245db8f2e 0x15fc237877b19b2 0x1fa41ef86130c2a 0x21cc2ed82e30fda) (w 0x138c254863b0e4a 0x1042271c7970d56 0x138e47584e3126e 0x176e3df840b0fe5)) (q (w 0x6ec0e182e30bb2 0x1e5c28384a909c6 0xb8c2ed8a4c8953 0x11d446386150376) (w 0xa5c6488687008e 0x12a410b835b0642 0x23ac21886ab0f2e 0x138e2ec8e068953))) (q (q (w 0x141e2c285810c21 0x7ce0f98d8704cd 0x99e2c1857f0c21 0x18440dd8be51fed) (w 0x1ee43de85b10c2e 0x141e45e85071196 0x1ba436b82d11611 0x1dec13388cb05a3)) (q (w 0x2684345843703e6 0x1a24237850708e2 0x10cc218837f0952 0x1e5c355863b11d6) (w 0x99e31d82d083e7 0x20c2168c54b0c2d 0x22fc16881bb0386 0x7cc439887904ce)))))) (q (q (q (q (q (w 0xdfc21884330a0e 0x18ec254868908de 0x6ee3cb86ab11d6 0x104404a88771089) (w 0x2c24107893705b2 0x16c4469882f0dd2 0x1e8c30b82d1079a 0x11c44d081bb10e2)) (q (w 0x1e5c254868908de 0x10c4219863b0d56 0xeec4a2409591d6 0x21420ddc9070932) (w 0x244c48689050b9e 0x2c46c3860c8387 0x6ec13283870712 0x23541e481c300ba))) (q (q (w 0x70403b8437079a 0xc7431d88290822 0x10b4219837f012a 0x1de3cb86ab11d6) (w 0x1dc10b825d052d 0x1de3558095063a 0x139a04ac6d31195 0x1b43788d8d124e)) (q (w 0x1aac344866508f2 0x1dc22e863b0f2e 0x18ec34482ff041e 0x2b6c22e86ab0f2e) (w 0x2a3422e86ab0fee 0x19bc220406d938a 0x260c01c898a80ef 0x27fc49940b192b6)))) (q (q (q (w 0x15479e883c8377 0x7ce1a089328387 0x32606485ab1821 0x97602486af19dd) (w 0x99e552827915dd 0x1c4a13cccff1265 0x96446642d989a6 0xb6c5568295085a)) (q (w 0x1b9437586f305ae 0x3cf402a8844863b 0x22fc44f83e886ff 0x2e2c00d80d487d3) (w 0x167472a40d59736 0x10c629b8535085a 0x11064a886ab1295 0x18b223cc4f50c69))) (q (q (w 0x100a24cc4f31b3e 0x1e5c7d144038e86 0x12cc2e282c48953 0x139e22d8cda858b) (w 0x27c143cabd050d 0x132c27d8fe500fa 0x8ec499409f8ec6 0x152e26a84b28a0f)) (q (w 0x15fe7808fcf0a1e 0x24ca119c2331265 0x136c5a1458198ba 0x1ebc2338e7e8b07) (w 0x15322c2c1290e4e 0x192425787d909e6 0x18cc2f88b0c8bb7 0x18366578a270eca))))) (q (q (q (q (w 0x4e2308c4f30f49 0x1ab44fa46878212 0x1a2612f86b104ae 0x2da4562899105b1) (w 0x1d64042897c85b3 0x1a7424f86890002 0x21612f864904ae 0x1abe4aa8a0b18c1)) (q (w 0x36ac54483bf00ad 0x26240ec86af06ce 0x270c01c8caf0ade 0xdf414480851226) (w 0x1a7424f8689051a 0x15e12f864904ae 0x2e6425985b71719 0x270c01c84f30fb2))) (q (q (w 0x2d32146c6491226 0x2da438280390bb6 0x25f41dfcac5088e 0x127c3448057051a) (w 0x97c32482570d3a 0x111c16389a480af 0x127c3448ac5077e 0x97c32482570d3a)) (q (w 0x4b429e8168851b 0x16dc16241699346 0x26245138169058f 0x13cc4d187d9006e) (w 0xa344e180390b06 0x95c34e849f0d12 0x5a602b825f0c92 0x160c4b880371311)))) (q (q (q (w 0x2144e18039195e 0x95c24f805702d2 0x97c32486890d3a 0xe43ac82d880af) (w 0x127c73f89990e4e 0x95c02b899708ce 0x1a2429e86b10d3a 0x25ba02bc25f0c92)) (q (w 0x4344be40858d62 0x2b04384876509e6 0xe44be410d8682 0x118473588ac82d3) (w 0x24540848c050d0e 0xa4412c834d134a 0x127c34486b10f36 0x2142c1864904ae))) (q (q (w 0xc72146c25f0d3a 0x167464f85230036 0x1a746b685d50c66 0x15c27f825f0522) (w 0x191c47742918d12 0x1fc43bd80d70e46 0x1edc3cd83850706 0x175463c8b9a81af)) (q (w 0x13fc06b8d6d0522 0x1ab412f825904b6 0xa344b880570d12 0x5a42c184f3144e) (w 0x127c344810d1266 0x97c32482570d3a 0x25f2086c407010a 0x5a4657428d893e))))))) (q (q (q (q (q (q (w 0x1a7424f8689021a 0x43612f864904ae 0x192412b869d0519 0x20dc3f8416984be) (w 0x301422d8e7f0e36 0x95c0b487b701ae 0x1e6c34e825904b6 0x43402b825f0d5a)) (q (w 0x2c206bc68909fe 0x25c42c18ac1166a 0x127c042810d01ae 0x14f434e825706fa) (w 0x15c12f86490d12 0x15c356897680af 0x2064410819c80af 0x2162f083e71baa))) (q (q (w 0x2c6361823b1369 0x11e206bc6c113d1 0x1e5c50c410d89e6 0x30405b853882d3) (w 0x6763848932816f 0x8ee18c83210eca 0x1382146cc311265 0x24ca148c439180e)) (q (w 0x13c44994245848a 0x6860d083a2863b 0x1acc1a0c707098d 0xe0e22e8168869b) (w 0x1d641c2c5c91601 0x49609284028747 0x1e421dfc3fd1265 0x22721fece4706ca)))) (q (q (q (w 0xd7c7a344039052 0x36d417a8bc288c3 0x4c6098812f0026 0x11e62c38d511b8d) (w 0x209c426801319a1 0x25da24fc8ad1166 0x6f439f44c78d46 0x1d6c2e285b50eca)) (q (w 0x1c145b486bf09e6 0x1e444341bd8eb2 0x21a41b5822889c3 0x23c5bb80131046) (w 0x13842068b768453 0x20745f682290262 0xbd4082825f0d4e 0xf40098dae8263))) (q (q (w 0x22b44598827109a 0xbd4082813108be 0x4c6353825f08f2 0x97c3538109143d) (w 0x131c32b81308453 0x3e1c240864313a2 0x24243cd82290d1e 0x4c612f86a7143e)) (q (w 0x131c4aa84d30a09 0x131c09886990d46 0x25cc2b089288453 0xe476585d512e2) (w 0x75c3ab830912fa 0x27441ec81310f36 0x25b426387090d4e 0x2e1455344f192f6))))) (q (q (q (q (w 0x4c44a383b914ca 0x24cc278896d1266 0x28bc17a84e089e3 0x146c4b64505852e) (w 0x65c282820709e2 0x1a9c4e8825f143e 0xd428a44f1898e 0x13c410989468a0b)) (q (w 0xd7c07483788a2b 0x81c0988515001e 0xee44b645158152 0x26a076c0ed06f6) (w 0x8a45e4894d0ac2 0x4c40768949129e 0x81c26384810eea 0x2ac28a84f10426))) (q (q (w 0x3764353825f143e 0x97c3cd8131025a 0x85424086430eee 0x3a44026409b89e2) (w 0x42c2a188271072 0x4b410a809b0912 0x287c3cd868f0262 0x13c45af84810c86)) (q (w 0x303204dc6a704be 0xbd45178a1f032e 0x274412f809b052e 0x16a41e940ed8d4e) (w 0x337c238885f098a 0x187c22f88bf0156 0x3b401c84e30fde 0x213442c88951166)))) (q (q (q (w 0xbd416b82d51092 0x2d7c04d8297145e 0x1a3c098812d09e2 0x97c50f81970f36) (w 0x1dbc3bb86a713a2 0x185204dc4810c82 0x22c422f40ed9fea 0x328c046804701da)) (q (w 0x11cc204829a8427 0x237445980ed08be 0x102c1098849109a 0xf7c0cb825f0d4e) (w 0x287c3cd868f07b6 0x1a9c4e8809b04be 0x20ac74888308427 0x303a114cd510536))) (q (q (w 0x8a4193840d1086 0x84c244810b0a86 0x65c321809b07b6 0x287c240868f13a2) (w 0x26e12f86a70f36 0x25f2085c6a713a1 0x4c04542138f56 0x6ec4d4408b8436)) (q (w 0xaa437287050e1a 0x117434741bb8136 0xaa604d82a88453 0x15bc2da85ef0931) (w 0x8a44ff8993136e 0x4c412f86a70f36 0x24cc38286e50136 0x6ee0dd82a90e1a)))))) (q (q (q (q (q (w 0x266435181bd1379 0x97c353879b0452 0x6ee0dd89af0136 0x18b41c981d10c09) (w 0x1d642e080f1053a 0x2caa0e8c4f30ade 0x261431b86350772 0x13cc0e8800714aa)) (q (w 0x254411489930ade 0x1f943ac812d1352 0x97c353879b1bea 0x1a8c04d87590262) (w 0x172430840078376 0x74604d81310eb2 0x97c0de86a31309 0x6f604d86a703a2))) (q (q (w 0x1a9c0e8c22912dd 0x1c73281bd12e6 0x1e12f879b0376 0x367c08583df1385) (w 0x1674501410b8136 0x15bc27986110d7e 0x32bc27f8229132e 0xa6c085823a8377)) (q (w 0x128c0dd80351312 0x26ec10186bf1346 0x265c2b784f30d46 0x1e6c00389ad0452) (w 0x26c098825f0d4e 0x30a44bf400788d6 0x794509410b82f2 0x26c09883cb0216)))) (q (q (q (w 0x31541ec825f0452 0xf3c499879b0d4e 0x128c28287648217 0x26342b784f30d7e) (w 0xf3c49987090216 0x97c114809b0262 0x2f7a0ddc79b0d4e 0x1a3c3b785430fde)) (q (w 0x32bc6cf8f110902 0x26c12f86a70f36 0x6ec085899e837b 0x2b7c538410b837a) (w 0x18ec08541bb8f16 0x2954509410b8902 0x32bc04d8131130a 0x1a8c1ec83cb130a))) (q (q (w 0x15bc279820318aa 0x26620dec09b0262 0x32bc6cf897f035a 0x6b46e98c54835b) (w 0x8a41e5897f03ca 0x26c3cd86a704be 0x35f458541ad8262 0x6b2032c065004a)) (q (w 0x42e63d810b037a 0x260c0f28caf1425 0x4c462a83d90796 0x42c1e789330136) (w 0x24ca085c00708d6 0x251a0d6c3b9127a 0x16ac5e5410b8216 0x4c19685230bc6))))) (q (q (q (q (w 0x1e6c27f84810a4e 0x10b44b8825f0d4e 0x13cc35f82390936 0x25cc003846b0136) (w 0x97c0e840078216 0x1a085c79b0d4e 0x26c098810b0ade 0x25f2003c4c712e6)) (q (w 0x1dbc2ea85f30fde 0x15943cd84811252 0x1e098809b000e 0x42e1a88c3d141d) (w 0x4c62808835190d 0x6f602181411b69 0x3194044808f0535 0x169c0d380948113))) (q (q (w 0xb4446d88d90b52 0x23e08480ed0c2e 0x212446d85eb00a9 0x1494643885910ae) (w 0x313a04acb9b1a0e 0x7461dc89670ba2 0x8a64ad805d123d 0x1af41388b13001d)) (q (w 0x8e63d78625036e 0x22e12f808b1781 0x8ee17f83011551 0x15842868a2915e1) (w 0x1fc0e78a6a8553 0x25d449941cf877a 0x7405742d1879e 0x1dc43de85271a5e)))) (q (q (q (w 0x5402740af81a2 0x34465385a7179e 0xb563298400809f 0x20c217ac04916bd) (w 0xc8c18d882b05ce 0x161c65482151f2a 0x97c024881d17da 0x1fb40cd83ea85cf)) (q (w 0x1ddc346845f1142 0xc0444d88ad006e 0x2f0c1918a9085ff 0xc0417f838d020a) (w 0x97c7c38215104e 0x42422f43d38412 0xf4c7bf83870d1a 0x8541048827115a))) (q (q (w 0xbfa104c25f1f0e 0x2bfc7ca838d1b0e 0xa645178dcd007a 0x3e1c00382e70412) (w 0x8263cd825f0d4e 0x2b7210ac0431ae5 0x2b72173c5a718fa 0xb8a17fc2e71eb6)) (q (w 0x1c50786d107ba 0x8de11b8932870f 0x24ca19ec33d1265 0x90c4994247848e) (w 0x8c611889328487 0x24ca1e9c70d1265 0x1bf449944018e1e 0xbbe1778932881b)))))))) (q (q (q (q (q (q (q (w 0x24ca174c2e91265 0x1bc49944718e2e 0xbb6176893280df 0x92a239ca091265) (w 0xb34127424b859a 0xce619c8932849f 0x1c62035c06b1265 0x1c044994481859a)) (q (w 0xcbe19789328933 0x24ca161c2c31265 0x298c499406980d2 0x131e52f8932898b) (w 0x24ca278ca931265 0x2aac49945059562 0x146e64b89328a2b 0x24ca07dc0fb1265))) (q (q (w 0x2c1449945259766 0xafe15f89328a87 0x24ca2c1ca131265 0x2aec49945b59c82) (w 0x171651d89328b83 0x24ca2e4ca731265 0x2e5449945db91ae 0x191e57289328c83)) (q (w 0x3fb2329ca111265 0x36044994687859a 0x1a3e1668ab28d13 0x24ca357c9e11265) (w 0x5c4499407580ea 0x1b4e3eb893282e3 0x24ca067c0cf1265 0xb341ff42df85be)))) (q (q (q (w 0xf0616683c087ff 0x24ca081c1031265 0x2e7c49942d585aa 0x9ae13589328de3) (w 0x24ca37ec2cd13f5 0x1b7c49947018eae 0x1c2651989328dbf 0x24ca386caaf1265)) (q (w 0xcfc499470f9582 0xc261848932867f 0x24ca381c7031265 0xb3459846778cee) (w 0x1c4e5c88932859b 0x24ca232c4651265 0x24bc4994717970a 0x1c9662b89328e33))) (q (q (w 0x24ca2e8c5d11265 0x19c499473f9616 0x1d0e5b2893280cf 0x24ca3abcc411265) (w 0x14c49940bb8176 0x2c6058893280a7 0x24ca06bc0d71265 0x744499406580ca)) (q (w 0x134426a853283a3 0xd84121800e89a3 0x1c0e3e187028a67 0x5223acc2431c8d) (w 0xdc412182311c8e 0x14543ac83788293 0x1d6647185390463 0xdd23d1c1bf1ac1))))) (q (q (q (q (w 0x1c5e1dc87171482 0x1a7c39247a592da 0x2b6056884a8f57 0x268a143c2870571) (w 0x22e23dfc913006e 0x3cf40c7450b8a16 0x1774569861300aa 0x2a7a0c7c5a70f6e)) (q (w 0x2c5c259846b0e0e 0x111c10186d50b7e 0x80e26d84f30d7e 0x14d22dfc5c30a75) (w 0x1b8417446d58b86 0x1f5e20682ee8e0f 0x31623f4c2d710c1 0x1d4e356875304be))) (q (q (w 0x17aa3f9c78306f1 0x39432041998332 0xec41d240e586c2 0x1afc27d45eb868e) (w 0x1d7417784cd0132 0x67440a81f30ec2 0xf146a64099848a 0x91404d871b0132)) (q (w 0xdf4144812d067e 0xf166cc89468133 0x1fde4be80990f9a 0x240a40ccbdd0ebd) (w 0x305c4a3481d8d66 0x13840df8f3b011e 0x1242c388bb05ee 0x1d7426e86bf12de)))) (q (q (q (w 0x26c12f871b0ec2 0x101c40a81f3103a 0x25f40ce80990fee 0x1d4a047c79b06fa) (w 0x305c7118b6b0982 0x2661be894712ee 0xcac57f8e671101 0xa645178297007a)) (q (w 0x1a9c12f879b1b9a 0x3e540cd85728657 0x363c23c81090a8e 0x1de47c3803d0526) (w 0x97c3bb868d06ae 0x117c0848f3a8337 0xa6c17b849f09c2 0xd5c346819b1176))) (q (q (w 0x66e12f8f870eee 0x30340da85d50379 0x65c1808427100e 0x66c507838d07b2) (w 0xd9c38d825f080e 0x7cc4be88150132 0x2663cd86a70136 0x1d8c265808309f5)) (q (w 0x1b1c45d82f709c2 0xa2423680490b0e 0xcaa0cdc71b04be 0x101c04d819b0132) (w 0x2660f9897d102a 0x1f240cdc4010965 0x6f65fc8a990e02 0x12cc07f85890f81)))))) (q (q (q (q (q (w 0x10341e185c913be 0x76c15f8b450dbe 0x205418e81f30512 0x20540de42938ff2) (w 0x30419484b2837b 0x61c0be8ce50b1e 0x1a4149837106de 0x2afc1fa8415063a)) (q (w 0x3b1c1e181bd07ee 0x20540f980990ff2 0xdf4144897d025a 0xf4c6f6408f811e) (w 0x176479e889c8133 0x75c48440c1933a 0x239a0dec3cf0612 0x232c1bf88830e6a))) (q (q (w 0x22e447a80bd0322 0x58413187228527 0x1e4413889d11ee 0x138c180837f00aa) (w 0x644149899d0bb2 0x3fe43ea4161817a 0x3342149c36d1c9e 0x32bc30842bf81a2)) (q (w 0x13424481108653 0x104457d818d038e 0x20e41ac8f95006e 0x283c6c3886310aa) (w 0x97c3538d510536 0x44610b8916809b 0x13e02781b501f5 0x3ee1388625001d)))) (q (q (q (w 0x2ec2058c3390161 0x15f43f7418d8a1a 0x9c60ce8acc838f 0x8b2067c0f1019d) (w 0x30ec213422d840e 0xe3661d85828657 0x101c1de8a511231 0x148c10e854088f3)) (q (w 0x2a8a173c5a705ce 0x1e6c1c3448996b2 0x9ec1618ca4870f 0x127e0ec812684f7) (w 0x376a07dc7af01f5 0x111c29f80df0a22 0x13ee1e4888c8983 0x9645448da3160d))) (q (q (w 0x391c5e842598416 0x15062ce8e608a7f 0x307c0ac4573885a 0x6dc32284a08afb) (w 0x17c36284d70f5e 0xe449244a18ace 0x172663b897c89af 0x12360ac848d02a9)) (q (w 0x1846286855f1e01 0x1a4a0adc11502b5 0x1e0c3c682770d76 0x1b7e05e8d628c8b) (w 0x1fd2322c72f0c89 0x3cf4390876f1052 0x1fb462a470183d6 0x26e042809b0e02))))) (q (q (q (q (w 0x1c0648f80371245 0x199a391c4791961 0x279a374c63d0dd2 0x1594535476f83ca) (w 0x1ebc23344f589ea 0x1fde2f88a348f83 0x20564ff86a11241 0x1d943b086c70e5d)) (q (w 0x1efe3df89888d8f 0x265a40ec3b116fd 0x1edc64c48218746 0x20a661789709047) (w 0x7cc64986531835 0x26b401c89688ca7 0x20d61e7897a9063 0x1b8a41bc3cf04e1))) (q (q (w 0x20647fe46e38616 0x1fdc0ba4305860a 0x5d618983c30efa 0x2ca408f85970185) (w 0x119c0ba87b115c2 0x18c42b5855d0a62 0x13e43a480810be2 0x2f8c28785b30c1a)) (q (w 0x192439787271876 0x32bc5568451010e 0x30c2988112810f 0x48428685970b22) (w 0x47e24c873e8227 0x6f20bac4930ebd 0x13dc58841bd825a 0x365c40f83328933)))) (q (q (q (w 0x18d227bc3ab195e 0x2d22298c5630bda 0x1e241bc45ed995e 0x15ac2d985348c1b) (w 0x3784118472f8a1e 0x1e3c11847498a6a 0x296052875a8463 0x2f82128c2510b69)) (q (w 0x1bcc3ea477d847a 0x3a9418446f38b56 0x3ac2ce89348fef 0x17ce2f9897c9033) (w 0x185409d84dd1869 0x6dc53485d501fa 0x157c28686b90eaa 0x20e66cf897c903f))) (q (q (w 0x12ee25b84bb0cd9 0x2ddc09d80ab1e39 0x167430b48438092 0x9ae135800e908b) (w 0x212e19e86bb00a5 0xefa3fcc7f912f9 0x25f21dfc4bf0792 0x25c41df84bf028a)) (q (w 0x5166e8897b128e 0x1acc32587270d25 0x9be257826e877f 0xeac1ae81a105e1) (w 0x1d0451b81448343 0x46fd42f18f86 0xf241b382f1139a 0xf4c51b42f19772))))))) (q (q (q (q (q (q (w 0x48c2fa85548793 0xe8c4bd44bf8f66 0x17be2f7897c8beb 0x56a023c0471945) (w 0x14f4233415b81be 0x130202ec05d1642 0x1e0471241bb8376 0x1b2e2b586ca8983)) (q (w 0x26221c0c1090701 0x1a044b847418746 0xa163d982848d03 0x189237dc6fb174d) (w 0x1ec419a46258f5e 0x8ae1d9822a866b 0x47a06bc19d01ad 0x9c754411f8c96))) (q (q (w 0x21567238eb090a3 0x1f62081c33d0205 0x15bc1e347d98d66 0xc461a38310878f) (w 0x9ea092c3b10249 0x1db4619427b8466 0x215e3db87f08edb 0x13a215bc6c1056d)) (q (w 0x14042cf44e98f1e 0x4362b7810c8b3f 0x24721a6c6490699 0x2cbc2f648598d5a) (w 0x217e3ce88e48bdb 0xa42133c05d04cd 0x240ad42918b56 0x153e1f2854e82b7)))) (q (q (q (w 0x44a431c7950fdd 0x1e9c1c0411386ca 0x1e9e31d8a048703 0x212409c6b11025) (w 0x1e7c0c740858f42 0xdfe0c8837e831f 0x25f2149c21b0525 0x1f1c4be479f8f5a)) (q (w 0x1f1e3e4897c8f5b 0x25f23d4c7a912f9 0x1ffc4be47c99022 0x1ca6394897c8fff) (w 0x25f2398c73112f9 0xfcc4be47fd8ffa 0x17f62fe897c87e7 0x25f22fcc5f912f9))) (q (q (w 0xfd44be43f987f2 0xfde1fb897c87eb 0x25f2399c73312f9 0x17dc4be472d8e5a) (w 0x201e403897c8bef 0x25f2401c80312f9 0x20044be4805900a 0x202e405897c9003)) (q (w 0x1ce2302c7e50c09 0x1f9430147398fca 0x18063f286008c07 0x10123e5c7e50f95) (w 0x1f9430344058fca 0x1c6c1c187f88c0f 0x1f9620687568707 0x2e5a408cb191899))))) (q (q (q (q (w 0x734040487183ba 0xbba051c6310146 0x1a4053487380de 0x1a6c2f9846690ef) (w 0x220632787331002 0x221e06888cf1775 0x155c446c1af0c01 0x143426883068aaf)) (q (w 0xfc00d8cce89a3 0x16fa03bc077149a 0x16ec53a45bf81d6 0x16ce2d98a74913b) (w 0x1b562b580eb0da9 0x61a020c6b90081 0x1a40c1489f80d2 0x70424a84108307))) (q (q (w 0xec41a3862a892b 0x148635c85208c57 0x5f41778df302d9 0xb9439380a49163) (w 0x134c16c87050d66 0x22343aa42d98746 0x194410042e5831a 0x126c72484a28403)) (q (w 0x51e0d781468937 0xd7c100852b06f1 0x17cc6f789728403 0xa0410089710ba6) (w 0x20041fa85891ffa 0x1ea42ce870b1006 0x1ae435987f91916 0x1f1c3d684b28947)))) (q (q (q (w 0x25da251c4a30a57 0xc6448e8297042e 0x1acc25184c903e6 0x1fe464582570d3a) (w 0x13ac26a875a8947 0x1eb42fe84b308ce 0x200c40386910f8e 0x2c345a983f70ca2)) (q (w 0x19463fc8c8b0f52 0x3ff414082010ba5 0x20041fa85890c32 0x13243b1852b1006) (w 0x322c3fc84a30ca2 0x12ca100c70b0f52 0x128e26a82818b6e 0x16741d18c9f12f5))) (q (q (w 0x68c1bd44c98dca 0x2c340d8810d01d2 0x794199842b066e 0x22363248a52821b) (w 0x201a45dc79f1001 0x20e445d48bd8e62 0x14ac2e484b29177 0x6c45c348c79072)) (q (w 0x1ea440088030c32 0x159409541b18d76 0x293a095c15f02aa 0x233636284f3195e) (w 0x233e1fb83f50101 0xc5439c828700b2 0x24ac003896880b3 0x235636c84a291a3)))))) (q (q (q (q (q (w 0x32bc1db8347074d 0x32bc3a883a691af 0x237637c84a28ea3 0x24ac4dd8b47132d) (w 0x233c472cc9f11c3 0x7cc1a588dd0666 0x16741d187510ec6 0x170c4b888d50dca)) (q (w 0x2382199c8d7195e 0x25c446b81f31e52 0x1d461d186e50b86 0x1b743a887a91005) (w 0xe8c0f984130902 0xccc65788d509aa 0x109c26488ce8667 0xccc3b1862309f2))) (q (q (w 0x231a199ccaf11aa 0x135419986f90992 0x1ea432881288667 0x237424084f70992) (w 0x233435c876303e6 0x235426a83a309e6 0xe541d34481995e 0x1b7444088030402)) (q (w 0x1aec3a68caf11aa 0x8063d484810666 0x804259858d0b91 0x1032100ccaf09aa) (w 0x1aec10084a311ca 0x25c424083330d66 0x1b942ce83a30b86 0xcce1dc810c8403)))) (q (q (q (w 0x27fc4dd4395995e 0x132664f892a8903 0x16364ac82091211 0x13542c6840d0501) (w 0xeac2e189710402 0x2354466891d0772 0x233c5868c688c47 0x32bc1d184c907ee)) (q (w 0x804086858c8993 0x170c4b888d5119a 0x7cc1d3410d995e 0x188c2648caf021a) (w 0x167437288d5119a 0x22f461d410d89ee 0x2002264ccaf0c3a 0x2de22c6c5f30426))) (q (q (w 0x26ec4d186ab0866 0x2de44b8461d932e 0x25c2311c6e50b3a 0x201a311c6230866) (w 0x18d439e84f9119e 0x188e2e186228ca3 0x194641c81e50ca1 0x2002140c6d90501)) (q (w 0x58a37cc8390fe6 0x20b40b7885d0326 0x17542a380ab13da 0x13fc103820f0df2) (w 0x31441c858d131e 0x28b20b1c4390036 0x18740b18b090402 0x26345c58b9b0dca))))) (q (q (q (q (w 0x16344c787990b3a 0x188c41c852b11aa 0x1354251840d0d92 0x252a0b1c3a30b86) (w 0x128c2068163079e 0x1b942e1861d0c46 0x24820b1c3a30b3a 0x405c3fc852b0362)) (q (w 0x13540b18b810d56 0x8044a841639072 0x10341e6898502f2 0x20e426a85c90966) (w 0x20ac2a287d482df 0x259460c838904c6 0xcec40388bb07b2 0x11ec22e85d50a92))) (q (q (w 0x2e2c00d842f02de 0x26a43cc8b9b09fe 0x20e4372859d0b1a 0xe8c2ce86e50c3a) (w 0x14ac2e1899f1326 0x135414084d502c6 0x135437a416391ba 0x434264842682df)) (q (w 0xf0a086c1631072 0x64e21488030f3e 0x64e0c983f318fd 0x6c661d83f50991) (w 0x23ec5a785c30055 0x6c427988cf07ea 0x19442fb84270ade 0x4340d881930ade)))) (q (q (q (w 0x152c36e816f1072 0x1ae423586c50e9a 0xfe4401402b82c6 0xf34240410d8f3e) (w 0x64c1e6892a8327 0x1ae4362802b0bd2 0xe8c0b781630dca 0xf02015c54b081a)) (q (w 0x201a0b7c40d0746 0xd2c58688cf0bee 0x152c015876302de 0xae0b184f31072) (w 0x5be40385f71619 0x1632015c5b70055 0x20e426a802b0a56 0x2422015c5b7184a))) (q (q (w 0x20ec01541938592 0x2efc3e081288363 0x170c30e41298d76 0x6c439586e50b3a) (w 0x2552107c3a30b6e 0x27fc650820116d6 0x24ac10b86ad0dca 0x12cc36c820f119a)) (q (w 0x176c39589bb09aa 0xe8c2e189a30b6e 0x1d3c4d642018362 0x27fc35c85ed0936) (w 0xe8c4d189bb09e6 0x244c2b786350baa 0x24ac2e18ea50402 0x1e543728caf119a))))))))) (q (q (q (q (q (q (q (q (w 0x1b6439585db0056 0x13542db81b10966 0x80610784f30746 0x8044c485c30d01) (w 0xac2db81b10e56 0x1eb4162402b8746 0x2e2c4d6858d0f8e 0x162430287fe8403)) (q (w 0x83e01586350ec2 0x207a131c00917b1 0x1bda140c55f0caa 0x5c33686690d9a) (w 0x3dc2e18748858b 0x34f411685368593 0x25cc2e78b36845b 0xcee1d186810072))) (q (q (w 0x1a040788f9912b1 0x173c42a433b8676 0x143407b822c885f 0x1a044b984070abe) (w 0xb92116c9770676 0x157c0178439988e 0xbe340822d12e6 0x12cc56c85cb1e41)) (q (w 0xbc3c387c30f8a 0x3dc460402f8d02 0x20bc31e866a845b 0x14e44698207085a) (w 0x143c07b85b11a7a 0x1f8437289b70af6 0x28f425c859d045a 0x101c0e0802f0bba)))) (q (q (q (w 0xcec48486810a32 0x25ec1d1897b12ee 0x8b61868680805f 0x11241bc85cf11c5) (w 0xd7c447423d847a 0x1f8439d8e7e8677 0x173c46084851496 0x391c1b083790542)) (q (w 0x1af411e833b001e 0x9cc38a423d85c2 0x3141a28371027a 0x104418c82e1047a) (w 0x8f650081c10d7a 0x8b411e83491211 0x2f5a116c3a30d02 0xe44d485cf01ee))) (q (q (w 0x8f61d1868112ca 0x173c07b88c10519 0xeec4848a01092a 0x8f431d869f05c2) (w 0xbc11683a30d02 0x1a04017830d12f6 0x3dc1928a00805f 0x14f4421422d8d02)) (q (w 0x7040a483270aee 0x1241d189a11082 0x81c4b7891d12ee 0x3e641ba83791212) (w 0x1a0407b8a0106ba 0x8b41ef83e307c2 0x3252116c02f12f6 0x12cc1a18af9096a))))) (q (q (q (q (w 0x1f14103831f0fe2 0x297420887b50f86 0x61c1e981b50fc2 0x173c3ac842d1456) (w 0x26744bb868101ee 0xe44b9423d8f2a 0x3e6459b827392b2 0x1ef422e8dca851b)) (q (w 0x2b4c75084b90fea 0x7043ca899d0bba 0xb4e1698ba88543 0x8f448e82370b69) (w 0x7a403e82d30a2a 0x28ac0c38185033e 0x25cc2868539085a 0x70420883190542))) (q (q (w 0x25dc355828d1212 0x1a0407b85cf080e 0x286c34182a2830b 0x22fc66f84530c2e) (w 0x25ba0cfcaf9109a 0xbc11683a3030a 0xbc44a3402f92f6 0x1bc20f4c02f030b)) (q (w 0x16fa116c0eb0726 0x2f4c0c3423d976a 0x26b42b381e0851b 0xef402f87fb0072) (w 0x9c4b48a89018a 0x26b45b1862683c3 0x39c0c342a19226 0x322c40140e780d6)))) (q (q (q (w 0x322c21442a38ff2 0x163423342d38696 0x1b8c34d42e18d22 0xc963d487330f5a) (w 0xd0e01b85cf12e1 0x19121a4c9db1355 0xbbc2da86e51712 0x2e94216833d06be)) (q (w 0x11244b786ab1456 0xd147aa897711c6 0x25c41af8361001e 0xdc60c2891d006e) (w 0xdc61b882891a79 0xd844718349174a 0xdc4b88345025a 0xd260c2835f080e))) (q (q (w 0x238c5d283cd06e1 0x6141af8361068a 0x101c01b8971025a 0xbc6ac897a86e3) (w 0xd840078f5506e2 0xd7c01b8971068a 0x170a017c349030a 0xd2601b89710382)) (q (w 0x4ec4e788d90331 0x1c4423a846f1196 0x395430b8613096e 0x1f3c4bb80970b86) (w 0x25c43db87b90f76 0x1dc41a4859d006e 0xbc008895912f6 0xd741af8361001e)))))) (q (q (q (q (q (w 0xcf41774011830a 0x25ec3ea86e500d6 0x34f4017859d0022 0x101c01b8971068a) (w 0xd7c1b0800f0486 0x25c42e78185025a 0x1cfa008c02f006e 0x3c3c68011033a)) (q (w 0x25c40c2835f06c2 0xd0c0174011806e 0x2472008c0111356 0x1df44bd897710a6) (w 0x3c07c859d0782 0xbba017c35f06c2 0x23c64f86e500d6 0x16740f985c3123a))) (q (q (w 0x3e4017818b0486 0x2ebc4fc402f9482 0x41408482991026 0x290207cc0490202) (w 0xa8a082c78d19d6 0x6663d488cf0a56 0x8cc39f83fd1c79 0x1e7c40142998c96)) (q (w 0x11a4048434387e6 0x1e441e88f708da 0x17543f78f3d00aa 0x6442868a450aaa) (w 0x2460c881c280f3 0x22cc6c3885b0c3d 0x190c6ec41c3915a 0x70c22f868d0eee)))) (q (q (q (w 0x1a9c12f832d0026 0x70e178896c8027 0x1b1a196cd590131 0x300a1a2c0810a36) (w 0xcbc61d434983ce 0x31b21b8c423084a 0x9e40e581db0a4a 0xfcc3cf81a084f3)) (q (w 0x132c27c81988343 0x27ca1c9c7f90ec6 0x1bc0c343e38f36 0x11640c0406f8b9a) (w 0x1d6426d8bb487fb 0x112607b82c90b86 0x114e38d80070ff1 0xc8e19187e91499))) (q (q (w 0x29344f681011e75 0x16842ec809088df 0x364c23744758f6e 0x3652191c32316c2) (w 0xc8c18d825b1f0e 0x1d6218dc79b1172 0x327c2ce80f7176a 0xbbc10388128647)) (q (w 0x10b45158ed508fa 0x153c270446f8092 0xde410380931082 0x1f343ac859d005e) (w 0x11bc07b86cf0f36 0x1b3c01c83230dca 0x18cc0d88760805f 0xc8e3ff86328363))))) (q (q (q (q (w 0x109421583f71619 0x11be64583b903ae 0x1fea107c20f0c6d 0x11ee0f2856f0afa) (w 0x26204ec09d1381 0x3445cd40999036 0x121623888728903 0x170c2b580eb0479)) (q (w 0xce41d88420847b 0x126e1fb8524892b 0x12d621584a3884a 0x6dc6238c1d0ba5) (w 0xe4e3968392896f 0x66225cc3470d76 0x1ae429084c98996 0x23e440144cb9916))) (q (q (w 0x1ddc608860d0156 0x1994103821d0f52 0x1ab459d8f4d0d42 0x145a055c79b0866) (w 0x103e3ba8503081e 0x148c2d587d30155 0x1ab422985e3081e 0x17cc64440ab8866)) (q (w 0x432207c63102ae 0x12cc040840f0e52 0x17dc2f784f9004a 0x2ccc318863708ae) (w 0x764515817f1072 0x16fc07585c3190a 0x20e414e40258ad6 0x32cc4b74025804a)))) (q (q (q (w 0x25bc41c80aa821b 0x1f4c29140ab92ee 0x1ab42198b7d185a 0x5fc7cc895c82ff) (w 0x3a44bb810d0156 0x2ac4ac410d9ba2 0x434103837b075e 0x202055cdd101d2)) (q (w 0x1d5c39889a710ee 0x18d401585f70a36 0x2ac2b784f30c6e 0x2ae4b681d91072) (w 0x34c41288690449 0x19946e480190c7e 0x10cc3558f4d0cda 0x2ae055891c81a7))) (q (q (w 0x962e181d90049 0x25b41e680ab12e2 0x4362ce82008157 0x24aa055c0ab0be9) (w 0xfec1a2417f8746 0x1f940cd87568403 0x18b404085ef0e62 0x13cc26d81cd03ba)) (q (w 0x66e2e18839053a 0x7340ee85330401 0x8c428a8d3d0c52 0x3dc3a4819b0892) (w 0xe8c489419b8b86 0x61441c819a8403 0x2ac4b68ba112e2 0x1ae428f87628337))))))) (q (q (q (q (q (q (w 0x4444bf84f3068b 0x25c44ff87a90ff2 0x20e437786ad042e 0xe5c63a89fc8223) (w 0x1fe407b86db08ce 0x36644ff89490f52 0x1f34356821712fe 0x242c08885c30dde)) (q (w 0x17a43d4834487f7 0x7340ee80810e62 0x170c1fd84f3053a 0x85c37788390222) (w 0x2ac4bb86ad0336 0x120c57541118e82 0x2b643c085d5151a 0x14ec29a862d085a))) (q (q (w 0x95c26d84f30b66 0x1e647c68297132e 0x255407b86db135a 0x25c42e183a31072) (w 0xf3410082f1006e 0x85c35681110642 0x44605589770336 0xf344958b730911)) (q (w 0x247c48087010336 0xc92055c0ab0222 0x1e1c2c641118c9e 0xda43e8877a8337) (w 0x29441bd41cd817a 0x10cc23b41dd81d2 0x1cc43c4858c852f 0xa7641c84f506ee)))) (q (q (q (w 0x95c40385e5177d 0x2edc1f1810907b2 0x8f205ec0bd06a2 0x884064434583b2) (w 0x2cec7a68b790cca 0x10cc35586ef0bc6 0x64c48881848193 0x78e0f18c088443)) (q (w 0x886055822112d9 0xda63fc86bb0ec5 0x25b21fdc3cf128d 0x1e345614477879a) (w 0xe0c35d86910c72 0x10cc233806d0f52 0x1b64d6846d0d56 0x3a4036849f132d))) (q (q (w 0x2ac23b868f0776 0x49a036c97712da 0xa72093c1d901d2 0x1a3c1dd89d901d2) (w 0x84c2b285f31856 0x25c44b680ab00da 0xf34100406d8442 0x1b44b88221006e)) (q (w 0xb7a036c3a312da 0x94036422181ee 0x8844a340259212 0x44178812d053b) (w 0x1b44b683cd06fa 0x88216fc97b004a 0x2ac4a383838d5e 0x44178812d00da))))) (q (q (q (q (w 0x9623b896d004a 0x944aa830d12d1 0x25b405582f105be 0x103a012c3a300da) (w 0x16fc31b81810926 0x1cb42b580eb047a 0x1b62e180251d4a 0xf0c384849b0855)) (q (w 0x3a94224872d00da 0x274095406d804a 0x11ec21286fd0346 0x3a41dc837b074e) (w 0x10b4365409d9d4a 0x1bbc10b85c30cda 0x53422c80a28157 0x1a40c3818301b6))) (q (q (w 0x13e43f284b28147 0x28c2db820508a6 0xfd4292842b0786 0xdf439683f7119e) (w 0x3a9439685831d4a 0x1494051842a81b7 0x1cb41fb88cf07ea 0x5e42c1812b9d4a)) (q (w 0x36c49189191202 0x1b4752872d080e 0x12ca06dc02506fa 0xc743f281b10bde) (w 0x14940d1c45309f2 0x1cb475283f7119e 0x8f63968ea50b06 0x8f425384a3074d)))) (q (q (q (w 0x1cb42038ea501b6 0x17cc10740db804a 0xfdc46784f903c6 0x12d20f1c1e50e5a) (w 0x83e39681e50772 0x29c02d8f811715 0x16742f98619135a 0x338c399810c80b7)) (q (w 0x16c1e389970866 0x4ac2928069058e 0x79439683f7119e 0x534266818680b7) (w 0x1f1c31886330966 0x1ea43998805058e 0x17dc403871b000e 0x16c21383710a4a))) (q (q (w 0xdf4396806d1346 0x83c4aa821b03ca 0x8044bb892b004a 0x2d1c4a5405b81b6) (w 0x78c2b5856f12e2 0xdf4396809d161a 0x941e783f70dde 0x5ba036c90912ee)) (q (w 0x3a94396842708a6 0x1b602d802500da 0x36e1fb8b0d03c5 0x240404e83cf1231) (w 0xdf4012872d00da 0x256202dc97b00b6 0xecc4ac406d87e6 0x94396806d06e2)))))) (q (q (q (q (q (w 0x4ae0f98bd4821b 0x1cb4086890707e6 0x3c5a086c05b004a 0x464115828306c6) (w 0x16c03680248233 0x323c04e894480db 0x79402d872d079e 0x1b6036810d004a)) (q (w 0x241c1e781a11209 0x16c012872d00da 0x256202dc5f5021a 0x79c292872d0346) (w 0x941fb88cf004a 0x17dc2928bd480db 0x1cc41c6409d8e5a 0x1cb4036809d100e))) (q (q (w 0xfcc5ea406d804a 0x94396806d013b 0x1b648e802503e6 0x95c1cb8f7f12b9) (w 0x18e426584670d36 0x1ab437789ff17d2 0x1ffc3fe83d9042e 0xfdc58683f30be6)) (q (w 0x1fe458681b0821b 0x79c08689ff09f2 0x1bbc39683f7119e 0xe5c1f1898e821b) (w 0x119c3c2869b04ae 0x32843d484cb1006 0x1bbc396845313fe 0x53608682170d5a)))) (q (q (q (w 0x1e1434d8257072d 0x132c401846712ba 0x5344ff87a90ff2 0x1cb42fb85f3161a) (w 0x9408682170dde 0x27fc3fc414d92ee 0x1cb40a6816f900e 0x25dc012810d0dde)) (q (w 0x1a6c13f832a829b 0xa8c35c878508ce 0x2c344ff83930ff2 0x1bbc39685f70be6) (w 0x1e7c4bb8025021a 0x5bc02d806d029a 0x16c012872d021a 0x24744bb806d0dde))) (q (q (w 0x1b61ec8bd480b7 0x61a02dc05b12f5 0x436034818313a6 0x29c15687d70965) (w 0x1a40868619040a 0x79c1fb8a7d07f6 0x16c1db85ef119e 0x1cb402d8349004a)) (q (w 0x3202053c025119e 0x6c431988710e52 0xfdc53e872d09f2 0x9446781e700b6) (w 0x1cb45ea40a7814e 0x16c0538025068e 0xce45ea402592f6 0x961d1802480b7))))) (q (q (q (q (w 0xd5c1ac884f01a9 0x12aa053c9cb137e 0x1ae431284b707fa 0x375404a40d58ace) (w 0x1347ca8013063e 0x21bc053897301aa 0x4e4b784530f36 0x1a4c1038257145d)) (q (w 0x25cc3c2860d1cb2 0x1ea435c80d51016 0xa6a04ac5d501d2 0x1c12f82e3011a) (w 0x102c3098617012a 0xf641ed83dd0812 0x10ec219896f0026 0x154c48480e905ce))) (q (q (w 0xd9c35684530522 0x944bd89590b4e 0x25b448e897712e2 0x3ecc0a24013878a) (w 0x4e009896d1212 0x129424e84e70d71 0x25bc65d8151029e 0x2564173842d0866)) (q (w 0x169c356861709ba 0x25c40128909036a 0x25ec4b6801312ee 0x2a0c09f8f98811b) (w 0xd743cf83af03aa 0x1efa04acdd11212 0x4c04a89f11f66 0x4e48e808d12da)))) (q (q (q (w 0x18e431d87a90f21 0x2560c2896c811b 0x18f4769856d12dd 0x357433688610862) (w 0x44425940a78cce 0x1bc2338a5702d6 0x98c0a885610296 0x3564bb846d167e)) (q (w 0x12cc33487ad0119 0x376c44e842d0886 0x1b9406a896f0ada 0x81c00780a9014e) (w 0x1ab401283790e32 0x1744078823112ee 0x14b401940a792b2 0xce0a88153030e))) (q (q (w 0x146c23381c90235 0x12cc1778387064a 0x173437286e71db2 0x1d242188ab70b3a) (w 0x2b7c4b78033113a 0xd3c1b78a4100d6 0x32ec4ac80a70f1a 0x941e682310d5a)) (q (w 0x115a019c0f112ee 0x2eb438c815100de 0x1d242b682310a72 0x5441c740a781e2) (w 0x28ac05381870a66 0x8c43a485390ada 0x4a053c5d101e2 0x242404a896d0066)))))))) (q (q (q (q (q (q (q (w 0xcc7da80128067 0x24744bd8909012a 0x3e410e80d88027 0x1245bb813b0202) (w 0x704356803705e2 0x18f433780168067 0xfb433686670b52 0x3e409d40d590c2)) (q (w 0x1d6206cc6ad0092 0x37542ce87d31f72 0xc9c2bb853d1086 0x21040a4813b05e6) (w 0x4b42368049072e 0x25dc35683cd0382 0xde4103837d06ea 0x175c4b940f98022))) (q (q (w 0x184c049828119ee 0x1b9c3e9896f0c2e 0x70435680d50dda 0xde410380f9006e) (w 0x61407b82210462 0x444bb812d079a 0x25b401b8971004a 0x3f243ac40d58026)) (q (w 0x314433687ad085a 0x11ca07cc0f70462 0x167403487591dba 0x59c1fc8dd50102) (w 0x14f443283a91086 0xc7c12b857701fa 0xe5c0a4813b0632 0x4b423680491082)))) (q (q (q (w 0xdf407b81c10022 0x9412182070f3e 0x229c46482c4821b 0x12ec27288c51186) (w 0x1ab40e080370c2e 0x19a4295808c8223 0x16743ac842d0886 0x8c408689970222)) (q (w 0x3e4372894106ea 0x441bc8207004a 0xbc44aa86ad01ee 0x81c3b98977006e) (w 0x25dc11083790d5a 0x4b43df80f70022 0x26ac4c482f112aa 0x4e06a80131312))) (q (q (w 0x23602488ed072d 0x3c9a009c0131239 0x4c06acb731ab2 0x1f7452487de8027) (w 0x4362388f2481f3 0x44603a829712fd 0xde208dc4a11305 0x326a09fc33b1b42)) (q (w 0x24444a34149855e 0x5367ae89708297 0x4c4f889111211 0xe0c0c2414f92da) (w 0x25c4008812d0026 0x4e4b6814f006e 0x167c5bc85a501a5 0xcb400940378866))))) (q (q (q (q (w 0x34e08d897e8027 0x4a08dc835128d 0x227456c40138782 0x4a0a7c0eb0ada) (w 0x10b47a2401381aa 0x18ec5848665040e 0x546576828681ab 0x202025c0eb0095)) (q (w 0x1e7c58182d30232 0x10a208cc3b307e6 0x322c4064153866e 0x5be20381dc82cf) (w 0x60e5b987c91e4d 0x6c608d81a38026 0x108c0eac1db119d 0x78e1db83470cfe))) (q (q (w 0x75621181d50855 0x78e64581e31239 0x25ea0f3c1b10026 0x68c0f382171f26) (w 0x2c3426441a392ee 0x1fe464581cb03b6 0x8761e78996841f 0xa8c1fb8b0d0996)) (q (w 0x253a115c7f90f52 0x63607e8109031a 0x12643ad84eb0331 0x8f63fc8c8b0d72) (w 0x98e009846f0361 0x4c13fc70b12f5 0x3c462289708503 0x23ca141c3b9091a)))) (q (q (q (w 0x1a4414180ff01ee 0x1ed40d78b390bfa 0x201c26a87850f0e 0xcdc1fb81990546) (w 0x132c11e8b0d0696 0x322c3fc86ef0d72 0x6e406c423d8f52 0x24244b782150636)) (q (w 0x211c1ad88610b52 0x36637786ad042e 0x3640d0c1a112b1 0x4c645823d04c6) (w 0x25dc0f381b10346 0x2d5a06cc0250502 0x5540c3817d0b1e 0xd7c12780230052))) (q (q (w 0x75c074837506f6 0x1a445840238772 0x4c1fb88cf0a4a 0xce474b415581b2) (w 0x2aa447e88de8347 0x193c39986928363 0x21140c341e78f52 0x11fa097c0c5025e)) (q (w 0x22b407684630266 0x404030882711b6 0xa2a076c2110212 0x2c1c46f85c705fa) (w 0x2a244ee80ed0272 0x26d2076c35113de 0x304433341338d7a 0x7540eb84a2842b)))))) (q (q (q (q (q (w 0x75419c8900847b 0x75c6dc423d847a 0x8f6645823c849f 0x242400983bd1239) (w 0x8f606c8013047a 0x86c3568b3f0115 0x1a425884728117 0x233c1fa841302aa)) (q (w 0x1b942c180d90026 0x31406c80130512 0x25dc11e821b06da 0x6c40f98c3c82ab) (w 0x19b41f6801b0b4e 0x305c1b681d702aa 0xecc06c89590436 0x9414086ad0026))) (q (q (w 0x4c6458977047a 0x75200dc909128e 0x6c6645815583e6 0x6e06c80130036) (w 0x3b20eac6bb041d 0xda435584dd025e 0x27bc0ae89d512de 0x305c041806911be)) (q (w 0xfcc467891d12b2 0x7cc645842707b2 0x25bc05e89728107 0x75440885f908d6) (w 0x4b44ac83c30966 0x10043f28415100e 0x1cc40f98c8b0ec2 0x2f60ed81cb0102)))) (q (q (q (w 0x137405e83b11239 0x1cc440385d50c2a 0x72c0ed84150102 0x20e6458083036a) (w 0x25ba05ec1f31895 0x17fc259859d16ba 0x1f1c3d68613011a 0x201c1a185d50f12)) (q (w 0xfcc3cf873112e2 0x72c0ed841f0102 0xf0c33180bd036a 0x20c144821b0d5a) (w 0x3340a44083825a 0x3640418012811b 0x94140801b12ee 0x251c06c80130362))) (q (q (w 0x5bc15e89228037 0x3dc0c540839222 0x129c0418901121a 0x10cc1734083880e) (w 0x4c2378908817b 0xedc48e40cd8036 0x4c0f1801a81db 0x5762dd81f4825f)) (q (w 0x3dc2e6844f0eb1 0x4c06c808e83ab 0x334012812f0502 0x9464581a0804b) (w 0x288a009c0130036 0x7a44b6401b87ca 0x265a047c013004b 0x4c4bb80cb03c2))))) (q (q (q (q (w 0x3666318958819b 0x1d52047c27f011d 0x1cda097c2e502ba 0x1e541a88259193a) (w 0x6861e7808e82bb 0x251a0f0c70b1291 0xc444241a18342 0x1a7c22080fb0266)) (q (w 0x1c7436b403192ee 0x9a42e38aa08267 0x4da0f1cf870202 0x59405a41f58166) (w 0x59641789ed10ba 0x81c10b80ed06f5 0x1edc7a88976841f 0x23a11ec013011e))) (q (q (w 0x3dc486426388ee 0x28449f426981d2 0x28613483b717c2 0x98c05080231219) (w 0x1a5213fc1a1047a 0xe4356890f0a1a 0x8c483820f1202 0x9a4050827f1a82)) (q (w 0x25dc04786ef0026 0x8e0d08263047a 0x68413183b71595 0xedc68889d88143) (w 0x98c050820f97c2 0x3dc4b840a18342 0xd6c18d427f8342 0x16a4367891d0d5a)))) (q (q (q (w 0x35044ac8c9f0b42 0x98c01180a104fe 0x68404786ef047a 0x682011c01312ee) (w 0x8c2fa408f91ae 0xeec01181268143 0x1a844bf41278342 0x25dc00985190d02)) (q (w 0x3c4762877e847b 0x49c11e89710ad6 0x1bbc01181a10776 0x2c2211ec9770142) (w 0x1bbc11e83cd07fe 0x77211ec0a112ee 0x1aac219866d040e 0x68428c868112fe))) (q (q (w 0x28400989770dde 0x3c476286d483bb 0xeec09381dd12e2 0x49e01181a10512) (w 0x7641ad85e70c5d 0x327c2ce85a30b56 0x1e543db86ef0046 0x25dc35680a10026)) (q (w 0x4c28c8681123e 0x13cc2b78127047a 0x6bc71541dd8046 0x18bc0a786051646) (w 0x7642e185bf0982 0x2cbc35c84f30ade 0x7744b880f10e5e 0x4c011823d0342))))))) (w 0x29f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17249050677),(3,60480052191273),(8,12013019161),(9,1867902),(11,97926090784102505085403161),(13,2576044302072030219539882782564356),(15,27204004159657835187290116),(17,15301615661),(18,125357211508860),(19,106115154387097),(21,15906611296),(23,93804457174806712280560352465517778096329295000495087106782470169),(24,4624921762186785987177026453053492),(25,2048763552401734609009089265737744),(27,267426484283631318524081045544),(28,69825498636343),(29,8191322758109136601190),(32,9445804952206466400352),(34,3837359656632313913361),(35,31435871668058053327265809),(37,7859218300091782922393),(38,31132976094337296203382825),(39,3570013604572102700090245280759833),(40,70126147015730145602445445),(41,70124486732194070666453036),(42,53332622934033),(43,57728051781671),(44,325348827401290810495617364372725725077607),(45,9445602264932319756332),(46,8449509606301105332326),(48,1787984580960362514),(50,39216871082308734133822465553533575212),(51,8818606645399897866284),(52,9731940396),(53,9463439404),(54,1153027619290873919),(55,959379431310393388),(56,10604380207),(57,38387896309796545851760660),(58,905323042246434860),(59,144296340892041806108411976518814000201753),(60,22472996447122302964751706318524994684690597904460),(65,7121258410166882467864),(66,572010485164466207),(67,325349159708378895057096490936897555447904),(68,257510872681758054504749842456),(69,3800484172986658922520),(70,20771378191898562021905841591289061397),(71,1026926829254737965),(72,2576168112700570601904410454491208),(73,31435650392684366317953041),(74,1573044),(75,105),(76,16980123692),(77,172883050618400210696231758981557062541336),(78,9445602261084499066976),(79,42540123653067608339101475412367958113),(80,15301836845),(81,5192841608071352540625764948377644),(82,77380034168492422027870305),(83,8412706206639713361964),(85,4320601426118051862668164353859625),(86,14757800630218742456341),(87,2576170580117393482937732199366681),(88,8449514115398290841644),(90,382836206641291283),(91,990909029164474515),(92,968382783817932895),(93,7416419872882415575084),(94,37782769240641387679522857),(96,2576168112700238533472990693408784),(100,4612140928723895820313),(101,3726679198787327926308),(102,41875306734510420502624272806752722980),(103,7859137233649222754348),(105,475420057846627844644841979957),(106,544757999263849746767484346469),(107,135805055344684),(108,106114214264886),(109,7969862739584237944928),(110,1031423831812808851),(114,1031441424804110380),(115,990879889220476972),(118,106115288703016),(124,9445872513895243284520),(125,7933005268139209949286),(127,990908476992716841),(129,1153047412648255532),(130,1044961021121700019),(131,7933059328928937877606),(133,633883637278885653120712876073),(134,139104127500332),(135,864784047455862836),(136,261367433710718404570783054137849710903340),(137,609134811717857617114618585235),(140,58337423088455539783352423),(141,16912908333),(143,1058471820808724524),(146,8449514115399230496870),(147,1026926279499391021),(148,8781708634960684171366),(149,1153027620230397996),(151,532378599608919772154179666017),(152,32039670540120756280557591),(153,38387896264766051968630826),(154,46733808017427),(159,815244452293673092),(160,53332622581777),(161,139105000005852),(162,14228553793),(163,9224362949183414722711),(164,20771378191898562021905841591289061380),(165,92919000629292),(166,524942193922987873516152201313),(167,1026931228845219885),(168,574461911225524617121948041319),(169,9445602264933327036576),(170,1153027619827990572),(173,534854479650705150191821070483),(174,314468204079177131612887466000),(176,95043827631324189314992213101654453367310967136993284),(177,1067474621144481888),(178,2150158272886626253014637509550084),(179,106115154255998),(180,60480052568134),(183,869294244891926568),(184,99517748781100),(185,4575269961323594121260),(186,71939794175218854493814921),(187,70126146975197199670255779),(188,995364242830393397),(191,92367299018792),(193,16980123774),(194,1474625),(197,869294245227429932),(198,527423211899294896160545906711),(199,4686035998007800537112),(200,4686022498754461663263),(201,14228324417),(204,918840436520370278),(205,9445804940662265593952),(206,15906676780),(207,95042822793189855010916403784820647472677884415688720),(208,15302295597),(209,1153027618821578796),(210,4381532852985639442059772473827381),(211,119989208389033215431745559),(212,1153052361860161737),(214,7121258451955639648300),(216,106115221143596),(219,118210990497894),(221,1031441426146467993),(222,869278849111334965),(225,1572917),(227,4686022498755334086747),(230,4612127422323664265253),(231,65289927228429318027944084),(232,959372835649953836),(233,106113677910112),(234,959379432719556652),(239,9224480046622352777363),(240,139100301033524),(241,160630226811203699856467335209443054002195),(242,106113677860960),(243,1058473466921992294),(244,125352849408065),(245,29319919527906968059756568),(249,12953460780),(250,373816362935681043),(252,4990047234985534171455083749498965),(254,7416487432919978786868),(256,83571205996568),(257,125908377215072),(258,14832738400),(260,3800412115392084123673),(263,106115020169364),(265,16577650814),(266,267426484283599788376403886084),(270,1135017062092415021),(271,574459795051730762488013561893),(272,64382384263957957951291436),(275,454910295165779973),(276,7084238822330750910504),(277,623997344784568294957438640173),(278,76473782453572829648724012),(280,959382731254562860),(281,125905155678252),(283,99517145063468),(284,7933059328927998353510),(285,61026586763311),(289,99516876365868),(290,125906229436460),(291,125905155432492),(293,6641584561993418833965),(294,572010485097603104),(295,58336316063089099763261484),(296,4624835101245879880234078825381932),(297,1062977070777671843),(298,1139531116543770772),(300,3837170494450901999641),(302,3726625152843020312601),(305,15302393901),(307,8449509606851800801382),(308,99515802222616),(309,455617249048978456376050221100),(310,119688268305301606727295008),(311,1044961022799683789),(312,125905088069676),(313,117659959025761),(315,96218610196582),(316,1153027619828457516),(317,8449433042359063699500),(318,100616522457190),(322,968378385838825619),(326,68916889258320926084432020),(327,128657156366540),(328,68726255427661),(329,35893476348960192418011556118106882089),(332,5071211538747540371501252926021676),(334,64382384263956306938200108),(335,4685941425712683933737),(336,623988883042034066407734034456),(338,5963320608758734235036160794886178),(339,443777057987330707907093976387748037460002),(340,990910129817010329),(341,9224403479381037998243),(343,20771378191898562021905841590550831108),(344,3837386685926659637270),(347,8449424030210529992807),(349,117111478820960),(351,3579051185407789309969),(352,454916894383251476),(353,96218744381484),(356,972894629647876140),(358,810740302977589293),(359,7895891080516546781208),(360,7121204408758232064053),(362,8670771446647633502252),(364,1153060608197328998),(366,869299193029853337),(368,42540367076656659825509152104693678176),(372,1062946280492531756),(373,8707894643664815759462),(374,1062942981554798636),(375,1062946280089681964),(376,532533),(378,3837251554846148182041),(380,463924643527991334),(383,455616642962511951453515063364),(386,39549320097733549837842482221934747745),(387,68916889258322026468835528),(388,7121163857117447626796),(389,100067035119783),(390,117110270763177),(392,1062960025931423840),(393,609136625364764877852272533606),(395,725126272807804936),(397,170158797841024168218033461174358935584793),(401,633897541549340921010334974048),(404,990902431893364832),(407,106114751782956),(408,8560320698775345209508),(409,9445602259984450789472),(410,129204898570342),(412,106114751733804),(414,11879653420),(415,125906228920364),(416,9445804950009323208909),(418,1026937826451857504),(422,1153052361860161638),(425,9335160512713541959782),(426,905329639316308121),(429,481942341511651369),(447,118479416344732413582884956),(448,423386197419933721),(449,64382384259452708452499500),(450,17181941856),(458,869294245160362080),(459,328785315336847385),(460,869295894964732000),(461,119990499773709465162162201),(462,563009882509910036),(463,64684320575430343671947337),(464,8449568162992670687328),(465,2072672),(466,55617340003330369727438868),(479,1108014716318695526),(480,16913006637),(482,16913006772),(484,139104999874604),(489,16980484140),(491,633896634854998738484703133844),(500,262470491963635311653289312286),(505,106115691372670),(506,106115691307134),(509,12080619565),(511,8412580081103282741285),(512,15906480172),(513,2393581855892524174303117382500368),(514,860287596064129151),(518,15906725932),(523,77682560577619534917451926),(524,4501537032622934777875),(535,9335025395926681534596),(538,574473094970082794893888233608),(540,547234787291456600406026403937),(544,1026930678283706420),(548,8412674663848725970988),(553,131400095686697),(556,14966546578),(560,125906229420180),(562,7859182270745812500520),(564,13423403111),(569,8707917141872414392364),(570,314474553264258583274464051272),(571,12885925933),(572,869296443176157224),(576,414379000178581529),(578,1139523417479086124),(579,1031448573777617060),(581,7342335623273948921894),(583,1044961021927252169),(584,490932494578032665),(586,7121298996997743968300),(596,554003234286264358),(604,869287645271605344),(606,116561655931021),(607,7969961829223414095968),(610,7121258456904314716204),(611,69218419556781605782618156),(613,8781555508725532311654),(616,71637267518375069864337608),(617,16980599013),(619,7895963138110584709160),(620,140754468774089),(621,119311307448416),(625,572022031244861531),(628,1031440325292490898),(630,14027432032),(631,1044943977483362406),(632,8560158544446459281452),(633,14027399264),(635,106115154485344),(636,14026940512),(637,139093858492461),(642,1031425481080111148),(643,125905424130092),(645,32039855021076693861892114),(650,99516742271020),(653,11879563308),(654,7416415375880193605790),(656,9445804932963335544934),(661,16845996158),(664,77379333097628834548940896),(671,990910679572824196),(672,972894630654976093),(673,7121298989300558536748),(678,71335183677961896250147016),(681,68726658211932),(683,4990024949650259334720143267717217),(684,4686035998007800537113),(686,119311441764448),(689,119311441666144),(690,119311441272928),(692,141304224292960),(693,119311307055200),(696,125907236061286),(697,972894627768803397),(698,120960709206169),(699,977398780306587745),(700,977397680794959969),(703,71637488919836350890975380),(704,8707894637618642337836),(706,1058473469204021350),(707,3800358068347996520473),(709,64383048409776860913705068),(712,1108009768114151602),(715,1108009767845380251),(719,53332421550148),(726,3911142140323983687756),(727,307038147393944822735339405316),(730,6494037630451750895660),(731,14832853088),(734,1004359347591594057),(736,1031441426414854188),(737,14832803936),(738,1058471818325942316),(739,436889297707253777),(740,9445858986051112845408),(745,9298154428528259072097),(749,15906586668),(757,7121267464099273580564),(760,122610244640864),(761,122609975935072),(762,1015904),(764,122610245099646),(768,1004422574275289185),(769,1004420375252033633),(771,1157563655585259617),(772,15053106181177403474010),(775,172883715272957970601425144729415633281040),(776,1031442526463664276),(780,122610379268192),(781,141302211256416),(784,1062975421309165769),(786,968384431072108646),(789,869299193969451110),(792,9445732885817342558304),(793,9445732885816805687392),(795,9445723876418527690848),(800,1031423832416747564),(803,125905423613996),(804,15369789542),(809,905329640255725612),(813,3136275284443231682585),(815,1062975417483559014),(827,8707894634869057962028),(832,125358553686081),(834,69218862391235961693569126),(835,138551350435885),(836,1031414485225668652),(840,9076870068534930620518),(841,9076870068534930358374),(842,4320673225129247021761557875695652),(843,9076843043636752203878),(844,125907034874009),(845,9076870065234516426854),(849,495452590638030889),(857,15638241382),(858,128108474212454),(859,128108473950310),(860,15638012006),(861,15637749862),(867,633896635150124120166683238568),(871,572010482681241625),(872,4353931536691911606319),(873,125907236102188),(877,990910129816895584),(879,12215287927),(881,619041959436878880845826687143),(884,481942341511651364),(888,1139548159443943468),(889,563017029335490605),(893,139103992889446),(895,77380587570733809074995220),(897,140754468823084),(899,8818606645949653876780),(901,2072769),(902,9445804952204318916652),(903,1031441426145919020),(904,32039855012065095822385156),(905,139102516682796),(907,869294244153688108),(913,58337681351871520808796200),(914,824258248953348140),(915,16040943718),(916,16040943742),(917,15906676954),(918,141300197212256),(920,16040452222),(921,131407411134566),(922,414377898519330841),(924,1076488965479981159),(927,8707894651364685422636),(928,105561438552128),(929,9445795929614049419308),(930,4686036009554215968823),(931,77380034168475377247715372),(933,1153027619761234080),(937,31133566484728744641896473),(938,999917329072070758),(939,9445804952206936621100),(940,8117526766917120065580),(947,70126146975196649444515973),(948,64987621946024666032447634),(949,55617339782617703767531593),(950,3837386676579804274711),(951,9445602257235738828896),(969,1134976933005475934),(977,118479416232112183509786649),(978,815235655126220844),(979,486445941273698309),(980,16576921702),(981,6752323575426029756460),(982,16846250110),(983,16577650790),(984,16577388646),(995,16846119038),(997,1135045110511911039),(1004,1153050712592744550),(1005,14610042008051426533401),(1011,101167217803426),(1013,8052418699641302172941567645597700),(1019,7121006215187571056684),(1020,16040050790),(1024,9445859000902036996222),(1027,1153052361390276734),(1028,66498779292607692693209185),(1031,3984951630217771130905),(1034,60452489573185616528187437),(1035,77380587570742607315804180),(1036,118211795427421),(1038,7932969247040450404496),(1040,109959485063240),(1041,572025879535558743),(1043,216056316706820),(1044,954832948380401761),(1045,218255339962372),(1046,220454363217924),(1047,220459195646028),(1048,9298122883533953269857),(1049,8117526766917120237716),(1050,16911867949),(1051,1031414483010764853),(1052,17248010336),(1055,3350793),(1056,328789163828871193),(1060,220455168622608),(1061,6789163011583706447916),(1064,8560190076241860485289),(1067,572025880072536126),(1068,11275149413),(1069,3350807),(1071,572013784169455703),(1072,68726725288027),(1073,69827176546398),(1075,3318049),(1077,3252517),(1078,3285285),(1079,436899745752399889),(1082,31133566426178101195382809),(1084,3350823),(1085,100064081748055),(1086,1044961020786016300),(1087,16980287681),(1089,269902968419188923580549472274),(1091,262472608174210030351983910937),(1092,147019264542846490786566762667680261849128),(1093,15052948535398095282194),(1094,9224403476630446973030),(1096,3219773),(1100,3350845),(1102,120411020501140),(1103,990879888885030956),(1104,423386199433338905),(1105,25390246441303525124358148),(1106,7896026217644439642164),(1107,3252549),(1108,3285317),(1109,178672921362436),(1111,3252551),(1114,12885925941),(1115,7896161326732772384852),(1116,217710416576588),(1120,9335183025764078002324),(1123,1053954471447281760),(1125,216061149134924),(1126,1071967225186164832),(1127,106115691053182),(1128,9297978760649094578279),(1131,106115020169312),(1135,34088551882774),(1137,990909029164671124),(1140,8707894644217054699668),(1146,218256615301124),(1160,99517144965164),(1174,1139536614101950566),(1205,4381456084685895986383111464607794),(1216,468429892825489444),(1226,50583239565331),(1230,572022030372397118),(1240,653663775507530689626870317060),(1241,314473646569893875051563532364),(1243,16980484314),(1254,16980459741),(1259,968374536876777616),(1266,1807988108998335512592),(1270,3911115109376611991556),(1271,454892702778204165),(1275,307039657481141533968456368132),(1279,486445391383207977),(1280,100064081485887),(1283,454914145604149284),(1286,125906229436562),(1287,463904850171019305),(1290,12953436321),(1291,100067035111527),(1293,3763523139640452431888),(1294,567040919897271695007047196794),(1298,109962437927015),(1301,125357748953229),(1308,9445795941159391469737),(1310,572010485164728352),(1311,99517815996548),(1312,12148170884),(1318,3911115109377417396240),(1323,7859114700806403817619),(1325,833258850064269364),(1328,97318120980524),(1333,534855083523274103454310801556),(1334,1031442525658071142),(1335,47834460618772),(1339,1031441426146426982),(1340,125906430894243),(1341,130307496837164),(1342,106114751733918),(1346,125906430894228),(1347,1062975417483550822),(1348,30240126828564),(1350,56631627382820),(1355,1071984266945257574),(1358,1062975419631042662),(1364,34088551882790),(1372,3837386685926861209608),(1374,8560118009301034098824),(1378,139103590449254),(1379,6752301057431114416230),(1380,16980598988),(1382,129757741351014),(1383,12349513875),(1385,572024229395619902),(1386,69218936178212807294337126),(1387,106115020243113),(1390,563003285440069652),(1392,12282388612),(1393,8781695138458540515430),(1401,69217792367483099657945190),(1403,71335072952453208495915140),(1406,140754468831325),(1411,30240126844950),(1412,59380540940324),(1414,12953460894),(1418,8449581680390569140357),(1419,129208187396292),(1421,828762947690086502),(1425,1108014716520284262),(1427,968391031162069145),(1428,8707894635969509474406),(1430,8560320698775009304709),(1433,9445723876418326364256),(1445,74357129233564152391721113),(1451,14631002263),(1453,9224389968582357172326),(1466,9261328500421825994916),(1467,328785314934104084),(1469,454914145604149268),(1473,3579096243393221804052),(1477,50583374045252),(1481,122609573044256),(1486,564565947767651419570452988041),(1488,10201243713),(1489,1126015367845797990),(1490,108312969625746),(1502,69219341839917901845012500),(1505,16624427273292065200537604),(1507,9076793500193768792262),(1510,314472437127551913360682901542),(1514,1153027620231053408),(1515,990910129817329812),(1517,139103590187110),(1521,1053968221517553861),(1525,121509256011858),(1528,572025880072405054),(1529,531478088451285062),(1531,905329640255856742),(1533,9445602264933326987424),(1535,1062975420436652134),(1539,67626139820100),(1541,129207985578148),(1542,4648867771588662247440),(1544,3726688208735562776580),(1547,12214247475),(1549,106115691372688),(1552,544517586435451098012144985773925164531730),(1553,1076465322825826422),(1555,9445777922363506688176),(1557,9076798002144061104275),(1559,572025879401341013),(1563,294030552683181666027296840680247660978214),(1565,106114550341728),(1567,21103969179243074555277377280701726750),(1569,69827377741886),(1570,563017030879158357),(1577,8781713156152967176329),(1578,463904850171043881),(1580,3837377653436489867269),(1587,3984965149813551734820),(1589,8052366703741283899272020667547652),(1592,1153060608667369690),(1605,17248559230),(1610,4095654622005155168302),(1614,247727119315181573),(1615,69827377856604),(1622,454892702174224403),(1623,17248559200),(1627,563009333223923732),(1632,572024229194113079),(1640,436871705521192977),(1641,38387305919409498479771664),(1642,3837377677628094578708),(1645,463926291654434857),(1647,38387305919409498815537198),(1667,53332421550100),(1678,292768063391211537),(1694,7084364968207005712532),(1695,101553347930352102320373776),(1696,106115154485396),(1703,12148031637),(1704,468400752277372933),(1708,17249050750),(1710,486445941138989091),(1711,3984965149811403989012),(1712,1765480877145907216),(1714,9445872497404179644460),(1725,38387453524891685003911241),(1729,3837377657284981891077),(1740,16913006645),(1753,38387305919409498479984711),(1759,12080128045),(1764,486447590608248900),(1765,4095654622005155168305),(1768,12080619585),(1775,1031430429688012948),(1776,990910679572963476),(1778,140754468798693),(1779,4685972947612547407904),(1781,436884902143983641),(1785,1026919682362613907),(1788,572010485164728400),(1803,990910679707459780),(1823,14295515285),(1827,117112149655684),(1829,990909030103941189),(1830,38387305887873854989656080),(1838,477900472245684997228256264279),(1869,1031430428882346029),(1870,1044961022799421484),(1874,12953329760),(1883,572024229798092847),(1888,128657693253836),(1889,15705284821),(1893,572025880072536158),(1898,3837359656632179630088),(1899,436900845800652817),(1901,999917328065290387),(1903,564567156693471053444235296900),(1911,117108861214852),(1913,70125113998062017867710609),(1914,1112518865903722660),(1917,3837377684774920298501),(1927,4685936917165052977193),(1928,463901001746030614),(1935,10256777044239291965461),(1937,828761847171793028),(1949,436871705521209361),(1950,572024230804963375),(1952,224854423273516),(1959,1004407728787923062),(1962,8449599694786998206597),(1969,3837377677625947004933),(1973,3837359656632314044433),(1977,76168968148188647481917488),(1978,391847256133115929),(1979,572025878663061566),(1987,531454995149824019),(1991,117110941868213),(1994,463904850170945558),(1996,100617461899412),(2003,1139536614974202025),(2009,12282405017),(2010,117110270763161),(2014,15717659148632994053505028),(2018,3726625153942532038681),(2020,1135035763789889620),(2025,108314177724565),(2031,1031445275377049801),(2046,819750800968704165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481207 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fc63380ab12e1 0xf341ff891f029e 0x684484812710b2 0x25dc05086ef0046) (w 0x23e011808f0157 0x2ac65783330341 0x23e484808f0046 0x1ab44ff835b187d)) (q (w 0x22845f8892507ce 0x18dc31985630baa 0x327c148859d0b46 0x235c15d895912e2) (w 0x1bbc0d084f71d4a 0x32bc04787b712ee 0x1e5401184f304c6 0x1b1a055c0a10026))) (q (q (w 0x13b40e98c3b161a 0x32bc26883071666 0x32449041278aba 0x2d40ca81648193) (w 0x3d8c1ad82151366 0x32410b86ad1aba 0x1edc40a85a30b56 0x327c27b89590f2a)) (q (w 0x98c46b89770dde 0x4c05080230342 0x16b2047c08f0156 0x1ba44c0871b038e) (w 0xc4c0fb869d0d36 0x81c0148b09001e 0x2dc3c5878106f2 0x119c515853911c6)))) (q (q (q (w 0x3dc0938181030e 0x327c2ce808f12e2 0x68427b8ea511ae 0x98c3db89770dde) (w 0x28400987950046 0x75c02540238156 0x1e846b08bf08053 0xa61de80288097)) (q (w 0x31c2047c81b0345 0x1c0c07c87c5021a 0x95c21a82b48143 0x1c6c0b4868b08b6) (w 0x17c36285670e8e 0x25fc4c183d30002 0x1e5434080231312 0x25dc34f863b0026))) (q (q (w 0x108c00080cc8157 0x17c3628151043e 0x8c530897712de 0x298405583bd06fa) (w 0x4c01c80230d02 0x26b407d89968157 0x34c1de870b1096 0xe434080230156)) (q (w 0x81c38340ab8026 0x18205ac7e3139a 0x2bc449863d0832 0x341c10883d502ca) (w 0x3443678a890582 0x1a043ca80ab1212 0x25dc00982270046 0x44bd40ab86a2))))) (q (q (q (q (w 0x1aac0118036815f 0x4d44fb403792ee 0x89c05584330196 0x4c340897706a2) (w 0x12a443140ab8046 0xae438d869f04ae 0xed42ee8747158e 0xf4c000805f0d8a)) (q (w 0x26244bf895b0452 0x2de00989770046 0x2dc013870b12d1 0x1d1c05a86fe816f) (w 0x24241e9800101a2 0x8c530898912fe 0x4c3de8172816b 0x2bc13c40c98046))) (q (q (w 0x2dc05a89590762 0x8c009868114c2 0x2bf45c540af8156 0x2d64c482290002) (w 0x1b9405a802712b1 0x2d64bb8433006e 0xf4c00080d1102d 0x8c4bb89891212)) (q (w 0x15442ea8862816f 0x11a444187b30e3a 0xb0406484fd135a 0x3f1453783a519aa) (w 0x4489803701a2 0x2dc4ac83b104f2 0x167c09a80b50af2 0x2bc23686ab0866)))) (q (q (q (w 0x1a040118a610156 0x282055c01312ee 0x24ac48f80231036 0x28600986810156) (w 0x2b2409f817b0fc1 0x8dc177848500d6 0x29844c4894907a6 0x29041b940ab8046)) (q (w 0x8dc1db84f10042 0x265c4aa86c50316 0x8601180ab0e16 0x23c4aa80e90315) (w 0x262047c023021e 0x18c26240af8046 0xbbc17481ff00d2 0x8dc3728d4f01e6))) (q (q (w 0x2bc4aa80370316 0x84236808f0156 0x247a010c02314c2 0x284010892b0132) (w 0x8600986810046 0xde5e385570aa1 0x1d0a010c02112e1 0x327c30b86e509ba)) (q (w 0x23e2d380130046 0x252452d82370221 0x169c0118977116a 0x358438d88568133) (w 0x6fc23a88cb0e8e 0x23c14886e50dce 0x1e544bb8023193e 0x1ce2047c5a70026)))))) (q (q (q (q (q (w 0x1b943a382e90dc2 0x1eac28e814d00fe 0x23c4ad8725075a 0x1f34303897712fe) (w 0x1a0453080991212 0x1fe01182370026 0x167c047cf410c11 0x252403f80a18866)) (q (w 0x298404c8909009e 0x25dc3408023123e 0x842d380130f6e 0x18ec245843480ff) (w 0x253c31285670062 0x2af412b8039001e 0xd5405d894500a6 0x25dc03a86c500be))) (q (q (w 0x8c0f980130f2a 0x5ba018c027077a 0x6f4011894b046e 0xe445e6846280a7) (w 0x22b41bf81ed1362 0x18244658fbd107e 0x106400c87790262 0x2e2c5bd85230b3e)) (q (w 0x1b9c37689450322 0x281c62282ff0cba 0xc402986ab0866 0x4b41de8027037a) (w 0x1edc3ca89770046 0x1fc01085a70026 0x13e02789088063 0x23a029c02303e6)))) (q (q (q (w 0x1e54011805f88ea 0x327c37382910f6e 0x14c4bb85a70026 0x1a04010807f0062) (w 0xc402980a10026 0x4c3db89770d02 0x8c03f80210b4e 0xa147a78eda8043)) (q (w 0x86010891c8063 0x1fb41c5405392e2 0x22e46d981a702d2 0x154c37684750122) (w 0x1e5431d877b193e 0xd4400987b712ee 0x4045c18eca80ff 0x84438888a30e3a))) (q (q (w 0x1f4c58482af0cca 0x1a7c03f85a10b52 0xd444f787950c76 0x25ca03fc01312ee) (w 0x3dd42ea86310aba 0x16c75283d917e2 0x1e5465780230b86 0x17d448480d90026)) (q (w 0x23c46b8946811f 0x1034393870c811f 0x32bc01181a28133 0x441c1408f811e) (w 0x2424011809512da 0x2861a28095811e 0x2840118075128d 0x247404781c3012a))))) (q (q (q (q (w 0x37847e98e1680eb 0xbcc47a87da811f 0x21041cb8b771df6 0x1ab410d87770046) (w 0x25dc10d836d12ee 0xd9c1e18398812b 0xa2401181f31d4a 0x1a460d40a180ea)) (q (w 0x32bc0628bd5030e 0x3a9403a896f012a 0x24242e1802303e6 0x112204ac2bb0142) (w 0x2544a380231d4a 0x170c1948344812b 0x7a43a04095812a 0x25b2050c0950026))) (q (q (w 0x2be0c280ab812a 0x1e4205ac0230592 0x18e425684af0f96 0x2a3433484570f62) (w 0x1d641038243085a 0x3dc11082311a7a 0xa242e187cd0046 0x1d405089770d5a)) (q (w 0x4c04a89090022 0x2bc05a84db0156 0x1d405380ae80eb 0x255203ac0230b86) (w 0x1c6c3ab40958746 0x2ae46b891c8143 0x4c057c68112d9 0x2ba05ac0ab00ea)))) (q (q (q (w 0x140c2d740af80ea 0x149c10882230a02 0x265c355843319aa 0xe8c37284c30622) (w 0x176c2f88404816f 0x23341888633062a 0x2dc407882109e6 0x109c00989770b3a)) (q (w 0x8040688ea50e96 0x8c65781f30ede 0x18dc2988c26816f 0x20842b184f30d8a) (w 0xe8c2408b7b135a 0x1dbc10080b701a2 0xe8c0f98caf1256 0x8c05a8977012a))) (q (q (w 0xc244a340959d4a 0x3a9401180b5016f 0x1d4340896d012a 0x9744b740958026) (w 0x1d8426e84f31212 0x2f541ec88570e36 0x3fc01581f3195e 0x3a94011879500ea)) (q (w 0x17d40098977012a 0x2540d68946812b 0x8c18480231d4a 0x4c05785f51d4a) (w 0x71203ac07512e2 0x219c2ec824d00aa 0x1a0444a8897105e 0x1d42d380130a32))))))) (q (q (q (q (q (q (w 0x1464340802307a2 0x64464f86ed0dce 0x1e544bb87b70b4e 0x6f409680750026) (w 0x1464010807480ab 0x1a0402a896c8043 0xdfa02ac0130a32 0x2f402f40958bb2)) (q (w 0x14643408023110e 0x327c37686e70f6e 0x25dc00987950d5a 0x242401080750b4e) (w 0x25b4385897b00aa 0x8600985190d02 0x15603a887b0025 0x263a02fc02112e1))) (q (q (w 0x25ca057c56d0ac2 0x2442ea896f0eaa 0xa4c37386ed0fa6 0x1ab41a887b7015e) (w 0x25dc009879500ea 0x7ac7b58cd28123 0x1b9c37687d308b6 0xa3401b83e707ca)) (q (w 0x14343d781a50526 0x24423689730ac2 0x3ac3db81d7080e 0x1d4356805f06a2) (w 0x20ba048c9770026 0x1bb444a8891012a 0x25dc64f855307a2 0x1edc03a87950046)))) (q (q (q (w 0x29c4a340958026 0x101c01180950b3a 0x1544ac805f0122 0x3dac42488948123) (w 0x21422d83d504b6 0xa342ce8037186e 0x1ebc0978955132e 0x74407585610a1a)) (q (w 0x2444d18969135a 0x8c203802103ae 0x1ab403a80130f2a 0x156484805512ee) (w 0x29aa042c05300e9 0x247409483bd04ee 0xa342dd84b30e4e 0x1d40098561025e))) (q (q (w 0x8c0eb80eb00de 0x1d401c808512e6 0x242402a89590026 0x8c134871680ab) (w 0x152042c021121a 0x230411640558e16 0x24607585cf0ada 0x95429c87870de1)) (q (w 0x3ac0c380911456 0x2462e7802303ae 0x5b458d8df30b69 0x61c0be85bb16ae) (w 0xfbc60d83f100d2 0x3ac6a081f30842 0x8c0eb83b3004e 0x15602a805f1212))))) (q (q (q (q (w 0x2be4bb808b12b1 0x101c05787a5128d 0x17c02a80eb0046 0x2674059850a815f) (w 0x24742a183d90716 0x167464f85530dda 0x4c01c81d70042 0x2d6011897700ea)) (q (w 0x39c76f80291239 0xd443bd84fd016a 0x3ac037879d0c76 0x1edc4bb802303ae) (w 0x2e740af40298026 0x11e44a785610a1a 0x1be07581d71232 0x150c2b083d912d5))) (q (q (w 0xd4449589ad077a 0x256401c806f0052 0x75c07580af0106 0x1e74011802100ea) (w 0x242402a805f0026 0x253404580528053 0x84048895f010a 0x1544bb802900ea)) (q (w 0x14c389890c80a7 0xa601180210052 0x5b4004800d04a1 0x1a40c3817d0b76) (w 0x10841f78c1b07e2 0x17c0758d4103e6 0x8c0eb83b3004e 0x1992004c9090052)))) (q (q (q (w 0x844bb8c111146 0x4e40df801a801b 0x6e080813711be 0x3603a8013001a) (w 0x852014c82d1841 0x24c2d085a90fa6 0x32b44ac8c9d02ba 0x25dc03a86ad0436)) (q (w 0x286a029c0130012 0x3b540e581db00e2 0x25bc024802f08fa 0x16743ac8bd7085a) (w 0x251c4b981f3012a 0x1b3c01c86ad0046 0x14c009897700ea 0x251a017c4070012))) (q (q (w 0xbe029802f01ee 0x8342d085a913d9 0x3e1c1cb871d012a 0x97c351875318b2) (w 0x1ab42038039005e 0x1e54004897700ea 0xbe4ac80530026 0x237a006c2110019)) (q (w 0x40446581370f46 0x1bb40b08475018e 0x1e540118c9f0aa6 0x1d41a889ef0f6e) (w 0x522029c9770026 0x16a43e982af001a 0x27bc36780530b42 0xd44009897700ea)))))) (q (q (q (q (q (w 0x78c1f288de801b 0x1d400980050202 0x154c376816080a7 0x1d43db8023193e) (w 0xa202ac9770026 0x524608821100c2 0x1542d085a90fa6 0x1e54010800d00a6)) (q (w 0xd444f786cf0072 0x364bb801300ea 0x15433080c71511 0x4c1a889ef193e) (w 0x22a421e402992ee 0x30443f5866b1842 0x1e540108a89018e 0x1d41a889ef0072))) (q (q (w 0x7a029c9770026 0xdac32c877b0036 0x1e5401080530422 0x27bc36780390f6e) (w 0x1aac009807506a2 0x16842d487d312ee 0x3603a800d0052 0x14242e382651499)) (q (w 0x15437681011f0e 0x27bc3678c9f0aa6 0x18ec3bd802100fe 0x1edc4bb879500ea) (w 0x218a00dc3510026 0x9943058a4d0e3a 0x4047c381370b8e 0x2c241578211003e)))) (q (q (q (w 0x6c2d085a90fa6 0x18ec34f807f0ef6 0x1b3c1a889ef001a 0x1e544bb80210072) (w 0x3600980750f6e 0x6e004840712b2 0x3724333801d0879 0x2254453882f0c7a)) (q (w 0x7601089771126 0x21246b0871f10ad 0x22bc4178463008a 0x224c44a8891003a) (w 0xe43ca802307a2 0x7600980750d9e 0x5400cc0190279 0x16a43e9801c8053))) (q (q (w 0x7603a80950b42 0x140f7888b0ef5 0x8c21e866b044a 0x4c3ca89770042) (w 0x6fc305804a80a7 0x19aa025c0750026 0x14c02580170052 0x229c435882f0c7a)) (q (w 0x224c44a88911132 0x1edc010802307a2 0x16842d480130072 0x743558075012a) (w 0x2b409b402992ee 0x62c48e4053834e 0x6344a54061928e 0x18406280f7026e))))) (q (q (q (q (w 0xa437389b30c16 0x16842d4801d0d56 0x1edc3ca8023012a 0x6c009807512ee) (w 0x762038009005e 0x1db454680150275 0xe4010845f002e 0x25dc34f801300ea)) (q (w 0xfc00c8a8c802b 0xd644158015086e 0x12c029877b06ae 0x22e446588a7115e) (w 0x1edc3ca8021105e 0x25dc31d80130072 0x5603a85a90b42 0x8941e8886d1129))) (q (q (w 0x2c243d3868b03e2 0x8c373871d0266 0x18ec00987b70f2a 0x25200bc9770d3e) (w 0x101c00e8017002a 0x2564004802f0036 0x125200bc05f12f6 0x267430983d9036a)) (q (w 0x1d401180130bb2 0x8c23289468033 0x31444f401b802e 0x18ac2f58c1b0836) (w 0x7601183b104f2 0x177430581f5003d 0x7e03a80130042 0x247400e83351d85)))) (q (q (q (w 0xfa200ec009002e 0x218c5f88f3d0e3a 0x8440e68073003e 0x1f4c58487a7055e) (w 0x1a7c3db85a10b52 0x4c03a863b0f2a 0x3bec153401f92ee 0x9aa001c63b0006)) (q (w 0x156c01a806b0246 0x81c22d813905de 0x1dec1b682a50166 0x23d40548005018e) (w 0x1ecc2ea800300aa 0x21e4457837f0a1a 0x182445c88cb12e6 0x7cc1d880191cba))) (q (q (w 0x8c31d87950d3e 0x1f5437686e50aa6 0x1edc203837d003e 0x25dc00980750012) (w 0x5c00d801d123a 0x253c3aa894a8007 0x667c78946800b 0x16843e9808d1abd)) (q (w 0x25dc35680750436 0x360c1798c588037 0x15437680c1149a 0x1f542a981910126) (w 0x6410d8cad0036 0xdf420380030d5a 0x1d43ca8977002e 0x25c400987b70012)))))))) (q (q (q (q (q (q (q (w 0x3c7c66840038042 0x1824526885b1e76 0x1f5437681910aa6 0x4c3ca80750f6e) (w 0xc4bd400992ee 0x28ac03340038e16 0x3dc118883307ae 0x208c76585d5000a)) (q (w 0x26419e870d0e36 0x844b880750046 0x26476180130f2a 0x247401089710046) (w 0x344ad40178dca 0x39344ad400d85e2 0x22bc23180450c1e 0x208c43184e31172))) (q (q (w 0x8c386871b10ae 0x4c3db80750f2a 0x5c48e89770d56 0x25dc37386ed001a) (w 0x262200bc6e50006 0x251200dc01303d2 0x244438d89490e8a 0x1e54011891d0e1a)) (q (w 0x6c00980750c0e 0x5c4848d990006 0x4c03a86070dca 0x256a00bc0030036) (w 0x76001800d0052 0x3400e80110539 0x844b88023025a 0x7600b80030036)))) (q (q (q (w 0x215c44482f70821 0x1504660842d0c16 0x110464f85a10b52 0xe44a785610472) (w 0x24444a4894507be 0x844b88023123a 0x1edc03a879512ee 0x7e00980030036)) (q (w 0x242400f88b50035 0x5e00b8003003a 0xbec1ac8d5118d5 0x325445c86d104b6) (w 0xf7c42b899d1b96 0x4c3ca80750d5a 0x25644bb86ed0dce 0xc00b896d0036))) (q (q (w 0x17540198004803b 0xf7c01c8cc11a3a 0x4b40088221128a 0x1d401089710046) (w 0x7e4bb80030026 0xc7c193842d033d 0x158400284110a82 0x253c2ea85e10c16)) (q (w 0xf7c01c88571886 0x7c48480a7128a 0x35741e588610b3a 0x1ab44b6801d193e) (w 0x844b88023002e 0x1edc03a879512ee 0x1600980030036 0x279200bc00312d9))))) (q (q (q (q (w 0x543678f7310de 0x44110894507be 0x4b400680171d6e 0x1d401089710046) (w 0x1b9c00280130f6e 0x764bb80030036 0x3adc66987d310dd 0x24444a283df1886)) (q (w 0x1d4011891d002e 0x1bb437380050f6e 0x74484801b12ee 0xc0e180130006) (w 0xe443a8752803b 0x4b40088221128a 0x1d417889710046 0xc4bb80210026))) (q (q (w 0x334c0238db2803f 0x25dc1ef8cdb1e1e 0xa6009829f00ea 0x1bb400e896d12b2) (w 0x1a7c001801b0dce 0x35200ec977000a 0x252407b8c9f0b3a 0x6c009802112e2)) (q (w 0xbe4bb869f0006 0xf7c00a871d10ad 0x4464f8221128a 0x844b88023025a) (w 0xc00d80130f2a 0x56002801d005e 0x54484814b1239 0x15842b940158046)))) (q (q (q (w 0x256c01c89830cca 0x341e58c9f1212 0x4c0108971002a 0x18ec001801b00ea) (w 0x744bb80050d3e 0x1a8c38e8028801b 0x16a448480a7128a 0x327c00f83cb0b3a)) (q (w 0x1a7c00e800d12da 0x8c4bb801b000a 0x4c010800312e2 0x1e24110400580ea) (w 0xf4c4a487e1014e 0x173c0f48d650002 0x8c00980050f9a 0x16010800312e2))) (q (q (w 0x8c4a387251239 0x33c4a3400d800a 0xc7c6f54015923a 0x184c2ec800907c2) (w 0x1d40e087d3147a 0x15845a540098026 0x310c4a785d50a1a 0x4c3db807515a6)) (q (w 0x1d451e8012803b 0x158408e8078803f 0x74205801f129e 0x244848fb50fa6) (w 0x844b887b1001a 0x141be80750f2a 0x1bb437380130f6e 0x5c001801b12ee)))))) (q (q (q (q (q (w 0x24643a1894a801b 0x74186891c803b 0x184c30b84dd19be 0x24240e08eb70fa6) (w 0x1401089710046 0x4c3db80750c0e 0x3400b86e70dca 0x54001801b12ee)) (q (w 0x1401089710046 0x3ac7cc8dd0801b 0x5c00680091212 0x141be802112e2) (w 0x5a004c0030036 0x251a004c00905e2 0x844b8891d061a 0x81c34a400d800a))) (q (q (w 0x251c07b823106f2 0x2424008800d0d5a 0x25dc01089710046 0x24001801b0026) (w 0x3ed44a34009802e 0x240108971000a 0x141e58016800b 0x92002c0030036)) (q (w 0xc00980050f9a 0x56c58d87688007 0xecc2b08107023a 0x195c0014005804e) (w 0xc07b8dde8013 0x4e48e8947001b 0x3ff423385f90661 0x200403e834b0a42)))) (q (q (q (w 0x66429586930d22 0x9bc3d487f91916 0x5600186490d66 0x6740f980870eb9) (w 0xc1018caf0d66 0x1b94247858a802f 0xc2238bff0d6a 0x7619f80028037)) (q (w 0x12cc23e85bb1c95 0x95c2c2869708b6 0x25bc358804905ea 0x9bc07b850d0f5e) (w 0x7e00186b30c92 0xbd425982570b09 0x15dc4c7889d0d62 0x1924359826f003e))) (q (q (w 0x7400180f7025a 0x5407b80390036 0x3a00dc28912b2 0x9140728641143a) (w 0x7e00187b708c2 0x47c7aa81d51d81 0x19040728461001e 0x2f8a010c00301ee)) (q (w 0xde429c8ba502d6 0x161434b87830f02 0x25bc35882f504ae 0x60423086490d66) (w 0x170c36d84671d4a 0xc07b83a1003e 0x251c00d8289002a 0x3dc69e40138026))))) (q (q (q (q (w 0x7200dc003048a 0x4c00fc94708ee 0x1c3c001401392f6 0x9632380028047) (w 0x29f408b827715e5 0x75c0e7815914d6 0xc2b083bd01d6 0xbe25c80148053)) (q (w 0x9c413783050d25 0x1924359819d0ff2 0xa019c0030f52 0x4c48480358d32) (w 0x2a140014013928e 0x37451f8376807f 0x1adc59683bb047e 0x11e00180f10c92))) (q (q (w 0x1a12009c013003d 0x25ea00fc00301e2 0xec413340138026 0x12ca025c003024a) (w 0x37c08a8a570b2e 0x1cfc5948ae11646 0x9bc387819d08ce 0xc3d886490d66)) (q (w 0x1802002c00500a7 0x2c5c2bf40558356 0x1acc2238bff0ada 0x1b0c001405f8006) (w 0x19e223800280c3 0xa035c4450005 0x1c14001406f847e 0x1ce360800280e3)))) (q (q (q (w 0xa03ac19d0005 0x192c00140799d3a 0x1fe326800280fb 0xa041c67d0005) (w 0x19d400140858cf6 0x22e3398002810f 0xa046c4510005 0x113400140918ce2)) (q (w 0x256004843e8127 0xa04cc44b0005 0x8d400140a78d7e 0x2be1248002815b) (w 0xa059c2410005 0x19e400140b5845e 0x2f626380028177 0xa060c5050005))) (q (q (w 0x2cb400140c796ea 0x32e43e80028193 0xa066cde50005 0x3a6c00140cf958a) (w 0x3567d3800281a7 0xa06cc7670005 0x2ef400140e594f2 0x3ce77a800281e3)) (q (w 0xa07cc5c10005 0x1cac00140fb8b8a 0x41e57b80028203 0xa086ca7b0005) (w 0x2f8c001410f9fbe 0x45658a80028223 0xa08fc92d0005 0x1a24001412391d2))))))) (q (q (q (q (q (q (w 0x49e1298002824b 0xa094ca0d0005 0x1b4c001412f8a9a 0x4ce0d480028263) (w 0xa028c0510005 0x2ca400141038206 0x4de5668002826b 0xa09cc6b30005)) (q (w 0x29b4001413b82ee 0x4fe56a8002827b 0xa0a4ca770005 0x2a1c001414b953a) (w 0x53e3248002829b 0xa0a8c65f0005 0x1364001415b97b6 0x586243800282bf))) (q (q (w 0xa0b4c6210005 0x1604001416b962e 0x37606e800282db 0xa0b7c7d90005) (w 0xbac00141738662 0x50e0a1800282ef 0xa0bdc2b70005 0x134c00141818682)) (q (w 0x62e5ff8002830f 0xa0c6c3530005 0x13a400141958ae2 0x67e2bf8002833b) (w 0xa0d0c2330005 0x1cfc00141a5869a 0x35e06b8002834f 0xa0d4c6770005)))) (q (q (q (w 0x190400141ab848a 0x2c60588002835b 0xa0d7c5070005 0x19400141bd848e) (w 0x70613d800280cb 0xa0e2c6110005 0x118400141bb8376 0x72e1388002838f)) (q (w 0xa0e6cc0b0005 0x17400141cf9472 0x7461df800280bb 0xa0e9cf550005) (w 0x9bc00141d58556 0x76e41b800283b3 0x1da0eec2990005 0x223400140098012))) (q (q (w 0x416082800280ef 0x4a001c2d90005 0xf0400e40138032 0x4e4a380130033) (w 0x24744b78f6b02b9 0x116c4ac8909012e 0x9400b80230626 0x22c5d280a906ce)) (q (w 0x68409c814f00ea 0x1ebc13940a98396 0xd9c01280170152 0xf3c00940a98026) (w 0x2a64bd80a903c7 0x55c300807b00c9 0x1ebc08b8c2b113a 0x75c4b980df0ac2))))) (q (q (q (q (w 0x68400b800f0072 0x1d40e58025034e 0xf3c1b3814f0046 0x196054801312b2) (w 0x43a00bc025002d 0x1944bd407b8872 0x4a032c0130386 0x1b8c0f340a983b6)) (q (w 0x22c08887ad0e66 0x37e0d7814f0bb6 0x2a41e781af0029 0x4c0e1801300ca) (w 0x37c29585c88153 0x53c09c81d91072 0x2a63e680a881bf 0xf2206fc0df0395))) (q (q (w 0x56c032410f830e 0x70e167890682af 0x253c5ad801103c1 0x13ec037814f030e) (w 0x25120edc5190072 0x1bc28c81db09f6 0x19408781571212 0x7865d280ce83b7)) (q (w 0x253a0f3c2cd03f6 0x53c0f38b5b09f6 0x256401c81870a32 0x1940ed8157021e) (w 0x1ebc0ef81e083b7 0x7860568187029e 0x2b40f08577085d 0x55c0ed811f015e)))) (q (q (q (w 0x2b603283a300ca 0x8aa086c10d0315 0xbc44c481010f8e 0x436236818b021a) (w 0x1a4408085f908cd 0x69429580a51002 0x53c64587f90272 0x2b408681578f52)) (q (w 0x2a400982f11312 0x4c1788989005e 0xa017c0ad0152 0x43608f80a99ab2) (w 0x8a017c0ad005e 0x95c20b40ad906a 0x2474090896f072e 0x22c10381a1174a))) (q (q (w 0x12c3d881390396 0x12e0a781a715c2 0x2e94088c1130221 0x29404581a10e4e) (w 0x53c09c81d90396 0x44c40440a58f62 0x44e00785bb01c6 0x4c056804b0149)) (q (w 0x38c44e404b805e 0x76459181350966 0x119c3d8814f0272 0x2b4017804b0aee) (w 0x3d4404404b8026 0x1d402540ad811a 0x3b6c02a80c28097 0xd9428681130242)))))) (q (q (q (q (q (w 0x4c41a804a80ab 0x242400982f112da 0x25b41b380168097 0x5e00982f10096) (w 0x62c045811108cd 0x5a025c7b1029e 0x63200bc013106a 0x1ec4723800f06ca)) (q (w 0x38e0a783d3034e 0x68416a828f1745 0x38c07c836304fa 0x4a40ad40e3830e) (w 0x3d60c380770a22 0x1c2c07a8dbf1291 0xbe00b802f01c6 0xbc178870b12d9))) (q (q (w 0x1940028017802e 0x4dc1668134800b 0x4c1e78004805f 0x8c052400592f6) (w 0x181c00b805300ea 0x1d92002c00500ca 0x146c154861b0c32 0x143425f81a10aaa)) (q (w 0x14c03a81cb023a 0x5c2b587b10272 0x172002c065000a 0x742029c0170376) (w 0x5cc259824b04fa 0x155408a8ae10b22 0x1ec400b811d0a1a 0x4e40a781d900a6)))) (q (q (q (w 0x140f1897a80bb 0x940118032800b 0x8e00280df000a 0x1a440dd802908cd) (w 0x53c3fc8139002a 0x5600287a9002e 0x8c00a86870025 0x8e016824a802b)) (q (w 0x69c0ee804b001d 0x72c54b86910a56 0x1fe409c81d900ea 0x5400287a9029e) (w 0x5c2b0805c804b 0x524011805e8053 0x2a5c348802908ce 0x5c0a787f90272))) (q (q (w 0x4c1b380530f52 0x160028015004a 0x12001c0010005 0x135c48d4013821e) (w 0x8e08f8004802b 0x158403d8003128d 0x28fa012c005002e 0x2d6c08a802503be)) (q (w 0x53c2b087af0a1a 0x960028187002e 0x1445280230005 0xc2c2c24003804a) (w 0x61c3f040258df6 0x16e401284b28053 0x1c409c81d90052 0x11c00f8005029e))))) (q (q (q (q (w 0x141d18003002e 0x7e07781d28007 0xe001810d0009 0x6341b2801f001d) (w 0x5c28785b91746 0x2d6a00fc7b1030e 0x5c0a78561011e 0x119c4db802e802f)) (q (w 0x14c0098187002e 0x8c0028003003e 0x12009c0050b9e 0xe001801301ea) (w 0x52a002c1af02a1 0x53c35c81b70626 0x4e409740138f5e 0x53c00fc013002f))) (q (q (w 0x160028003095a 0x305c1b680d112e1 0x8e001814b040e 0x8c001814f002d) (w 0x12b400281c3114a 0xc2c0f982e8802f 0x1ae40db813d0626 0x12f41774023829e)) (q (w 0xb2a014c0cb004b 0xbbc176800b065e 0x12c425684bd08aa 0x17ec0a38554805b) (w 0x53c0168084805f 0x17543c9402d8006 0x2b8c05f871b0b36 0x53409780b3001e)))) (q (q (q (w 0x12b400186bb02a2 0x1ebc0a785130f22 0xc256814f003e 0x2c1c4b440338f2a) (w 0xec12b80fd079e 0x53c35d812f027a 0x164c4a3801f0006 0x12b40a785130066)) (q (w 0x20c200fc0170006 0x5c00f88a5079e 0x255200fc075002f 0x20d4019c94d185e) (w 0xc00b86e5003e 0x7e0bc8970802f 0x7c4d184811359 0x101c00281c3114a))) (q (q (w 0x46c00b859d0006 0x81c2168194800b 0x244c06887350a52 0x1b940198c9f1346) (w 0xc00b859d000a 0x5e1848970800b 0x251c001897b03ae 0x1608d8005003f)) (q (w 0x6bc19c80250351 0x1b8425940338006 0xce40d482e900d6 0x1ae45718023035e) (w 0x8e3d78005029e 0x256448e82bf02b9 0x169c4ca80971212 0xcc4a3897b12e2))))))))) (q (q (q (q (q (q (q (w 0x142ed80030046 0x2532002c273003e 0x9841c4401f879e 0x29340b28d6106ae) (w 0x46c00240239196 0x12bc2e980fe800b 0xcbc165802d01da 0xbb401f8515083a)) (q (w 0x3c40bb80c505de 0xc0a7816d0356 0x12b425787ca805b 0x2e9409f845503be) (w 0x49c045806f015e 0xc0a78139026e 0x54201dc7af000a 0xc414403f80de))) (q (q (w 0xee4bd803b0dca 0xa54021803d0045 0x258423a831b00ae 0xb6c16b86eb0922) (w 0x70c01685590de6 0x543ca87b70322 0x169c64f86e5007e 0x5600188b71062)) (q (w 0x54096818f12e5 0xc01d88b71062 0xf0403c4005800a 0x140a783c50272) (w 0x33200ac70b000b 0x5144a481390002 0xc00a80050003 0x8e0a780d4802b)))) (q (q (q (w 0x50c2678013025d 0x53c06780710272 0x25cc009c1870006 0xe400280150046) (w 0x16745c58960805b 0x1c421687e10026 0x54011802d019e 0xc002818712e2)) (q (w 0x4e0018970800b 0x132c099834b0331 0x20a00ac7f91916 0x364007402380d6) (w 0x2b5c10780e506c2 0x301c622402d876e 0x21c21686e50b4e 0x3fc48e403b8176))) (q (q (w 0xfe00a8156807b 0x5144b64047800a 0x7402380030097 0x14c02383c080a7) (w 0x35640af80a8808f 0xb82002c047000a 0x1ea40a787f91072 0x20e40c0852a808f)) (q (w 0x11e023814f0ff2 0x13cc0f980750ec9 0x308c3ae4053995e 0x32bc0f98075084e) (w 0x1b7c4d187b70272 0x15e0028ea50006 0x251c02b87f712f5 0xf144a38835000a))))) (q (q (q (q (w 0x4e400a804680af 0x1d40204015800a 0x11a02ec7f91072 0x15c00a405f8272) (w 0x1a1c02e805e802b 0x1402b8947002a 0x327c3728032802b 0xa603a80288067)) (q (w 0x13cc099816f118d 0x1fe409c8839008e 0x1aec0168018808f 0x1c9c0204019802a) (w 0x814015812f0966 0xc0a780ff0b6e 0x24741ca8caf1d4a 0x3946a7402d8272))) (q (q (w 0x7600e80148083 0x5400c802d0781 0x6b200ac01d000a 0xe1200cc36101c2) (w 0xe8c00a401d8ad2 0x6f40414005800a 0x2e43f740158132 0x2b8c277871b001e)) (q (w 0x1ae40a7894f03fa 0x33441ce8d3e805b 0x3fc06888c5036a 0x5e448e89090736) (w 0x7e43728015005a 0x169c3db8c4507f6 0x1ec40a7897112f6 0x2fdc35c846d0326)))) (q (q (q (w 0x1e540018005078a 0x12418b80fe805b 0x5e44b7891d1212 0x64c1fd8033128e) (w 0x4c4bd85a70006 0xf2016c3c5005a 0xb44019c19302f2 0x251c4bd80030026)) (q (w 0x64c4b6802d1d4a 0xfc02340138006 0x4e001804b0026 0xf3c0eb8003002d) (w 0xf144bd89470026 0xeac02083748027 0x2e844b6401786ba 0x4c00b800312e2))) (q (q (w 0x4c0028fb3000a 0x4c000870b0027 0x2fac0a140018006 0x1dc27e8187019e) (w 0x4c0008971030e 0x12ca000c003000a 0x6840b0400380fa 0xc04606400580fe)) (q (w 0xe0479d8f950bbe 0x100c7bb40138212 0xb6000879710be 0x143c01ec10102d1) (w 0x1f401e403f8f16 0x14e42e685bb0966 0xf60338e3f007e 0xf44a383cf0009)))))) (q (q (q (q (q (w 0x14440ce400592f6 0x1c01c8012807b 0x2564484897304be 0x7140008407123a) (w 0x147c7800d01ee 0x9b438e83ea800b 0x10c0df889b0536 0x65c5e188271056)) (q (w 0x31547888f870476 0x327412c825f000e 0x3600087970d4e 0x6bc03084010045) (w 0x1600289708027 0x251448282091231 0x82449540238002 0x8c1e7891312d2))) (q (q (w 0x101c02789468047 0x5d201fc3390512 0x285c16580bd061e 0x184098807505d2) (w 0x1062588001035e 0x2f40408497005d 0xb0c03489ad0b3a 0x41c5378529142e)) (q (w 0x10b406382e905de 0x6bc098807501ae 0xce402080010016 0x5d405e400b81a2) (w 0xba404186e1142e 0x255400585db0966 0x6bc009803f1226 0x2e00080610672)))) (q (q (q (w 0x36484800d1239 0x2c4bd894712b2 0x25ea005c005080e 0x2c000802301a6) (w 0x285424a400b800a 0xacc77982751836 0x18419c81af0762 0x82c45580948027)) (q (w 0x32dc56e839d0432 0x242448e80d10e6a 0x11b42d38947132a 0x2c002897b0026) (w 0x3a005c97b07f6 0x1d40538127002a 0x1fc0b8800e8027 0x4a00ac0190f1a))) (q (q (w 0x1e3401d40238032 0xbe030806f15ae 0x8c4ac82091239 0x5c4848001005e) (w 0x1840828ad6805f 0x82400b89688077 0x244c011803b1256 0x140058001005e)) (q (w 0x48c0b5819e800b 0x29c033856d01d6 0x2e0eb80b712e2 0x322a011c6530009) (w 0x1d7c3ae84dd1bce 0x1c6c03a81f3014e 0x3c4411d81970112 0x2344353825f18aa))))) (q (q (q (q (w 0x2c4aa892b12d2 0x4b420380b10046 0x54a005c001000a 0xecc01381191916) (w 0x2a011c00107e6 0x1600280350236 0x141fd80a700a5 0x402005c0050bea)) (q (w 0xac58686330be2 0x1c38d875b0ec6 0x13cc65780a712b2 0x13dc05580011d4a) (w 0x57a002c0050016 0xad2002c0051036 0xba40348a1700c6 0x4c40d782ef011a))) (q (q (w 0x41a3800500ea 0x251c03988350017 0xacc1e781ae8057 0xb741ec8aa904ae) (w 0x1cc0eb83bd12b2 0x2d45d2402f868e 0x56408080f3022e 0x15d444e8537006e)) (q (w 0x3ac418850d0ac2 0x14234802f00e6 0x251c00081d7077a 0x1cc014402b8056) (w 0x1419c8029835e 0xac4d1801f005f 0x2564203800c803f 0x5042c3400d928e)))) (q (q (q (w 0x3c4412f8bc30fda 0x96464e872118aa 0x25a448988d11256 0x28944a3800d132e) (w 0x3600f8001000a 0x24744b988190135 0x4b420389590072 0x43ce8005144a)) (q (w 0x22476b8a4c8057 0xf9438e85a10b52 0x1c04d87ed07ce 0x257c4918c5504be) (w 0x251c01589a3131a 0x1e740028407144a 0x4006812d003e 0x2072006c97110fe))) (q (q (w 0x3c02880c90f1a 0x252c3b5894f0062 0x1e74002846912aa 0x1cc1d883470276) (w 0x1ce4629401f8002 0x1d40e6808d00c6 0x40d781310182 0x1cc1a38851106a)) (q (w 0x14013801f0762 0xf3c014401f801a 0x7c1a389a3129a 0x1654061401f800a) (w 0x1540908edb0006 0x2024007809315c2 0x1ecc2868469015a 0x275c0d940278002))))))) (q (q (q (q (q (q (w 0x16642c88c1b0102 0xbbc3e58a1500d2 0x6840ea80fb0382 0x9a014c07f06c6) (w 0x9e00280ad1dde 0x143403a81f30051 0x15400740298f66 0xdc001852f034e)) (q (w 0xa401385cd0b76 0x1d4234850d0f66 0x25ca001c001000a 0x12455c4027805a) (w 0x33440138997135a 0x24240008005080e 0x227404080c50312 0x2142598069085a))) (q (q (w 0x3e407d81c108e6 0x14fc03f83630342 0x1d40f9837d015a 0x25ba013c0050aee) (w 0x1140164029800a 0xa4000897308ba 0x1e7420387b70322 0x22015c00106fa)) (q (w 0x2fcc39081b909be 0x35ec51e8df90d92 0x3f24024845d1572 0x140158997135a) (w 0x2424000859d0f3a 0x289448e8003004e 0x4006801f000a 0x253a001c947106a)))) (q (q (q (w 0x26000894b0ed6 0xa8200fcf7712e5 0x180c00f89970ed6 0x7cc21083d907e2) (w 0x2c9c1d9812d03ae 0x7e000800508d2 0x11a459383b3073d 0x872013c001000a)) (q (w 0x2c9c0048027000a 0x400283b308d2 0x25c40068003003e 0x6d432d40038e16) (w 0x14640198909123a 0x1464017802912f6 0x251c41a89470006 0x25ec203824e8013))) (q (q (w 0x46c0018009128e 0x2c01740038e16 0x6c41e180730013 0x201a006c0030017) (w 0x285439887611726 0x1d40f98427036a 0xc00683f31916 0x162006c947106a)) (q (w 0xd1c214809f0e52 0x322c00283bd00e6 0x283c48e401f8002 0x7c0f9842707b2) (w 0x256460b81d71916 0xc4a388350002 0xc0068167001a 0x322c0f9810a801b))))) (q (q (q (q (w 0xc0c1401f8002 0x306c0044003801a 0x13e403981a300b6 0xc48e8caf0206) (w 0x251c1d188348013 0x2562004c0090006 0x7cc036800118aa 0x251c0048003195e)) (q (w 0x1fc427c80a08013 0x32bc1ec83f11836 0x32bc0f98bd500ea 0xc00087b70f2e) (w 0x264a383cf0012 0xc006c01d12f5 0x27400580098012 0xc004872d03e6))) (q (q (w 0x1d8c0b183228017 0x1446784f9039e 0x2a00ec3470e5a 0x1cb4095400b87f6) (w 0xc005800c804f 0xd1c00e87228017 0x360f2828900e6 0xf643ba85bd100d)) (q (w 0xac43b6838905f2 0x4352879708ba 0x159406d88068057 0x114c015894f0be6) (w 0x1cb4006891904be 0x44a280051296 0xef400e8bfa801b 0x760f2872d00e6)))) (q (q (q (w 0x5e42e1801f1245 0x9c46783f50146 0x1cb4203815512b2 0x341e7801d03ca) (w 0x36001800b0012 0x154200fc3a31359 0x17cc10985650336 0x1c38d802b003e)) (q (w 0x25a2003c00104be 0x740bf80070746 0x1cb400284691042 0x2c004800d0002) (w 0x2c0f280230006 0x212001c0030012 0x4a43f34007804a 0x3b40018acf01ca))) (q (q (w 0x7cc00340098006 0x6ac002802100ea 0x2422002c003002a 0x97c01486a905ea) (w 0x40048959000a 0xc00b8003006a 0x614002c96d0007 0x3dc0378378800f)) (q (w 0x241e6801a8013 0x242400380050022 0x173c0a140098006 0x24429c400b830e) (w 0x173c1bc87e1007a 0x25ea006c18701ee 0x14008800d0012 0x140c98909000e)))))) (q (q (q (w 0x5ec1dd8f228013 0x36000800901ba 0x1c00283cd0041 0x25c4005c00b12f6) (w 0x5e23480008023 0x12f2001c0030781 0x134000400b8016 0x72400440018022)) (q (w 0x7607480088037 0x22008cb8b0021 0x3ecc004401f81ce 0x156c00889728013) (w 0x12c42ce845916ae 0x6c165801f02fa 0xbb409282ef0606 0x5c005842d001e))) (q (q (w 0x71c03a8013010a 0x1e3c3c180150032 0x1c0d5801d06f2 0x1c00e800c8017) (w 0xe001800a801b 0xc844ac8a010001 0x1f746ac8005123a 0x3400580070012)) (w 0x18071030e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h29 h30 h44 h56 h58 h60 h64 h93 h94 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u78 := (R (R (R Z3964 u14 14) u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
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
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3258,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z851 65),(R Z1602 u93 93),(R Z2432 u103 103)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3546,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z964 u67 67),(R (R Z1844 u44 44) u164 164),Z2600⟩,⟨⟨Z496,Z3940,Z496,Z496⟩,(R u7 Z1149 7),(R u57 Z2070 57),Z2786⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4070,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,Z1353,(R u37 Z2284 37),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3313 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z883,(R Z1653 u94 94),Z2475⟩,⟨⟨(R u71 Z368 71),Z3613,(R u71 Z368 71),(R u71 Z368 71)⟩,Z998,Z1868,Z2650⟩,⟨⟨Z535,Z3987,Z535,Z535⟩,Z1193,Z2135,Z2824⟩,⟨⟨(R u71 Z736 71),Z4135,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1389,Z2332,(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z157,Z3376,Z157,Z157⟩,Z906,(R Z1737 u33 33),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z431 65),Z3689,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1047 u5 5) u29 29),(R u37 Z1911 37),(R u120 Z2686 120)⟩,⟨⟨Z575,Z4015,Z575,Z575⟩,(R u120 Z1223 120),Z2185,(R u120 Z2890 120)⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,(R Z1443 u124 124),Z2367,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3469,(R Z188 u67 67),(R Z188 u67 67)⟩,Z928,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2554⟩,⟨⟨(R u78 Z472 78),Z3757,(R u78 Z472 78),(R u78 Z472 78)⟩,Z1109,Z2026,(R u101 Z2742 101)⟩,⟨⟨Z599,Z4042,Z599,Z599⟩,(R u121 Z1271 121),Z2253,(R u120 Z2909 120)⟩,⟨Z801,Z1562,Z2392,(R (R Z3209 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3262,(R u65 Z21 65),(R u65 Z21 65)⟩,Z865,(R u30 Z1608 30),Z2437⟩,⟨⟨(R u7 Z339 7),Z3551,(R u7 Z339 7),(R u7 Z339 7)⟩,Z970,Z1848,(R Z2615 u179 179)⟩,⟨⟨Z503,(R (R Z3944 u29 29) u93 93),Z503,Z503⟩,(R u71 Z1165 71),(R u57 Z2083 57),(R u120 Z2792 120)⟩,⟨⟨Z705,Z4077,Z705,Z705⟩,(R (R Z1363 u28 28) u155 155),(R u101 Z2304 101),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3321,(R u65 Z67 65),(R u65 Z67 65)⟩,Z889,Z1657,Z2479⟩,⟨⟨Z387,Z3637,Z387,Z387⟩,Z1008,(R u37 Z1885 37),Z2657⟩,⟨⟨(R Z544 u67 67),Z3994,(R Z544 u67 67),(R Z544 u67 67)⟩,(R Z1205 u56 56),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z745 71),Z4141,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1393,Z2343,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z161,Z3386,Z161,Z161⟩,Z910,Z1753,(R u121 Z2516 121)⟩,⟨⟨Z444,Z3701,Z444,Z444⟩,(R (R Z1073 u69 69) u93 93),(R u101 Z1933 101),Z2700⟩,⟨⟨Z581,Z4019,Z581,Z581⟩,(R u120 Z1227 120),(R (R Z2194 u44 44) u171 171),(R u120 Z2895 120)⟩,⟨(R u78 Z785 78),(R u30 Z1511 30),(R u78 Z2371 78),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z3488,(R u78 Z287 78),(R u78 Z287 78)⟩,(R Z940 u3 3),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u78 Z478 78),Z3813,(R u78 Z478 78),(R u78 Z478 78)⟩,(R Z1124 u94 94),Z2048,Z2760⟩,⟨⟨(R u78 Z629 78),Z4048,(R u78 Z629 78),(R u78 Z629 78)⟩,(R u30 Z1293 30),Z2260,(R u57 Z2920 57)⟩,⟨Z809,(R Z1574 u29 29),(R Z2404 u39 39),Z3226⟩⟩⟩,⟨⟨⟨⟨Z35,Z3294,Z35,Z35⟩,Z873,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z343 7),Z3599,(R u7 Z343 7),(R u7 Z343 7)⟩,Z980,Z1855,Z2641⟩,⟨⟨(R Z515 u3 3),Z3954,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1172 71),(R u121 Z2100 121),Z2796⟩,⟨⟨(R u7 Z714 7),Z4107,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1367 u155 155),(R u101 Z2313 101),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,(R u65 Z71 65),(R u65 Z71 65)⟩,Z895,Z1724,Z2484⟩,⟨⟨(R u1 Z401 1),Z3647,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1017,(R u101 Z1901 101),(R u60 Z2667 60)⟩,⟨⟨Z548,Z4000,Z548,Z548⟩,(R u120 Z1212 120),Z2158,(R u120 Z2841 120)⟩,⟨⟨(R u71 Z751 71),Z4147,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1425,(R Z2354 u14 14),(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z179,Z3413,Z179,Z179⟩,Z914,Z1758,(R u121 Z2529 121)⟩,⟨⟨Z456,Z3745,Z456,Z456⟩,(R u30 Z1081 30),(R u101 Z1937 101),(R u37 Z2712 37)⟩,⟨⟨Z591,Z4028,Z591,Z591⟩,(R u57 Z1239 57),Z2217,(R u120 Z2901 120)⟩,⟨Z791,(R u30 (R (R Z1521 u14 14) u29 29) 30),(R u78 Z2375 78),(R u30 Z3168 30)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3500,(R Z296 u69 69),(R Z296 u69 69)⟩,Z945,Z1822,Z2586⟩,⟨⟨Z482,Z3821,Z482,Z482⟩,Z1129,(R u120 Z2053 120),Z2772⟩,⟨⟨(R u78 Z682 78),(R (R Z4056 u29 29) u93 93),(R u78 Z682 78),(R u78 Z682 78)⟩,Z1328,(R Z2270 u124 124),(R u57 Z2924 57)⟩,⟨(R u1 Z823 1),Z1585,Z2412,(R (R Z3233 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u120 Z3304 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z878,Z1641,Z2463⟩,⟨⟨(R u71 Z364 71),Z3604,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z994 u28 28) u148 148),Z1862,Z2645⟩,⟨⟨Z525,Z3981,Z525,Z525⟩,Z1182,Z2117,Z2804⟩,⟨⟨(R u7 Z723 7),Z4113,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1384,(R u101 Z2322 101),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨Z153,Z3352,Z153,Z153⟩,Z902,Z1729,Z2488⟩,⟨⟨(R u65 Z422 65),Z3665,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1021,(R u37 Z1907 37),(R u120 Z2679 120)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4008,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1219,(R Z2168 u122 122),(R Z2858 u103 103)⟩,⟨⟨Z765,Z4153,Z765,Z765⟩,Z1432,Z2361,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z184,Z3427,Z184,Z184⟩,Z919,(R Z1763 u97 97),Z2545⟩,⟨⟨(R Z465 u14 14),Z3752,(R Z465 u14 14),(R Z465 u14 14)⟩,(R u30 Z1093 30),(R u101 Z1941 101),(R u101 Z2729 101)⟩,⟨⟨Z595,(R (R Z4034 u29 29) u93 93),Z595,Z595⟩,(R u57 Z1251 57),Z2221,(R u120 Z2905 120)⟩,⟨(R u78 Z797 78),Z1553,Z2385,Z3187⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3506,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z952,(R (R Z1839 u44 44) u164 164),(R Z2591 u122 122)⟩,⟨⟨Z486,Z3825,Z486,Z486⟩,(R u7 Z1143 7),(R u120 Z2057 120),(R u120 Z2780 120)⟩,⟨⟨(R u78 Z693 78),(R (R Z4060 u29 29) u93 93),(R u78 Z693 78),(R u78 Z693 78)⟩,(R (R Z1339 u94 94) u122 122),(R Z2275 u124 124),(R u57 Z2928 57)⟩,⟨(R u65 Z843 65),Z1597,Z2420,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3259,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z853 65),(R Z1603 u93 93),(R Z2433 u103 103)⟩,⟨⟨Z334,Z3547,Z334,Z334⟩,(R Z966 u67 67),Z1845,Z2606⟩,⟨⟨Z497,Z3941,Z497,Z497⟩,(R u71 Z1158 71),(R u57 Z2074 57),Z2788⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4071,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,Z1355,(R u37 Z2287 37),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3317,(R u65 Z64 65),(R u65 Z64 65)⟩,Z884,(R Z1654 u94 94),Z2476⟩,⟨⟨(R u71 Z369 71),Z3632,(R u71 Z369 71),(R u71 Z369 71)⟩,Z999,Z1869,Z2651⟩,⟨⟨Z538,Z3990,Z538,Z538⟩,Z1194,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨(R u71 Z739 71),Z4138,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1390,Z2335,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z158,Z3382,Z158,Z158⟩,Z907,Z1749,(R u57 Z2503 57)⟩,⟨⟨Z436,Z3690,Z436,Z436⟩,Z1050,(R u37 Z1913 37),Z2689⟩,⟨⟨Z576,Z4016,Z576,Z576⟩,(R u120 Z1224 120),Z2188,(R u120 Z2892 120)⟩,⟨⟨Z778,Z4167,Z778,Z778⟩,(R Z1444 u124 124),(R u78 Z2368 78),(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3470,(R Z189 u67 67),(R Z189 u67 67)⟩,Z932,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2560⟩,⟨⟨(R u78 Z473 78),Z3767,(R u78 Z473 78),(R u78 Z473 78)⟩,Z1114,Z2029,Z2748⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z4043,(R (R (R Z620 u5 5) u14 14) u29 29),(R (R (R Z620 u5 5) u14 14) u29 29)⟩,(R u121 Z1276 121),Z2254,(R u120 Z2910 120)⟩,⟨Z802,Z1563,Z2394,(R (R Z3210 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3263,(R u65 Z22 65),(R u65 Z22 65)⟩,Z866,(R u30 Z1609 30),Z2439⟩,⟨⟨(R u7 Z340 7),Z3557,(R u7 Z340 7),(R u7 Z340 7)⟩,Z973,Z1851,(R Z2616 u179 179)⟩,⟨⟨Z509,Z3945,Z509,Z509⟩,(R u71 Z1167 71),(R Z2086 u33 33),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z707 7),Z4078,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1364 u28 28) u155 155),(R u101 Z2307 101),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3322,(R u65 Z68 65),(R u65 Z68 65)⟩,Z891,(R Z1658 u94 94),Z2480⟩,⟨⟨(R u1 Z389 1),Z3641,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1009,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 Z2661 60)⟩,⟨⟨(R Z545 u67 67),Z3997,(R Z545 u67 67),(R Z545 u67 67)⟩,(R Z1206 u56 56),Z2150,(R u120 Z2836 120)⟩,⟨⟨(R u71 Z746 71),Z4142,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1421,Z2346,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3388,(R Z162 u3 3),(R Z162 u3 3)⟩,Z911,Z1754,(R u121 Z2519 121)⟩,⟨⟨Z450,Z3703,Z450,Z450⟩,(R (R Z1075 u69 69) u93 93),(R u101 Z1934 101),(R u37 Z2703 37)⟩,⟨⟨Z582,Z4022,Z582,Z582⟩,(R u120 Z1228 120),(R (R Z2195 u44 44) u171 171),(R u120 Z2896 120)⟩,⟨(R u78 Z787 78),(R u30 Z1513 30),Z2372,(R Z3155 u93 93)⟩⟩,⟨⟨⟨(R u78 Z290 78),Z3491,(R u78 Z290 78),(R u78 Z290 78)⟩,(R Z942 u3 3),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u78 Z479 78),Z3814,(R u78 Z479 78),(R u78 Z479 78)⟩,(R Z1126 u94 94),(R u120 Z2049 120),Z2762⟩,⟨⟨(R u78 Z632 78),Z4049,(R u78 Z632 78),(R u78 Z632 78)⟩,(R u30 Z1305 30),Z2262,(R u57 Z2921 57)⟩,⟨Z811,(R Z1577 u29 29),(R Z2408 u39 39),Z3227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u120 Z3298 120),(R u1 Z37 1),(R u1 Z37 1)⟩,Z875,Z1637,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z344 7),Z3601,(R u7 Z344 7),(R u7 Z344 7)⟩,Z982,Z1857,Z2642⟩,⟨⟨(R Z519 u3 3),Z3958,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1174 71),(R u121 Z2102 121),Z2797⟩,⟨⟨(R u7 Z716 7),Z4108,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1368,(R u101 Z2316 101),Z2999⟩⟩,⟨⟨⟨Z87,Z3327,Z87,Z87⟩,Z897,Z1726,Z2485⟩,⟨⟨(R u1 Z402 1),Z3651,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1018,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2674 120)⟩,⟨⟨Z551,(R (R Z4001 u29 29) u93 93),Z551,Z551⟩,Z1213,(R Z2164 u122 122),Z2843⟩,⟨⟨Z754,Z4148,Z754,Z754⟩,Z1426,Z2356,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z181,Z3417,Z181,Z181⟩,Z915,(R Z1759 u97 97),(R u121 Z2532 121)⟩,⟨⟨Z460,Z3746,Z460,Z460⟩,(R u30 Z1087 30),(R u101 Z1938 101),(R u37 Z2714 37)⟩,⟨⟨Z592,Z4029,Z592,Z592⟩,(R u57 Z1244 57),Z2218,(R u120 Z2902 120)⟩,⟨Z794,(R u30 (R (R Z1523 u14 14) u29 29) 30),Z2376,(R u30 Z3178 30)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3501,(R u7 Z304 7),(R u7 Z304 7)⟩,Z947,Z1825,(R Z2588 u122 122)⟩,⟨⟨(R u78 Z483 78),Z3822,(R u78 Z483 78),(R u78 Z483 78)⟩,(R u7 Z1135 7),(R u120 Z2054 120),Z2773⟩,⟨⟨(R u78 Z683 78),(R (R Z4057 u29 29) u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,(R (R Z1336 u94 94) u122 122),(R Z2272 u124 124),(R u57 Z2925 57)⟩,⟨(R u1 Z825 1),Z1586,Z2414,(R (R Z3234 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u120 Z3305 120),(R u1 Z44 1),(R u1 Z44 1)⟩,Z879,Z1642,Z2464⟩,⟨⟨(R u71 Z365 71),Z3608,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z995 u28 28) u148 148),Z1865,Z2646⟩,⟨⟨Z526,Z3982,Z526,Z526⟩,Z1183,Z2122,Z2806⟩,⟨⟨(R u7 Z725 7),Z4132,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1385,Z2325,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨Z154,Z3353,Z154,Z154⟩,Z903,Z1732,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z424 65),Z3666,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1022,(R u37 Z1908 37),(R u120 Z2680 120)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4009,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1220,(R Z2169 u122 122),(R u120 Z2887 120)⟩,⟨⟨Z768,Z4156,Z768,Z768⟩,Z1434,(R u78 Z2362 78),(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z185,Z3430,Z185,Z185⟩,Z922,Z1765,Z2547⟩,⟨⟨(R u78 Z467 78),Z3753,(R u78 Z467 78),(R u78 Z467 78)⟩,(R u30 Z1094 30),Z1957,(R u101 Z2732 101)⟩,⟨⟨Z596,Z4035,Z596,Z596⟩,(R Z1256 u29 29),Z2222,(R u120 Z2906 120)⟩,⟨(R u78 Z798 78),Z1558,Z2386,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3519,(R u71 Z320 71),(R u71 Z320 71)⟩,Z954,(R (R Z1840 u44 44) u164 164),(R Z2592 u122 122)⟩,⟨⟨Z490,Z3854,Z490,Z490⟩,(R u7 Z1145 7),(R Z2059 u103 103),(R u120 Z2781 120)⟩,⟨⟨(R u78 Z696 78),(R (R Z4063 u29 29) u93 93),(R u78 Z696 78),(R u78 Z696 78)⟩,(R (R Z1340 u94 94) u122 122),Z2276,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u65 Z845 65),Z1598,Z2421,Z3253⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3260,(R u1 Z15 1),(R u1 Z15 1)⟩,Z859,(R Z1605 u93 93),(R Z2434 u103 103)⟩,⟨⟨(R u7 Z336 7),Z3548,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z967 u67 67),Z1846,Z2607⟩,⟨⟨Z499,Z3942,Z499,Z499⟩,(R u71 Z1161 71),(R u57 Z2076 57),(R u120 Z2790 120)⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4073,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,Z1358,(R u37 Z2290 37),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3318,(R u65 Z65 65),(R u65 Z65 65)⟩,Z885,(R Z1655 u94 94),Z2477⟩,⟨⟨(R u71 Z370 71),Z3633,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1000,Z1870,(R u60 Z2655 60)⟩,⟨⟨(R Z540 u67 67),Z3991,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1196,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨(R u71 Z740 71),Z4139,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1391,Z2340,(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z159,Z3384,Z159,Z159⟩,Z908,Z1750,(R u57 Z2506 57)⟩,⟨⟨Z440,Z3691,Z440,Z440⟩,Z1053,(R Z1931 u166 166),(R u120 Z2692 120)⟩,⟨⟨Z577,Z4017,Z577,Z577⟩,Z1225,(R (R Z2191 u44 44) u171 171),(R u120 Z2893 120)⟩,⟨(R Z779 u14 14),(R Z1445 u124 124),Z2369,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3472,(R Z190 u67 67),(R Z190 u67 67)⟩,Z935,Z1799,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z476,Z3810,Z476,Z476⟩,Z1121,(R (R Z2034 u39 39) u56 56),Z2753⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z4044,(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,(R u121 Z1277 121),Z2256,(R u120 Z2911 120)⟩,⟨Z803,Z1571,Z2395,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z3292 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z868,Z1614,Z2444⟩,⟨⟨(R u7 Z341 7),Z3560,(R u7 Z341 7),(R u7 Z341 7)⟩,Z974,Z1853,(R Z2618 u179 179)⟩,⟨⟨Z512,Z3951,Z512,Z512⟩,(R u71 Z1169 71),(R u121 Z2093 121),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z710 7),Z4105,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1365 u28 28) u155 155),(R u101 Z2310 101),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3323,(R u65 Z69 65),(R u65 Z69 65)⟩,Z892,Z1712,Z2482⟩,⟨⟨(R u1 Z396 1),Z3644,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1010,(R u101 Z1891 101),(R u60 Z2662 60)⟩,⟨⟨Z546,Z3998,Z546,Z546⟩,Z1209,Z2154,(R u120 Z2837 120)⟩,⟨⟨(R u71 Z748 71),Z4145,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1422,(R Z2351 u14 14),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3390,(R Z163 u3 3),(R Z163 u3 3)⟩,Z912,Z1755,(R u121 Z2523 121)⟩,⟨⟨Z454,Z3706,Z454,Z454⟩,Z1076,(R u101 Z1935 101),(R u37 Z2706 37)⟩,⟨⟨Z588,Z4025,Z588,Z588⟩,Z1229,Z2198,(R u120 Z2898 120)⟩,⟨(R u78 Z788 78),(R u30 Z1515 30),(R u78 Z2373 78),Z3158⟩⟩,⟨⟨⟨(R u78 Z291 78),Z3493,(R u78 Z291 78),(R u78 Z291 78)⟩,(R Z943 u3 3),Z1818,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z480,Z3816,Z480,Z480⟩,(R Z1127 u94 94),(R u120 Z2051 120),Z2770⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R Z4050 u29 29) u93 93),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2264,(R u57 Z2922 57)⟩,⟨(R u1 Z814 1),(R Z1579 u29 29),Z2409,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u120 Z3299 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z876,Z1638,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z360 u136 136),Z3602,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z991 u28 28) u148 148),Z1858,Z2643⟩,⟨⟨Z522,Z3959,Z522,Z522⟩,(R u71 Z1175 71),(R u121 Z2106 121),Z2798⟩,⟨⟨(R u7 Z720 7),Z4109,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1372,(R u101 Z2317 101),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨Z141,Z3328,Z141,Z141⟩,Z899,Z1727,Z2486⟩,⟨⟨(R Z410 u137 137),Z3661,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1019,Z1905,Z2676⟩,⟨⟨Z557,Z4002,Z557,Z557⟩,(R u120 Z1215 120),(R Z2166 u122 122),Z2845⟩,⟨⟨Z758,Z4151,Z758,Z758⟩,Z1428,Z2358,Z3105⟩⟩,⟨⟨⟨Z182,Z3424,Z182,Z182⟩,Z916,(R Z1760 u97 97),(R Z2537 u97 97)⟩,⟨⟨(R Z461 u14 14),Z3749,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u30 Z1090 30),(R u101 Z1939 101),(R u37 Z2716 37)⟩,⟨⟨Z593,Z4032,Z593,Z593⟩,(R u57 Z1245 57),Z2219,(R u120 Z2903 120)⟩,⟨(R u78 Z795 78),(R u30 (R (R Z1524 u14 14) u29 29) 30),Z2382,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3503,(R u7 Z305 7),(R u7 Z305 7)⟩,Z948,Z1831,(R Z2589 u122 122)⟩,⟨⟨(R u78 Z484 78),Z3823,(R u78 Z484 78),(R u78 Z484 78)⟩,(R u7 Z1137 7),Z2055,(R Z2776 u56 56)⟩,⟨⟨(R u78 Z687 78),(R (R Z4058 u29 29) u93 93),(R u78 Z687 78),(R u78 Z687 78)⟩,(R (R Z1337 u94 94) u122 122),(R Z2273 u124 124),(R u57 Z2926 57)⟩,⟨(R Z833 u145 145),Z1588,Z2415,(R (R Z3235 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3306,(R u1 Z45 1),(R u1 Z45 1)⟩,Z880,Z1649,Z2465⟩,⟨⟨(R u71 Z366 71),Z3610,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z996 u28 28) u148 148),Z1866,Z2647⟩,⟨⟨Z529,(R (R Z3983 u29 29) u93 93),Z529,Z529⟩,Z1184,Z2124,Z2817⟩,⟨⟨(R Z728 u143 143),Z4133,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1386,Z2329,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z155,Z3355,Z155,Z155⟩,Z904,(R Z1734 u33 33),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z427 65),Z3668,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1030,(R u37 Z1909 37),Z2683⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4011,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u120 Z1221 120),Z2170,(R u120 Z2888 120)⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,Z1437,(R u78 Z2365 78),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z186,Z3446,Z186,Z186⟩,Z924,Z1773,Z2548⟩,⟨⟨Z469,Z3754,Z469,Z469⟩,(R Z1099 u150 150),Z2011,(R u101 Z2734 101)⟩,⟨⟨Z597,Z4038,Z597,Z597⟩,(R u121 Z1265 121),Z2250,(R u120 Z2907 120)⟩,⟨(R u78 Z799 78),Z1559,Z2388,(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3525,(R u71 Z321 71),(R u71 Z321 71)⟩,Z958,(R (R Z1842 u44 44) u164 164),(R Z2593 u122 122)⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,(R u7 Z1146 7),Z2064,(R u120 Z2783 120)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4064 u29 29) u93 93),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,Z1341,(R u37 Z2278 37),(R u121 Z2935 121)⟩,⟨(R u65 Z847 65),(R Z1600 u93 93),Z2427,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3261,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z864,Z1606,Z2435⟩,⟨⟨(R u7 Z338 7),Z3550,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z969 u67 67),Z1847,Z2613⟩,⟨⟨Z500,Z3943,Z500,Z500⟩,(R u71 Z1163 71),(R u57 Z2080 57),(R u120 Z2791 120)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4074,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,(R (R Z1362 u28 28) u155 155),(R Z2299 u173 173),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3319,(R u65 Z66 65),(R u65 Z66 65)⟩,Z887,(R Z1656 u94 94),Z2478⟩,⟨⟨Z386,Z3635,Z386,Z386⟩,Z1002,(R u37 Z1876 37),(R u60 Z2656 60)⟩,⟨⟨(R Z541 u67 67),Z3993,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1199,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z742 71),Z4140,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1392,Z2341,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z160,Z3385,Z160,Z160⟩,Z909,Z1752,(R Z2511 u33 33)⟩,⟨⟨Z443,Z3696,Z443,Z443⟩,Z1056,(R u101 Z1932 101),(R Z2697 u124 124)⟩,⟨⟨Z579,(R (R Z4018 u29 29) u93 93),Z579,Z579⟩,(R u120 Z1226 120),(R (R Z2193 u44 44) u171 171),(R u120 Z2894 120)⟩,⟨(R Z780 u14 14),(R Z1446 u124 124),(R u78 Z2370 78),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z3473,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R Z938 u3 3),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u78 Z477 78),Z3811,(R u78 Z477 78),(R u78 Z477 78)⟩,(R Z1123 u94 94),(R (R Z2035 u39 39) u56 56),Z2758⟩,⟨⟨(R u78 Z626 78),Z4045,(R u78 Z626 78),(R u78 Z626 78)⟩,Z1288,Z2258,(R u57 Z2919 57)⟩,⟨Z804,Z1572,Z2401,Z3225⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3293,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z871,(R u30 Z1620 30),Z2450⟩,⟨⟨(R u7 Z342 7),Z3598,(R u7 Z342 7),(R u7 Z342 7)⟩,Z976,Z1854,(R Z2619 u179 179)⟩,⟨⟨(R Z514 u3 3),Z3952,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R u120 Z2795 120)⟩,⟨⟨(R u7 Z713 7),Z4106,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1366 u28 28) u155 155),(R u101 Z2311 101),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3324,(R u65 Z70 65),(R u65 Z70 65)⟩,Z894,Z1723,Z2483⟩,⟨⟨(R u1 Z398 1),Z3645,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1011,(R u101 Z1892 101),Z2663⟩,⟨⟨Z547,Z3999,Z547,Z547⟩,Z1210,Z2156,(R u120 Z2839 120)⟩,⟨⟨(R u71 Z749 71),Z4146,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1423,(R Z2353 u14 14),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3412,(R Z164 u3 3),(R Z164 u3 3)⟩,Z913,Z1756,(R u121 Z2525 121)⟩,⟨⟨Z455,Z3743,Z455,Z455⟩,(R u30 Z1078 30),(R u101 Z1936 101),(R u37 Z2710 37)⟩,⟨⟨Z589,Z4026,Z589,Z589⟩,Z1235,Z2201,(R u120 Z2899 120)⟩,⟨Z790,(R u30 Z1518 30),(R u78 Z2374 78),(R u30 Z3167 30)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z3495,(R u78 Z293 78),(R u78 Z293 78)⟩,Z944,Z1819,Z2580⟩,⟨⟨Z481,Z3820,Z481,Z481⟩,(R Z1128 u94 94),Z2052,Z2771⟩,⟨⟨(R u78 Z680 78),(R (R Z4053 u29 29) u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,Z1316,Z2267,(R u57 Z2923 57)⟩,⟨(R u1 Z819 1),Z1584,Z2411,(R (R Z3232 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3300,(R u1 Z39 1),(R u1 Z39 1)⟩,Z877,Z1639,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z362 71),Z3603,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z992 u28 28) u148 148),Z1859,Z2644⟩,⟨⟨Z523,Z3980,Z523,Z523⟩,Z1177,(R u121 Z2109 121),Z2799⟩,⟨⟨(R u7 Z722 7),Z4112,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1378,(R u101 Z2320 101),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨Z152,Z3351,Z152,Z152⟩,Z901,Z1728,Z2487⟩,⟨⟨(R u65 Z418 65),Z3663,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1020,(R u37 Z1906 37),Z2677⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4005,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u120 Z1217 120),(R Z2167 u122 122),Z2850⟩,⟨⟨Z764,Z4152,Z764,Z764⟩,Z1431,(R u78 Z2359 78),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z183,Z3425,Z183,Z183⟩,Z917,(R Z1761 u97 97),Z2541⟩,⟨⟨(R Z462 u14 14),Z3750,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u30 Z1091 30),(R u101 Z1940 101),(R Z2722 u181 181)⟩,⟨⟨Z594,Z4033,Z594,Z594⟩,(R u57 Z1250 57),Z2220,(R u120 Z2904 120)⟩,⟨(R u78 Z796 78),(R u30 (R (R Z1525 u14 14) u29 29) 30),Z2383,Z3186⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3505,(R u7 Z314 7),(R u7 Z314 7)⟩,Z950,Z1837,Z2590⟩,⟨⟨(R u78 Z485 78),Z3824,(R u78 Z485 78),(R u78 Z485 78)⟩,(R u7 Z1139 7),(R u120 Z2056 120),(R Z2777 u56 56)⟩,⟨⟨(R u78 Z689 78),(R (R Z4059 u29 29) u93 93),(R u78 Z689 78),(R u78 Z689 78)⟩,(R Z1338 u122 122),(R Z2274 u124 124),(R u57 Z2927 57)⟩,⟨(R u65 Z840 65),Z1589,Z2418,(R (R Z3236 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R u120 Z3310 120),(R u65 Z62 65),(R u65 Z62 65)⟩,Z882,Z1651,Z2473⟩,⟨⟨(R u71 Z367 71),Z3612,(R u71 Z367 71),(R u71 Z367 71)⟩,Z997,Z1867,(R u60 Z2649 60)⟩,⟨⟨Z531,Z3984,Z531,Z531⟩,Z1187,Z2126,Z2821⟩,⟨⟨(R u71 Z733 71),Z4134,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1388,Z2330,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z156,Z3359,Z156,Z156⟩,Z905,(R Z1735 u33 33),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z430 65),Z3670,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1044 u5 5) u29 29),(R u37 Z1910 37),(R u120 Z2685 120)⟩,⟨⟨Z573,Z4012,Z573,Z573⟩,Z1222,Z2183,(R u120 Z2889 120)⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,(R Z1442 u124 124),Z2366,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z187,Z3449,Z187,Z187⟩,Z926,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2551⟩,⟨⟨Z470,Z3756,Z470,Z470⟩,Z1108,Z2022,(R u101 Z2736 101)⟩,⟨⟨Z598,Z4041,Z598,Z598⟩,(R u121 Z1270 121),Z2251,(R u120 Z2908 120)⟩,⟨(R u78 Z800 78),Z1560,Z2389,(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3545,(R u71 Z330 71),(R u71 Z330 71)⟩,Z961,(R (R Z1843 u44 44) u164 164),Z2594⟩,⟨⟨Z494,Z3868,Z494,Z494⟩,(R u7 Z1148 7),(R u57 Z2067 57),Z2784⟩,⟨⟨(R u78 Z700 78),Z4067,(R u78 Z700 78),(R u78 Z700 78)⟩,Z1352,(R u37 Z2281 37),(R u121 Z2936 121)⟩,⟨(R u65 Z849 65),(R Z1601 u93 93),(R Z2430 u103 103),Z3257⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
