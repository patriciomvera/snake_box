import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2461461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033171992) (lf 57349) (lf 57349)) (lf 11879702695) (lf 1810525) (lf 2089213)) (node (node (lf 1695919) (lf 126456320278586) (lf 1695919) (lf 1695919)) (lf 4362559517) (lf 9445746397716005126304) (lf 3211535)) (node (node (lf 53328528793629) (lf 125358553464916) (lf 53328528793629) (lf 53328528793629)) (lf 15503794375) (lf 132506789404841) (lf 3440961)) (node (lf 15503581351) (lf 1958095) (lf 1957999) (lf 3309933))) (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (lf 35737416605737) (lf 139103322218715) (lf 2089087)) (node (node (lf 7674638256168252833928) (lf 16912449600) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 69823350956079) (lf 13134550210374361710628) (lf 3522841)) (node (node (lf 10805805200) (lf 139653278580836) (lf 10805805200) (lf 10805805200)) (lf 8560262138234951729288) (lf 1925227) (lf 3162443)) (node (lf 128105521160357) (lf 132505178579089) (lf 140203907735727) (lf 3375481))) (node (node (node (lf 22541666164741) (lf 116559507521576) (lf 22541666164741) (lf 22541666164741)) (lf 132503030833321) (lf 1826911) (lf 141304358904033)) (node (node (lf 153933775577108) (lf 16107724912) (lf 153933775577108) (lf 153933775577108)) (lf 1597507) (lf 130857454854342) (lf 3309863)) (node (lf 55528088969221) (lf 1925327) (lf 59930565189677) (lf 3359067)) (node (lf 102816082665643) (lf 1531270608053633044) (lf 141303419314385) (lf 3359103))) (node (node (node (lf 9887797112474236461060) (lf 123156845821996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1515687) (lf 53332555735073) (lf 3260675)) (node (node (lf 88521223397517) (lf 14227767375) (lf 88521223397517) (lf 88521223397517)) (lf 97926681079912863791333380) (lf 66528037642341) (lf 3309873)) (node (lf 15369281669) (lf 15906513101) (lf 130307900350637) (lf 3539297)) (node (lf 792728653582860428) (lf 16711885013) (lf 8523817079) (lf 15033171975)))) (node (node (node (node (lf 286727) (lf 16643981336) (lf 286727) (lf 286727)) (lf 16040452267) (lf 68725718605909) (lf 2089195)) (node (node (lf 3288473609) (lf 139650460008506) (lf 3288473609) (lf 3288473609)) (lf 8389091357) (lf 7181475939) (lf 3326223)) (node (node (lf 18143888220177) (lf 138552693194836) (lf 18143888220177) (lf 18143888220177)) (lf 44535120437257) (lf 136905372803301) (lf 3547567)) (node (lf 26940786663433) (lf 62128917192781) (lf 69826572574823) (lf 3342703))) (node (node (node (lf 13221568645) (lf 131951865233436) (lf 13221568645) (lf 13221568645)) (lf 62126769446957) (lf 139103053766813) (lf 1720444884563509310)) (node (node (lf 15944596496403) (lf 1695811) (lf 15944596496403) (lf 15944596496403)) (lf 11732417495893935505438) (lf 129757943210180) (lf 3277083)) (node (node (lf 2617548835) (lf 139653412798566) (lf 2617548835) (lf 2617548835)) (lf 630851) (lf 7449960547) (lf 3293515)) (node (lf 8560118005452542083208) (lf 132506252353681) (lf 1974385) (lf 3473785))) (node (node (node (lf 40134926016521) (lf 131952670539816) (lf 40134926016521) (lf 40134926016521)) (lf 1080961229026328720) (lf 69825364451359) (lf 141303956250849)) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (lf 811075) (lf 130857387475110) (lf 3424553)) (node (lf 11342749859) (lf 1053962173398220994) (lf 68727060930637) (lf 3277149)) (node (lf 102816082649251) (lf 121510330671253) (lf 9445818464107210014896) (lf 3473791))) (node (node (node (lf 95118293049477) (lf 136350985551916) (lf 95118293049477) (lf 95118293049477)) (lf 2039993) (lf 1585320401323032608) (lf 3350935)) (node (node (lf 88521223348365) (lf 15301640271) (lf 88521223348365) (lf 88521223348365)) (lf 125908377215173) (lf 66527500738601) (lf 3309875)) (node (lf 56627600613411) (lf 15906611405) (lf 132507057823917) (lf 3457381)) (node (lf 1062946280693858444) (lf 123709622493385) (lf 206716307161192) (lf 16912449543)))) (node (node (node (node (lf 1597573) (lf 94568469331996) (lf 1597573) (lf 1597573)) (lf 8781505959783715651750) (lf 53332555767837) (lf 1794235)) (node (node (lf 5436219409) (lf 647232) (lf 5436219409) (lf 5436219409)) (lf 8388976669) (lf 7181459491) (lf 3490067)) (node (node (lf 53330676293661) (lf 131956428636256) (lf 53330676293661) (lf 53330676293661)) (lf 12101532530700077023240) (lf 136904835899561) (lf 3211591)) (node (lf 10920688686960707141640) (lf 62127843385361) (lf 69826438324271) (lf 3457393))) (node (node (node (lf 11074183301) (lf 94569274638376) (lf 11074183301) (lf 11074183301)) (lf 62125695639569) (lf 139103322218701) (lf 141304358887615)) (node (node (lf 46730922074117) (lf 14228676692) (lf 46730922074117) (lf 46730922074117)) (lf 17114325179) (lf 129757741613220) (lf 3359011)) (node (node (lf 11208532131) (lf 138555109113976) (lf 11208532131) (lf 11208532131)) (lf 876623) (lf 16040960235) (lf 3244369)) (node (lf 32438747504683) (lf 5704933395) (lf 13577312605488510992464) (lf 3219847))) (node (node (node (lf 92918464454789) (lf 102266124582956) (lf 92918464454789) (lf 92918464454789)) (lf 1378133375235407890) (lf 140202833862875) (lf 1157564759124345056)) (node (node (lf 120409073885339) (lf 116561655005256) (lf 120409073885339) (lf 120409073885339)) (lf 46734412161093) (lf 57731273498697) (lf 3195179)) (node (lf 15369281699) (lf 7315529805) (lf 68726792429613) (lf 3318163)) (node (lf 3288703013) (lf 120960574849172) (lf 9445818463007429755056) (lf 10469212167))) (node (node (node (lf 253969) (lf 12482797626) (lf 253969) (lf 253969)) (lf 4228341811) (lf 123709890896033) (lf 3514795)) (node (node (lf 990879889489084556) (lf 16107823216) (lf 990879889489084556) (lf 990879889489084556)) (lf 125908377182341) (lf 62129453998121) (lf 3244349)) (node (lf 10847144907794593103878) (lf 1695823) (lf 139104127590605) (lf 3408231)) (node (lf 4228259887) (lf 1117015867454554312) (lf 25233924200) (lf 12482723864)))) (node (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (lf 62125695688749) (lf 68725718556749) (lf 208915598770268)) (node (node (lf 11879456905) (lf 15301640256) (lf 11879456905) (lf 11879456905)) (lf 1564735) (lf 59930430971973) (lf 3408153)) (node (node (lf 53330676293649) (lf 126459138850916) (lf 53330676293649) (lf 53330676293649)) (lf 128107668906121) (lf 132506789159081) (lf 3408201)) (node (lf 10920940892388331929608) (lf 101553901350691461298487312) (lf 132507192090855) (lf 3359091))) (node (node (node (lf 73735) (lf 13087604776) (lf 73735) (lf 73735)) (lf 97318524526761) (lf 121510330736797) (lf 141304359002353)) (node (node (lf 14295474325) (lf 15302418532) (lf 14295474325) (lf 14295474325)) (lf 4362592289) (lf 108203214782563847118798918) (lf 3178789)) (node (lf 24741763391523) (lf 1679555) (lf 62129722712165) (lf 3424597)) (node (lf 10994520702001000833058) (lf 46734814781461) (lf 141303419363565) (lf 3441021))) (node (node (node (lf 92368641532036) (lf 109962706092076) (lf 92368641532036) (lf 92368641532036)) (lf 12349374612) (lf 1843297) (lf 3187075)) (node (node (lf 18143888236565) (lf 131954818023496) (lf 18143888236565) (lf 18143888236565)) (lf 55531042086981) (lf 62129454243881) (lf 3391789)) (node (lf 15369314469) (lf 5167947789) (lf 132507057873125) (lf 3440993)) (node (lf 130303739125925) (lf 1827015) (lf 811091) (lf 524295))) (node (node (node (lf 647215) (lf 13893058618) (lf 647215) (lf 647215)) (lf 12819325083) (lf 141302345375905) (lf 3326217)) (node (node (lf 4228128799) (lf 16913129596) (lf 4228128799) (lf 4228128799)) (lf 8412670172895966150788) (lf 128108608659657) (lf 3309887)) (node (lf 11745435815) (lf 909391) (lf 9298240007368016167116) (lf 3359083)) (node (lf 4228243495) (lf 14967087323) (lf 140754200363192) (lf 13422362648))))) (node (node (node (node (node (lf 155653) (lf 15301640216) (lf 155653) (lf 155653)) (lf 12819243183) (lf 53332555817045) (lf 2072811)) (node (node (lf 13825851536) (lf 131953878499386) (lf 13825851536) (lf 13825851536)) (lf 8389140539) (lf 9445746397715736690848) (lf 3244303)) (node (node (lf 35736342749209) (lf 126458065109076) (lf 35736342749209) (lf 35736342749209)) (lf 1035941177416278210) (lf 136904835915977) (lf 3473729)) (node (lf 1384489) (lf 1712209) (lf 62129856929895) (lf 3211631))) (node (node (node (lf 4630814725) (lf 123155772080156) (lf 4630814725) (lf 4630814725)) (lf 26941055115281) (lf 123709890977949) (lf 69826438225983)) (node (node (lf 1812111379) (lf 17046683712) (lf 1812111379) (lf 1812111379)) (lf 69823350956063) (lf 13134568224772871192612) (lf 3162395)) (node (node (lf 15033704604) (lf 131956831289446) (lf 15033704604) (lf 15033704604)) (lf 8560262142083443769480) (lf 7449976939) (lf 3195211)) (node (lf 128105521225897) (lf 132506252353737) (lf 8855513644349823500462) (lf 3408249))) (node (node (node (lf 40134925950981) (lf 123156577386536) (lf 40134925950981) (lf 40134925950981)) (lf 132503030833297) (lf 69825498701915) (lf 141304224751857)) (node (node (lf 153933305774088) (lf 16643981379) (lf 153933305774088) (lf 153933305774088)) (lf 565315) (lf 130857454854310) (lf 3326247)) (node (lf 55528357404677) (lf 1794243) (lf 68727060930661) (lf 3391835)) (node (lf 102815948431523) (lf 12544200348022960848916) (lf 141303419314353) (lf 3383707))) (node (node (node (lf 9887797121271134789636) (lf 125355869110316) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1564839) (lf 1585320401457348688) (lf 3285391)) (node (node (lf 121506840682651) (lf 14228774996) (lf 121506840682651) (lf 121506840682651)) (lf 117111747322053) (lf 62129454227529) (lf 3326257)) (node (lf 8412490009117514285188) (lf 14832738501) (lf 139104127639725) (lf 3375461)) (node (lf 1062946280693907620) (lf 15101272265) (lf 8121147495) (lf 15301640199)))) (node (node (node (node (lf 286739) (lf 16912449560) (lf 286739) (lf 286739)) (lf 12819226791) (lf 51133398294557) (lf 2089179)) (node (node (lf 5435957257) (lf 548928) (lf 5435957257) (lf 5435957257)) (lf 4362444829) (lf 6778806307) (lf 3440913)) (node (node (lf 35736342732825) (lf 139652204838996) (lf 35736342732825) (lf 35736342732825)) (lf 57729796874249) (lf 132506789388489) (lf 3178821)) (node (lf 57727112241161) (lf 53331750395921) (lf 62129856897071) (lf 3375473))) (node (node (node (lf 10000375941) (lf 136349911810076) (lf 10000375941) (lf 10000375941)) (lf 62125695672337) (lf 123709890928845) (lf 1720444884026638398)) (node (node (lf 46730922074131) (lf 1597519) (lf 46730922074131) (lf 46730922074131)) (lf 11732696719620923834398) (lf 129757943210148) (lf 3178785)) (node (node (lf 2886000675) (lf 136355548954736) (lf 2886000675) (lf 2886000675)) (lf 745549) (lf 7449960491) (lf 3342667)) (node (lf 8560118009301034123400) (lf 8265082710607389065360) (lf 62129856946257) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 136350717116456) (lf 40134926082057) (lf 40134926082057)) (lf 1080961229026295952) (lf 12913153249393756454942) (lf 9482770506747171700960)) (node (node (lf 50031738724379) (lf 17047249022) (lf 50031738724379) (lf 50031738724379)) (lf 1614019) (lf 1908841) (lf 3457321)) (node (lf 125905424130211) (lf 1679437) (lf 68727060930605) (lf 3211615)) (node (lf 129205167022243) (lf 120960776315076) (lf 8892402629997261095088) (lf 3506559))) (node (node (node (lf 112710479093893) (lf 138550008840236) (lf 112710479093893) (lf 112710479093893)) (lf 16711622825) (lf 141302345490653) (lf 3416479)) (node (node (lf 121506572181645) (lf 15302516836) (lf 121506572181645) (lf 121506572181645)) (lf 117111478853765) (lf 57731139051561) (lf 3359035)) (node (lf 56628003282983) (lf 14832738445) (lf 139104396091597) (lf 3506533)) (node (lf 1433647) (lf 136904298930389) (lf 206716307161192) (lf 10469212184)))) (node (node (node (node (lf 1597603) (lf 102265050841116) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 68725987057741) (lf 1144052859522465978)) (node (node (lf 82209907429036952849055752) (lf 1695808) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1423172670513840156) (lf 1876069) (lf 3227925)) (node (node (lf 35736342700049) (lf 136354475212896) (lf 35736342700049) (lf 35736342700049)) (lf 12101532530700077006856) (lf 128108474212521) (lf 3227975)) (node (lf 10920940892388331929636) (lf 62128917192721) (lf 69826438291503) (lf 3482023))) (node (node (node (lf 13221666949) (lf 102265856147496) (lf 13221666949) (lf 13221666949)) (lf 62126769446929) (lf 123709890863261) (lf 17114718399)) (node (node (lf 10182728842672787832836) (lf 15033172035) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 17114325167) (lf 1062977070777794724) (lf 3391779)) (node (node (lf 11476967587) (lf 139654620758136) (lf 11476967587) (lf 11476967587)) (lf 876611) (lf 1941739) (lf 3293521)) (node (lf 32438613270563) (lf 1744981) (lf 13577312605488510992432) (lf 3375485))) (node (node (node (lf 110510650499205) (lf 11543248940) (lf 110510650499205) (lf 110510650499205)) (lf 12416491669) (lf 17114603743) (lf 1157564758855909600)) (node (node (lf 14631010459) (lf 123158724870216) (lf 14631010459) (lf 14631010459)) (lf 55530505183301) (lf 57731273498665) (lf 3244331)) (node (lf 11611218085) (lf 5436448781) (lf 59930162339885) (lf 3342687)) (node (lf 7315267629) (lf 990910679573102740) (lf 974947) (lf 11274616839))) (node (node (node (lf 647185) (lf 13087752250) (lf 647185) (lf 647185)) (lf 3959840811) (lf 141302345474209) (lf 3547567)) (node (node (lf 990878240020267148) (lf 16643981391) (lf 990878240020267148) (lf 990878240020267148)) (lf 7822338331541218279556) (lf 66527500509225) (lf 3277117)) (node (lf 96218610196643) (lf 663631) (lf 139104127590573) (lf 3424615)) (node (lf 7449485359) (lf 1794139) (lf 141303956185305) (lf 524312)))) (node (node (node (node (lf 2483101701) (lf 109961632350236) (lf 2483101701) (lf 2483101701)) (lf 35737416622121) (lf 68725718556701) (lf 17249050861)) (node (node (lf 14026940553) (lf 15435874368) (lf 14026940553) (lf 14026940553)) (lf 35738356244527) (lf 59930162274341) (lf 3424537)) (node (node (lf 87046200935750735069642768) (lf 131956697071716) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8560262142083443769540) (lf 136904835670185) (lf 3424585)) (node (lf 10920940892388331913224) (lf 123709085556937) (lf 140203907735787) (lf 3391859))) (node (node (node (lf 319495) (lf 109962437656616) (lf 319495) (lf 319495)) (lf 132503030849709) (lf 139103053717661) (lf 141304359002337)) (node (node (lf 14295408773) (lf 15435874371) (lf 14295408773) (lf 14295408773)) (lf 35738356162593) (lf 108203214782563847118798886) (lf 3195173)) (node (lf 55528088969251) (lf 1794253) (lf 68727060930667) (lf 3473749)) (node (lf 10994736874783114616866) (lf 51132995510293) (lf 132507192107217) (lf 3473789))) (node (node (node (lf 109960827576452) (lf 11543371820) (lf 109960827576452) (lf 109960827576452)) (lf 1343636) (lf 53332690051153) (lf 3195139)) (node (node (lf 2214830101) (lf 136352864600136) (lf 2214830101) (lf 2214830101)) (lf 46734412128261) (lf 66527500755017) (lf 3522861)) (node (lf 125905424130181) (lf 7315628109) (lf 139104396091627) (lf 3473761)) (node (lf 130303739125901) (lf 14899937478) (lf 811059) (lf 1597447))) (node (node (node (lf 9961593105864873607174) (lf 116560715481146) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550758555) (lf 9445746397716005191888) (lf 3178765)) (node (node (lf 6375612447) (lf 17046683727) (lf 6375612447) (lf 6375612447)) (lf 1630279) (lf 128108608659625) (lf 3350935)) (node (lf 15503532199) (lf 1712335) (lf 8855504637150434525356) (lf 3391851)) (node (lf 7449468967) (lf 1810651) (lf 140754200232120) (lf 647192))))) (node (node (node (node (node (lf 286725) (lf 15435874328) (lf 286725) (lf 286725)) (lf 16040468655) (lf 68725987057755) (lf 2072795)) (node (node (lf 1187857) (lf 136351925076026) (lf 1187857) (lf 1187857)) (lf 3959791645) (lf 9445746396616225063072) (lf 3260687)) (node (node (lf 53328528793625) (lf 131955623329876) (lf 53328528793625) (lf 53328528793625)) (lf 1646665) (lf 136904835915945) (lf 3506497)) (node (lf 26940786663461) (lf 53331750395977) (lf 69826572574827) (lf 3285391))) (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (lf 62125695672361) (lf 139103053766869) (lf 1720444884563640414)) (node (node (lf 10109185075051814354963) (lf 13422362691) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 69823216705583) (lf 13134568226422339960868) (lf 3195163)) (node (node (lf 15033704592) (lf 136354877866086) (lf 15033704592) (lf 15033704592)) (lf 8560262142083443753096) (lf 7315742819) (lf 3244363)) (node (lf 6789194545579406164104) (lf 123709085524113) (lf 9372026984762365821102) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 125355600674856) (lf 22541666230281) (lf 22541666230281)) (lf 132503030800529) (lf 53332690034719) (lf 141304224751841)) (node (node (lf 153933775577096) (lf 16644595832) (lf 153933775577096) (lf 153933775577096)) (lf 581699) (lf 127558852591782) (lf 3375401)) (node (lf 10773348923200854310916) (lf 1925315) (lf 62129722662989) (lf 3440987)) (node (lf 129204227498147) (lf 1531274456545656852) (lf 141303419117745) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 126455380754476) (lf 95118293082253) (lf 95118293082253)) (lf 12752191654) (lf 1585320401457348640) (lf 3293443)) (node (node (lf 86322065875085) (lf 15033172047) (lf 86322065875085) (lf 86322065875085)) (lf 125907840344261) (lf 62129454227497) (lf 3227955)) (node (lf 1368103) (lf 15906480325) (lf 139104396091621) (lf 3391845)) (node (lf 1062946280693907596) (lf 16711950553) (lf 8523800679) (lf 16107044871)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046683672) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 53332555767885) (lf 2089147)) (node (node (lf 3288604689) (lf 1597504) (lf 3288604689) (lf 3288604689)) (lf 8389140525) (lf 7181492323) (lf 3490065)) (node (node (lf 53328528777241) (lf 125359358771296) (lf 53328528777241) (lf 53328528777241)) (lf 12101532530700077023300) (lf 132506789388457) (lf 3195205)) (node (lf 26940786647049) (lf 62128917192777) (lf 69826572574767) (lf 3408241))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (lf 35737416572945) (lf 139103322218709) (lf 17249067231)) (node (node (lf 15944596496389) (lf 1695939) (lf 15944596496389) (lf 15944596496389)) (lf 11732696719070832476190) (lf 1062977070777794724) (lf 3211553)) (node (node (lf 3422871587) (lf 138554572243056) (lf 3422871587) (lf 3422871587)) (lf 876621) (lf 7181459499) (lf 3178833)) (node (lf 8560118009301034107016) (lf 8855378520966094717072) (lf 62129856913457) (lf 3539321))) (node (node (node (lf 79791760533807327459983364) (lf 138549740404776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3959840803) (lf 12913288357382577569822) (lf 1157564759124410608)) (node (node (lf 10404224882845128286226) (lf 13422420040) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1630403) (lf 62129454243941) (lf 3506473)) (node (lf 11611185315) (lf 5436448837) (lf 62129722466349) (lf 3244383)) (node (lf 1053944579064422562) (lf 120960776315028) (lf 9445818464107209818288) (lf 3539327))) (node (node (node (lf 112711552966797) (lf 139649520484396) (lf 112711552966797) (lf 112711552966797)) (lf 16711622825) (lf 141302345490593) (lf 3449251)) (node (node (lf 720662262378037388) (lf 15436734566) (lf 720662262378037388) (lf 720662262378037388)) (lf 125907571875973) (lf 66528037642313) (lf 3178813)) (node (lf 10846892702916925472774) (lf 15906480269) (lf 139104396091565) (lf 3539301)) (node (lf 3288719403) (lf 136903762026697) (lf 25233924214) (lf 11274616856)))) (node (node (node (node (lf 13020446852) (lf 10469507100) (lf 13020446852) (lf 13020446852)) (lf 26941189365801) (lf 53332555702301) (lf 2072701)) (node (node (lf 10805715085) (lf 14227767360) (lf 10805715085) (lf 10805715085)) (lf 1423205655862673436) (lf 59930162520133) (lf 3277077)) (node (node (lf 53328528744465) (lf 138553498501216) (lf 53328528744465) (lf 53328528744465)) (lf 128106595147973) (lf 136905372803273) (lf 3342663)) (node (lf 89464347790445215167578120) (lf 101553310987325458780586000) (lf 110620845065368920025317422) (lf 3506545))) (node (node (node (lf 13221798021) (lf 11274813480) (lf 13221798021) (lf 13221798021)) (lf 91882494582086001678942224) (lf 139103322218653) (lf 1153061708313116862)) (node (node (lf 10537312389) (lf 15033983072) (lf 10537312389) (lf 10537312389)) (lf 139650796044462) (lf 1892455) (lf 3457315)) (node (node (lf 93469629776035) (lf 139654889193596) (lf 93469629776035) (lf 93469629776035)) (lf 12175328519692063703106) (lf 16040943787) (lf 3342673)) (node (lf 58826892337187) (lf 51132995625029) (lf 13577312605488242360368) (lf 3391869))) (node (node (node (lf 110512261111941) (lf 11543273516) (lf 110512261111941) (lf 110512261111941)) (lf 1507492) (lf 17114587355) (lf 1157563659344281824)) (node (node (lf 14631256219) (lf 125357748158536) (lf 14631256219) (lf 14631256219)) (lf 55531042054213) (lf 66528037642343) (lf 3260715)) (node (lf 125905692598437) (lf 6241755205) (lf 110016382146554406048989228) (lf 3375457)) (node (lf 7315234853) (lf 1827033) (lf 974931) (lf 11543085063))) (node (node (node (lf 385055) (lf 109963645616186) (lf 385055) (lf 385055)) (lf 11584834533905444192282) (lf 123709622460577) (lf 3178761)) (node (node (lf 990879889489035404) (lf 16644694136) (lf 990879889489035404) (lf 990879889489035404)) (lf 8412634141899923931268) (lf 132506789404901) (lf 3326269)) (node (lf 11342766243) (lf 647239) (lf 130307497500845) (lf 3457383)) (node (lf 4228243499) (lf 6376104027) (lf 141303956185273) (lf 548888)))) (node (node (node (node (lf 4630585349) (lf 10469629980) (lf 4630585349) (lf 4630585349)) (lf 62125695688745) (lf 105181121531399715726917660) (lf 17249050845)) (node (node (lf 11879587985) (lf 16107044928) (lf 11879587985) (lf 11879587985)) (lf 35738356244511) (lf 13134568226422340206660) (lf 3473689)) (node (node (lf 87046201075363972919820304) (lf 136354743648356) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 7969930299079227113608) (lf 8855486620552901755048) (lf 3457353)) (node (lf 101716705222823) (lf 132505178579145) (lf 140203907735783) (lf 3473779))) (node (node (node (lf 581639) (lf 11274936360) (lf 581639) (lf 581639)) (lf 132503030849705) (lf 139103053652125) (lf 141304358969585)) (node (node (lf 116558702747780) (lf 15436636262) (lf 116558702747780) (lf 116558702747780)) (lf 4362477601) (lf 108203214755541699262988326) (lf 3211559)) (node (lf 24741763391493) (lf 1925325) (lf 62129722712109) (lf 3490133)) (node (lf 10994736881380318601250) (lf 1531274456545771588) (lf 141303419363561) (lf 3506557))) (node (node (node (lf 109962438189188) (lf 13892943916) (lf 109962438189188) (lf 109962438189188)) (lf 12349374612) (lf 53332690051105) (lf 3227907)) (node (node (lf 6241361941) (lf 138551887888456) (lf 6241361941) (lf 6241361941)) (lf 55531042021381) (lf 66527500754985) (lf 3359023)) (node (lf 11611185285) (lf 14027432133) (lf 132507057873069) (lf 3490145)) (node (lf 130304007577765) (lf 15101272277) (lf 679987) (lf 1695751))) (node (node (node (lf 1433745) (lf 123157785346106) (lf 1433745) (lf 1433745)) (lf 104466155389082) (lf 8302034753247350751392) (lf 3260685)) (node (node (lf 6375858207) (lf 17047347326) (lf 6375858207) (lf 6375858207)) (lf 12027628456416746422278) (lf 136905372803303) (lf 3375425)) (node (lf 11745419427) (lf 1695943) (lf 9298240007368015970476) (lf 3441003)) (node (lf 7449600047) (lf 1827035) (lf 136904768684216) (lf 1695768))))) (node (node (node (node (node (lf 155655) (lf 16107044888) (lf 155655) (lf 155655)) (lf 12819226795) (lf 53332555816989) (lf 2072763)) (node (node (lf 2214731785) (lf 138550948364346) (lf 2214731785) (lf 2214731785)) (lf 8389091373) (lf 6913040483) (lf 3293455)) (node (node (lf 53330676293663) (lf 136353669906516) (lf 53330676293663) (lf 53330676293663)) (lf 44535120453641) (lf 128108608430249) (lf 3522881)) (node (lf 22542605918217) (lf 62127843418185) (lf 62129856929839) (lf 3309935))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 35737416605713) (lf 121510733455517) (lf 1720444884563640382)) (node (node (lf 1220629) (lf 13423370312) (lf 1220629) (lf 1220629)) (lf 69823216705567) (lf 130307766132901) (lf 3244315)) (node (node (lf 1335331) (lf 138553901154406) (lf 1335331) (lf 1335331)) (lf 647245) (lf 7315742763) (lf 3260747)) (node (lf 8560118009301034123428) (lf 132505178546321) (lf 9372022478413690945710) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 126455112319016) (lf 40133852274697) (lf 40133852274697)) (lf 797232803100295312) (lf 69825498701855) (lf 141304224686305)) (node (node (lf 1261025489527668744) (lf 16912449603) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 680003) (lf 1071984270166769830) (lf 3408169)) (node (lf 95119098552483) (lf 1925339) (lf 62129722662957) (lf 3178845)) (node (lf 129205167038635) (lf 119311307415701) (lf 9445818464107210014928) (lf 3441023))) (node (node (node (lf 112710479126669) (lf 131952938975276) (lf 112710479126669) (lf 112710479126669)) (lf 1515689) (lf 1585320401457250336) (lf 3326211)) (node (node (lf 121506572230797) (lf 15034081376) (lf 121506572230797) (lf 121506572230797)) (lf 112713432342661) (lf 66527500738633) (lf 3277107)) (node (lf 25841275035683) (lf 13758931085) (lf 132507057823949) (lf 3424613)) (node (lf 1062944631225090188) (lf 16711885001) (lf 2039929) (lf 16643981319)))) (node (node (node (node (lf 1335429) (lf 92369446043676) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 68725987057749) (lf 1925307)) (node (node (lf 5436088337) (lf 13422362688) (lf 5436088337) (lf 5436088337)) (lf 8389140509) (lf 6913024035) (lf 3391763)) (node (node (lf 35736342732817) (lf 126458870415456) (lf 35736342732817) (lf 35736342732817)) (lf 12101532526851584983048) (lf 136904835899593) (lf 3227973)) (node (lf 57727649128457) (lf 53331750363153) (lf 69826438324327) (lf 3441009))) (node (node (node (lf 13221601413) (lf 139648446742556) (lf 13221601413) (lf 13221601413)) (lf 62126769446953) (lf 123709890928797) (lf 17249067199)) (node (node (lf 46731190542357) (lf 14227767363) (lf 46731190542357) (lf 46731190542357)) (lf 12819325103) (lf 127558718357668) (lf 3326241)) (node (node (lf 87650737709102135901454371) (lf 139654083887216) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 745551) (lf 13355938164705535475754) (lf 3211601)) (node (lf 1400875) (lf 6107603027) (lf 62129856716849) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 139649252048936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3959840787) (lf 15101321435) (lf 1157564759124410592)) (node (node (lf 10404368998033204142098) (lf 13893173320) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1613893) (lf 66527500755045) (lf 3522857)) (node (lf 125905692565667) (lf 6241787981) (lf 68726792429645) (lf 3277151)) (node (lf 1417261) (lf 118761551593620) (lf 9445818464106941382832) (lf 196615))) (node (node (node (lf 918828891648401540) (lf 12482773050) (lf 918828891648401540) (lf 918828891648401540)) (lf 1531963) (lf 141302345474265) (lf 3482023)) (node (node (lf 990879889489084564) (lf 16107044943) (lf 990879889489084564) (lf 990879889489084564)) (lf 125908377247941) (lf 66528037642281) (lf 3195197)) (node (lf 10847144907794660253702) (lf 8707854109071898083468) (lf 132507057627309) (lf 3359079)) (node (lf 3288719399) (lf 136904298930377) (lf 206716307161192) (lf 11543085080)))) (node (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 35737416622125) (lf 68725987057693) (lf 8389501021)) (node (node (lf 10805715081) (lf 15033172032) (lf 10805715081) (lf 10805715081)) (lf 1423205656265326620) (lf 55531981545509) (lf 3375385)) (node (node (lf 53330676293657) (lf 139653010145376) (lf 53330676293657) (lf 53330676293657)) (lf 128107668906181) (lf 136905372803241) (lf 3375433)) (node (lf 10920940888539839889416) (lf 101553901283135817486237712) (lf 110621361574202983892762670) (lf 3539313))) (node (node (node (lf 7231862348606289805445) (lf 11274838056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 91882494649641645491191824) (lf 139103053717709) (lf 141304359002361)) (node (node (lf 117108525670533) (lf 15301640259) (lf 117108525670533) (lf 117108525670533)) (lf 4362592305) (lf 61029808136231) (lf 3522851)) (node (lf 1351717) (lf 1695949) (lf 1941613) (lf 3391829)) (node (lf 32438747488291) (lf 51132995624981) (lf 13577312604388730732592) (lf 3416479))) (node (node (node (lf 110512261177481) (lf 13087637548) (lf 110512261177481) (lf 110512261177481)) (lf 1507476) (lf 1144037465621479630) (lf 3162371)) (node (node (lf 1286173) (lf 126457259802696) (lf 1286173) (lf 1286173)) (lf 46734143692805) (lf 62129454243913) (lf 3309867)) (node (lf 11342749829) (lf 7315497029) (lf 110016824881924623630434348) (lf 3408225)) (node (lf 90673421184014633310388236) (lf 1777863) (lf 974899) (lf 12482723847))) (node (node (node (lf 647199) (lf 12482895930) (lf 647199) (lf 647199)) (lf 12819325099) (lf 141302345441441) (lf 3227913)) (node (node (lf 2214846491) (lf 16912449615) (lf 2214846491) (lf 2214846491)) (lf 8412670170696942895236) (lf 136904835916005) (lf 3277119)) (node (lf 127004935774371) (lf 778319) (lf 139104127393965) (lf 3506535)) (node (lf 7449468971) (lf 12765570287955625000986) (lf 140754200363224) (lf 1597464)))) (node (node (node (node (lf 2483200005) (lf 13892812828) (lf 2483200005) (lf 2483200005)) (lf 62126769446959) (lf 123709890978005) (lf 140754468831452)) (node (node (lf 14027071633) (lf 16643981376) (lf 14027071633) (lf 14027071633)) (lf 69823350956091) (lf 13134568226422340206628) (lf 3490073)) (node (node (lf 123705863938193) (lf 138553766936676) (lf 123705863938193) (lf 123705863938193)) (lf 8560226109437932765320) (lf 9150634525732254580904) (lf 3490121)) (node (lf 128105521160359) (lf 132506252353741) (lf 132507192058031) (lf 3252619))) (node (node (node (lf 1122313) (lf 13892911144) (lf 1122313) (lf 1122313)) (lf 97318390276241) (lf 9298167940976811278492) (lf 141304358969569)) (node (node (lf 18143619751945) (lf 16107044931) (lf 18143619751945) (lf 18143619751945)) (lf 1441187619047604256) (lf 108203214782563847118569510) (lf 3227943)) (node (lf 55528357437477) (lf 1794255) (lf 68726792478821) (lf 3539285)) (node (lf 96218878664867) (lf 1531274456545771540) (lf 141303419347177) (lf 3539325))) (node (node (node (lf 1155085) (lf 116559775957036) (lf 1155085) (lf 1155085)) (lf 1564857) (lf 53332689952801) (lf 3252619)) (node (node (lf 88521223397525) (lf 139651399532616) (lf 88521223397525) (lf 88521223397525)) (lf 97926090784102505085681668) (lf 57731273269289) (lf 3178801)) (node (lf 15369347237) (lf 14832771277) (lf 139104127639781) (lf 3514795)) (node (lf 130303739076749) (lf 14564368585) (lf 1666396739890462770) (lf 14227767303))) (node (node (node (lf 1695889) (lf 125356808634426) (lf 1695889) (lf 1695889)) (lf 4362559533) (lf 9445746397716005191840) (lf 3162383)) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (lf 12027736546106338197510) (lf 132506789404873) (lf 3408193)) (node (lf 15503515811) (lf 1827023) (lf 9298226494919463764140) (lf 3178861)) (node (lf 91277957943850287122169894) (lf 1794203) (lf 1153058409375531192) (lf 14227767320))))))
set_option maxRecDepth 524288 in
private def p2461461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cac19a469f8d3e272c2f64ab584da17f2559c5fd0bf61454328494987be0f323dac7b5129217b229ac5350b952ac61c685f10cdb19b43d24aaf8eb211a2556c58312992aae246848f12992aa620783be94d70b545354aa7859e14dc2584aa587ca17ea551c1690979251e4a3807a8ed31da424e4aa1821a11a24e8c6190ed327443b4469b8f4e1a6a350c0c70ce719cc3504a9f87c20f32340c68100f52a660538a389523121c25c49e98172095a4e9c0d501e124e628185f68db32a6436c86011146232c47e89e90c0e2224301882f1272187c2bb8a908db318044e9861b0db2095254ec06d03cd274e30088cb1146181c444827f10da05340ae80148d97274c3654a9b80da2982337c66f0d952a1e54382569533180445186070502222254bc07b0e5a1ebc33f4a958a362a4e1f385fc952309fc4364a8f84ce2a360bd82649517054c39b493d919624f2544c5e9138a284a543c03101792a161f385fa8d931e9c3644a8382b21cda540c15f04b529fe1b384b08db31b6412d4a7d89ea12aa53dc0af14ad29e64c484688ce3059434f81990ce21b3253bc64312d125560cd82bf12aa1b2253ac38d022e0c4c15f8a7392aa1c6a528c04b03351d961c684688e4b1c9419a473784ce0952335c7370cd61e8c3b2873b0cde1da452884a08ecb0f042ea85e88e6f1cdc3b28a5c94e3261c52c4a6f8d961e4c34e46c7937e1b1a536c13704a929ae243849c949b180c30085f9098213143218a4c94d30b5427184a494cf05940c94a65807e066a531c1170181298606a80f294bf151c24f4a5d894217641e04a5b87ce17da52cc2d50789295e0868a5294ab0b3c1e24a538096031a528c5d30bdd293e2f18928949b08342d24a4b89f612aa524c5e309b617ba523c5770c3d29160ba826494870bbc2584727827a066a331c3350cc61c9a520c06d03d128fe17183df07951b66302861513da035430e88cb11fa27a4129880d014e099c1308269109e228c4998a3f0db2005405a8a408db3029c4068a3f026a06bc36c8a41905e28f60858a388db328fc05385f114721e8c07f81170cd603c448b86d900da0d9c323886d096224bc1108a3d124128fe26584e90956248251ec05f00da21b409f854703ad28ee02585f1146a030a51cc5f1146f030451ac7ab14671d7c34f4a3185da12ba512ca2502b606a425584af06ca00a41794a2f89e20e341884a2d860213e426240d384fa1844069472187120e4c19a80610e421ebc33d42ad80f60ab437bc6850f0a1bda515c15b035128a617783ca944f0ba427c84ae944b056c17884ae9447178c2f64a218bc217b211ec23d0105287e2ac84a89437287c50d8828943f17c426584ef09aa13b44078827103625e61808978943717c450d881b0bda132c2f085e3105e209c2ce8a1d8602130250dc5f1099613cc26d880f104e17b42f0882f0b3a05ec2614a1987b20c7250bc2e3079528562f085ea8cb3196439083349427121c24f4a118466283e1c985b6941b022404382be9417148c294849c94130c3c045830c940f121c2f284ba940b175c3144a0389e617c2500c9050c8e23fa4ffc7b90e731e9c39c49fd85d212a24fdc5890b6127e64e085b693ef1c8c19a49f582b2096a4f9c27f110d27c648a828d10c114b6296827493df10ec1e649ed8c0e183449a49eb8a2a17da4f4c6030c0a0d224f3c82d0c0220ba4eac9d513991ece3e087b29333103c234476f93321dba4f2c6370bed278e0e181e293c309040aa81ac93bf053412d49dd82be276e2b984aa93b3053412a49d78aca12aa4eac7690bd6274e33787a893a31e4c3dd49cf85d212ba4e6c487099e12824e5c6710f5527263b487930e75080e1018082938f0dec1be8322938b25243b249c38b6e12944e0c78d137f1edc3b249ab935626d24dec14904a919b6234866d0eb126ee27085eb1373255c15f49b7860213124dac41107891a963d886a4930f11a44c38736935726ac2f749b393560f124d8c85304822272368c7b10da126be17284b0935b0f044d5c9510f4526a626785ea916322c400a49a789aa17aa3b3c7a70ecd26964398014934718ec44b46d58f0a1b524d0c2690bf517fe13685110bfd267e380866d0d3603024cec7c10ea9266e253825493331f0c3c5499780f60cd434087b10e452656134899387c217ea4c8c2cf079d263e21783cc931b14242fb498b885a0f324c4c7050ebb1d7c3ae49878f6e1d5a4c2c9630f19260e3e0878a8ee71e9c3b949818822044423247c18f861f0249ec93d04a925fe3d387a492fb13ec261497b8b1216ca4bcc17b098925de219842306911e663cc85de92eb00fc062467580f6013c33f87af0ce925ce05c825a92e301940f446898e2a19a603d86690d1125be16783c092db15a40af84aa92d7029c12b473d8ce21cf24b4c51712b9259e063803f014125960f481e5026607324b1c7b70f6925861d4848092bf09a42fc495d84da17e24adc7c30edd256628b85f892af1e944aac7a70e01197e006807b0cb61ec4340465d801a197c32e49538f261da2383c6730e0d25463db8736929f029c12d494d801a0cd432e879f0e49252e3da89498f6e1e8a4a3c67f0f5e1b7a4a2c15302be147a4a1c15304a92506304860b069124fe08f8082927b05240ab801492770b541de4345868a005249cc429087a0d2249bc2e90795) (ReplayFast.packedGroup 6 0x296452e83c105fe100c20687630baa1c443e0862716cf16143864b6584d21ff45b1c4f7149b17f41eb84f704d229325b0c6e70e3a2d7e2db85b50a6e160425484c1059e0bec1864b5d87ce2d6e28185fc96b317942c4862696af09fc5aac7ef04aa05345a9c15d0f212d4638d878e969f13ac16a8a5c955f00445574b4d8ada187a45ec01111792c4e47a8b12969714dc30f4b13964a2c4a5a4c07b0d0a1b5c35481bb019e09d25a3c443088e265a5a2c045022a031a5a1c04b09e2066a5a0c1b3091e1a3a465c8e3164a232a59fc85d10ce15ac58fc011163d2cf61d883be967718dc4514b39802600443be4b378c0a187c2bb856311262c94009877c966b02d43c24b0d90f22c32599c54714d12cc6025822f09e229d2597c62704ea07dc295807b0f0e1652586cb2516192c465928b10965b276400a4b2b93b21e6a594c389132d2c9e2758b04964b187c30186050aee004258ec71b0eba2c72591c64309fa17e2590c11716392c7e0098744963b012c278838d14a62c6e18983bb08d12c6613f886110ce045c11782be962f1b1c0cd4b15826e253a45ac10d082222d453d4b138c3e180c302857711792c4630f86030c0a15dc587c0130f212c3630f86030c0a15dc557c013134928ee00987789433298c46949f7809628ba465c61f0c0618142bb88c9802622c2462c74f0895230623484670806113245ec0130f0922e63228896916b0e3434d8aae915b08942db48ab86ea1a2417f48a7914e204413f8812914f0a041458850911b13f42fb4857827e066a41cc90d09d2210a32fc2c10e66197a40cc57903d11fde30780128fb7286423e47c388fe11f41d1864c83b3076c0ec80368f6f0da41b283d08f63014405047af89121e623d3c48b0f311e7e16583d08f3b07040e1874101050d262798a3a86070df418142ff86ea0bfa17ec37505f90bfe16282fe85fb0b1417e401380260d22008c0110691005646080148f3722d400a4793919200523c8c7f700291e1646280148efb223400a477b917a00523bcc81900291dd645c80148ebf232c00a4751907200523a2c85700291d0e45380148e8322b400a47339156005237dc7db00290d0e1a18014859b0b3400a42c18582005219cc33900290b2e16580148ccf1bec33346f58df61bd2371c6fb0dc51b0e37d86c28d5f1bec35746798df619e219ac751066901ee3a8807a801b1d4400647298ea21cca330c7850cc119f63c2867c8d631e7c35846bf8f3e1afa349c79f0d251c4e3cf87128e1b1ec44fb465b8f62196a384c7b10e191bbe3d886ee8cff1ebc33f46a38f5e1a8a097c709025d1b3e38486ce8db71c2436d471b8f4e1c6a372c7b70dc91ade3db86b68d671edc359468b8f6e1a2a343c7b70d0d02963af80a48d071d7c341471f8ebe1c7a346c7930d191c763c987908dd31e4c3ba46e78f261c7236ec7c30db91ad63e186b483ff1f0c0ff468f8f861a3a2efc79d0bbd1b963cd85de8a5f1df429746dd8ef214ba35bc77b0a5d0fde3a283f68d6b1d041fb46b38e860fda19ac7290669094637482508d631b9412846918dce09420ffc6dd03fd04be35b812e8d1f1ac4097468d8d6a04ba345c6b3025d029634880a48d0f1a3c05240938d16024a341c68d012501ee343807a8cff19fc03d46658d0601ea006c66500191986330800c8ccf199c006472186e61c82512c01114491c8e1bc872295570b245554ab189da2ac233ac0390ce926a62f189a895831464560487390f221ca509c4cf1425278628689e082e300ec0b8416d807605b20b7c03b02dd0e5e1b9839685c30b0c170459586f216522cbc3790b2d11361bb844c88970ddc22542df85860b7a027c039009d013601c804c85ff00f417f42fd807a0bf21cac37307290e661b9839885e70b2c17943ad86f60eb21d5c37b0755168e1c085a288af0dfc22b42f585960bd217bc2cb05ed16961c085a48b4f0e042d34303859a0c0a585c589090e12ea584c15510fd2c1e29186248d0b1a1403d46f78c4e16cc10e86250b6603f411882a98dee0aa232dc65b00192c1616a830e960713a4277891a9603022c0cd4aff8b6216dc2c28231132d2bf60e281e28f6b103c3da4afb8f52254c25246eb8f861baa101c09d04052be62f087b58f6a186257bc45309012bd627985ee95e70f8c23d47998f861e623c1c1c502691c8e19a85950e461ec43c14af18f821e82577c44107b52bb61b4836b03c92bae43c808295d3183c43749a7942a252e4a5861886bf0d7c1b485cc847f178c4d34239847208fc0414ae7848608ec0414ae58ad212ca571c4e70bdd2b8631386190b0214dc2e64adf95ae0ef256ec07b0cfe1ebc35544ad8ad212b256dc6bd0d771ec435d46f78dee01ea342c7850d0925de2b785cc85f30b2c17c487390e625dc4094ad98b3615742e64323807e0c8a56bc5d907721282256c15509592b561c0837d098d2b4e2c0862695a30fe41ed4a4f8bc2293a567cacf09e6136c4234acf9076137446b4acd8566020a565c38106f6173a564c38d0b6d2b1e27785ea9457142c254405580aa28aa4a0c60d10e62502562c14703860782561c1c302692b06122805703552afe27f84c2957b1ee430c46578f5e195c006470f8f3e1c3a55dc4e10bd11e963d287a70f1d2ae627c84c08cef1e7c33b4ab78b3a13024e5c26d04b91b164ad86c48e57)) (q (ReplayFast.packedGroup 6 0xd24447404380862f644254bdf859e00da5e9c83f17a52f7607a89df00d21d425edc26915092f66419883517af09a413f8b6f04ae20c401889d90ea12f562a2872497a700440098750979b0a7c5ac40438086221c5e6893097a3145452d4b69821a10441c68b6896fb2df42da4bcf87ca2452538c38d14e12f365e588a096b70fbc5ad4bcb84fe2f265b78bc790d62f160ae8bc3829a1e4a5e0c257026200c43c94bbf82c205443c94ba18d7e05c2021c04317412ef62c485e50c492eee18084c89773119c2d7862a976f14e4244849e976b0ebc20183be976716d422f862a9763161429c85b2975f0a9c3144a2b85ca28aa5d6c8f50c3e156c2b5860511792e865d0889e97570b9427c84a897530c0c1f88b8097432214465888517422e9e140882a974323d45d04ba580ca01625d1c9830b652e863018605117a2e7e03689d2919709fc43444a782c205443c240438086129a464c0111191129e3ff887b173e129c465827f10bd2e7e13486450c6e190c44a88ff1216241408b829f045e0afc37e87010f821a6c3648b5912062d74468804b09e22cb25cec04b01852e6e30f853712f725ec36c4b3991262ce25ccc3e5112d28ee0088a3a972f15b42b1857711e21814592801300292e5601c80c2972728cc0604b918ae612a42558035029e1df25c7c7c116b12866265850f09ee21d4440858916391b3615082a30cc9010e3668a1900852e361cb86590e5929ee0578411171a29ea021c043094d22e618784a10af726fc38c44a784d217e459b861f16de095c2bd855b0ad61814253803102c6224c00940439172010a5c6c69912a2296245cc2690bf60f9430f86010c06181445c8879110615ac55748b9917215b413f8b3e94331b3450c85a9166e15ea5c4c6cf0ce62cb2350c6a10ec115ee13485f90c3e2dbc12b86030c0a129c018857b06da274c05e4a19808628645c44b8b87ce21d25c4c2690bf217ec1f283e710fa21d4526829904ca2c3430f8b6f04ae129c098803102c5286650c8042970f04fc24f4b2d833604dc12c8b2b814e030a58cc2d50625297e08b810b1045286611785a90db20a7c1348b6f0bf617e412b813707ca0f9c26580a70062297c380869b0d92066c0258a1894bf0afc58c8117165529361178117149a0afa366c0430c8a18dc32186cd110622e644e892f053e297c46c826916ba2a4c491891b090e17942698911053e09a43f288ef117e2dbc12b8137014e00c445c86fd0dfe1c043e08951137e1a6c314862714ba127c5a2858f0b260d5c5a34a5f9222045c1348b6f04ae029c0188a5314661c1445ccb2d16311b3602186cd10de191443e811704d208bc31b88891172220426c8589163a21d45498a5f10fd2e0e4df849e94bf2204243826916de095c09b80a70062298c4d2869913b226fc52f8850963b0e342da87970f1e1e543398b1c917321bc43e811704d208bc5ae8875149a0afc14c826516de095c0bf803113491b3602186cd1172226c26c8b7f170622625c2c9c10b652e0e59d858904d22dbc12b8137014e00c45c18b5905320994098877c9707121c59d85e50c6e19143e287c912a226fc3748a5d09720b5417d888f07ce18145c0c45707b52dfe5bd8b6e96d32da42da4b7d8eba1e525bdc15102c21df25b1c0af08220efa45ccb7304d22d7445c804b111d22e645c826916ba223c1c684f116c6226416a83130e3225444df8257014e29725b1c26911262d8a366c6cd00852dd627b84aa96bf05845184b2184d217f2366c6cd16420a7c36c4b2184d208bc31b864516ea1bf438087c10d362c845ac8b79122d2c865bc890e9527143c54946cd96e61b32526c7050eba1c0438d869b16411b36526822f0c6e19143668b5f0bea140c46988df022e0a7c15f87010d362de612b8b77814e298a5afcb7116bd1b3611786370c8a012c278819b0d9a19bc519871f0eba1c0c5ba829f1642245a5bac6430c8a2c6415f8281022e208c1348b2b016a095a5b8c26916b92d7e11788d311be23541348117053e13942fe82bf0e021b240c9816504ca0f5c15a820f098d29365b88a4d16be2dce09b8b6e96e32d741308a2c949b13dc467826914992dbe134825496bf13dc11786430c6e191402584f103361b3433786c90e3e1c0c3c78b5f071a245c134829f16322db60af825496d71304262820d0b49270e1128547071a270a5b2c2d509412d56201840d0e552d2e2b2861e80871fc45aa804293370e0c240404384d217e426585fb07ca0f9c40087f91336201c27e8509100a200c16a848714da12843b1876b0f821c7c39e875d0fe6132c3fd87cf0fea1b6414f85e50c52189c2c9858f00861a561c78385168d010e22382d5062601240218685168e1a542068a59077a11a41d881110165266e13485fb07ce1fe41f288010bf2132c1c68b651696200c4cd861e96d31e543ae846896972d2c53685b7138229a25b2c225045e2cdc3f74b558fe218dc3f9880d053e190c31b864504d22d545368b6496ab1fcc403822f101a2004134858909b22d643e4871d0b6a16cc1c687f907ce17f428788030a8e2d525b2c26912d6191440082690c6e190c4028b5d0ff2201c1c684f10fe608bc40687fb0f9e1fd45b2880305aa2da43ca876b0f9616dc2da8a5d0942148c2a2858d0e76174c3738629062601245a34b6985aa0e3438f873d061a) (ReplayFast.packedGroup 6 0x118627785f10f5a19cc0d980c1022e118261bcb3710a528f6112822f10a504be021812f147a21ba61ac13b093d307605a89a4947b1fc436c8a3d014e02bc60e8812947b28843d68673147a220c3238a6310f930ce3028aae947b28843d68673184a1e8c4a887a10f82178431088770fae179c2d4865308b228f446281030c52189c2c68296985f0a5c3144a3d845e13bc51087ad0ce630943d4871d0f46254436787a10f8221dc3eb82a105461b343878c2f147a21e429b86050c062abc1a587d710ee1a0427785e110e2204c14b86250b0a1c341d783c1059e07dc5cf88510a8e21fc17084b1026e2d0a617c2a1045e16dc2d98b070b12102a612c0450b8b044c063440b854608bc36686690d7e1cd41ca804b1686102c0cc412f808604bc2e287f2961f1ff43018605161d2d9e2db8b6707261a022e2c6d90bc20a7c61288070bda1e843d687a30f821c1c4a8862904fe1fbc14087eb186a0a043f5856d0b8a084c30186050ffa2d5c0c58c2f01e92d5e0a68a41002517162b686050c06191c40082bf16ae044422e87eb078a0b3c61987fd0316094c009806d148217141b74c258db2178431087fb0f9e179c2d484ef045e194c2f584590f421f045e68be704fe1fbc14087eb184a30d60538c3381ea277c617c25b005a1e42612c29f0bc217ac3d687070f421f0415f80fb0c521e8c4a886cf17fe0a5c2258a0d0e9a066c0cc86bf081704a40b8435997fe0efc2058358982f09fc3f7401b8326006c0cc418b816a1e42097c043025e029c05780ab0162305c36c85e10bda1e843d687c10d9e309412d8c2f04fe062a617cc2f0c8e219c4ef8c3182ba0052617c861185b277c615c15d0f3530a60cd80bf057d309605384ef184a01141188c08984b17845f384ef17da029c60f8c25044a0a9e40a888b04b61f6407a8137005a064c613865b0d7a1a040b882a716b1309e093877c983f13bc053829f045e096c4628137017e066a60bc6d9182e307a612c81504b6214c07a802d13be1df2611c1f30c4d30860258196983f02bc0538815183b03bc60dc60501a930662018464982f17842f687a10f822fb45d787ad0ce61c1c05580af053e045c3148c05118a0afc221821b182a1a0435280cf182e063c0624c178f822fb460a86650e2601ec3c386810c4e256c37580b101560314025818905fa305c32d82c9066612f42ca4c1797da0934597848f0979305601c80c497f72fec3404c0f888a1192604c19b180304dc12d4bf5872e11a2097c043025e1b624d1c9a311452f861b983790b692e4614e810311892c1e1a7834d07892ae633980c0937315cc48d48c589de08bc4dc85f08f4f25fc2f8452d8dd614b43cc470b8e561964333870b049a1e9c170474985360afa376c5ed0d571eb43398a628d4f0dcc1bb84668d470d5c1e241f78082008c0cd412f8bc217b43d087ad0f461bac3e087070ce625445f68b95180e2bfc097829f0c52189c602828117fe07dc53182970b261644225874b0d4a1c3420585dd07623022205c3bf06aa0f021acc6630e92107214bcbff180107de2f08bed0c42179c2d48be70ca61a1422c88c4825f04bc0d9c5e10bda1eb43398bf2825f102c097818b912e191c44e412f8bc217b43d68673018217842f687a312a22ed457f87a10f821eb43398c07172a2fb436d86eb021a04bc15286290c4e11742c981f70b2207cc1e283bf0bba0ec459780cf0d4e1aa435186630dda0b6c1ac8357052e197409c81d6825f17842f687a312a22bfc3d087c10f5a19cc6038b9517da1a0409785dd049a093c1df83c10cb6103416b82dd181d04be2f085ed0f421f043d68673180e2fb45ca86810cfe1bb436f810d0f4625445da8aff137e1aac2ec83b10692030c020865b17ea223c09784cb09d2062c44c868b172206cc429412f97ea2bfc36786b5025e0a5c0b28169113628b444c8a5d05b2127c2a0870c8d6b06cc095823703251aae5da8aff0f822fb41df8799081a117438685290c49102e2778b07147217842f687a10f821eb43398c0717da2e545f386850e9e19fc3558681023a17842f687a10f4625444df87ad0ce62e5457f87c117da13bc0658be11132301c55c40cb875e032c2058bff0d692ae62f085ed0f421f0422583490c4a223c2c0858911360c0455c4be997fe112a583c5e10bda1eb4339846101812bfe16382c30781118608685e10bda1eb43398b950f421f046038bed17ce19fc37687a90e3a1e8c4a88bb509de1a0423082c717d20a5a230cbb517da0efc1e0840d08c211741618aff160e1c32609c11709de28e2608c8e50c8e23ba607cb950cfe1c2c17080410185303645186391139302e3a5844a9813033c5974c0781f60302602c22d02260afa601c1030181300634288c497ff0ebc1fa83be97fb011408a80c497f32fe405580b117f72fac32d4bf9976a2f82341c1150d052fde1d7840308861ad25fac139052d2fce02280c297e319fc340870b0cb60ec41df83c106aa0b8207dc0f901f618a25f7cadd02392fb61bc83770c491a0e022823107261a0a5f5c24d17d52ebe2238bae97d704ec2458ad70f312fa61128b670a7a15343864b678b6e16cc1c48b6697cf0a945f2c58d0c4d2f865f085dd049a093c1e082dd0cb52f8624b8bb717c2297224bc13b0282196c1d88799092e0f025f1cbb7094a2f8616c870c97b3))) (q (q (ReplayFast.packedGroup 6 0x86c0fd87490332245402584810746237209ec7a312a21e843e0829f0c521eb43398c2514c60a5a001c043025e24244058887003617c402f88f9126a1aac48a8af7123e000c0f5828104fe20b4435856902be2e4412d8481016a0e8c1cf82f30961000e484880b0be21eb448f87a312a219cc36787a10dd623dc3f48359002e0104063810b105a000c109822110d615a40af8a4112da12c4002c50b05e5000e02080c70216000c0028c250cfe1d1c0fb819b07820f1409e85dd075e107415c832d16910d66484880b0be21e8c4a887ad0ce6309448f835904260884631886b0ad2057c0f4802b017a247c0af81e9005623dc46387e9121229043c9812717e212c418282f286b3202c2f887ad0ce630943d189510d9e0a04416835911ee1fa433f86b9123e202c46381cf02be096c05a8793024e2fc40a28a5095ef17c43558915126a1eac38f8af717f30e0c1d188dd00962c625c8c451010601944e946838f5a19cc47c85e10bc624d4493859d0d06294c08b89150e9b114c4b08acd0c691a0e49a859d11ba0eb627f8a1c80bf202c443892d050220b45c885f10f5a1ea438e87a3137e254433986cf0f4223dc46387e91826029c05580b101ea0eb448f8bf900be21ac032880b016202ac47c88f7118e1fa404181eb17f6011462443ad814e112a02fc5f10f5a178449a805f125a0a044168b910f521c743d189bf12a21b3c3d088f7118e1fa45fc886b00da01940348683122a114c240847f07c60eb2341c22f17221eb438387ab11ee231c3f486830e921d343324c139016221c4968b910be21e8c4a887ad0ce61e843e088f70fd2309462585e117ce0a7c6098c2e9897221c140882d126a09fc625886a98d701040a0819a8037010c09788870036319645084e9123e13bc49684cb04fe25b44354c4d821a1b4e0578a388253066c09481988037010c0978909110e3134450880b0036319405380af105a03bc06480f500e201d449685f10f5a19cc38387a10f821bac47c85e7053a040c24b8c6304fe084c48f886b00ca020c63386d3126a193c31480c50882012c46e87c387c61f0a369c0c9125a1eac3ae87a3137e1eb433987a10c8224540ddc0b10156231c3f48beb0cba1b4c39881bb0bb614b42508c69831a0312296c2d905aa0eec5fa41bb8dd609d40dd8527091214b41dc849c98cf23e42eb85e10bc609d449a8927035e2b342d081810421319649685f10f5a19cc62c89350c82245453188a098b31eb433987a10f8217846034497853a040c15f401b9016006c24b80a7015e02ac058882d18b203d2631c22104b6057c4354c5998b220b262dc22d04362fea62cc8f7118e1fa44508221045a086c435866500d21d3662e865c892f24b42f88c590f4625443d686730f421f0447b87e9122a19044508935184a086c2f0829f185d006e24b891f0036029c450844b84b6057c1acc27f10d5006e496880b0be21e8c4a887ad0ce61b3c3d087c111ee231c3f48c5b122a19044508935050230942f0827f053e20b443586290c4e057c5ff82970b22096c0fd8359016a112c00d83b10f261d34093865c980b043451c4497925a202c2f887a3137e1eb436787070f421f0447b88c70fd2125c05580b118c6245432088a1126a178414f8c05057e189c5fd80bf03f60662631c0a7101602bc41680f5016202ac2f887a3137e1eb433986cf0e0e1e846318bfd016202ac47b88c70fd22fec4508749822e1d22631c8f7118e1fa42f188a1022e0afc13f829b10d601a462e865d0cb6199435e8c61808a317e0b8819898bb049c3c94497925a17c43d189510f5a19cc36787a10f8223dc46387e918b6245432088a1126a0a0461285e1053e18a43138bff052e07ec2c8819306b2112c2ee84970e95316e2f88c598d56228262bc06d06dd31360978887189a21ac13f88a098ab161c2d94bf9844a151c09f85b31686064c0cd849f094a07ec02285d305b21a045fc8c44989b04bc62688a098a701a43c94be3976e2f8c2a2870c98a305c40c94c4f815628e2626c5a9008604bc44385e70c9a0a044168c4b8c162e7c30488c89893044c0624c478a8a14e424d872b0cce0ec405583c0988b16cc2db81fb152f2a5c1ca48c991f2004c0088792825f04bc4644c4392fe2852620c58114392c4630281b2919321ec46486030c0a225443d8b1117370a044104b11973e06ca464c85f04fe22520d9c8e3119104be09781b30fe21ff458887ef04fe1fca5cbc605161f180c3fe8011161d06ce0978043036621e430186050db22abc2f085ed0f521c743d686cf0c3e2c3429b856b0ae22144441887f044a04fc2778b9b0b662d0c0c988810b0221d40b28bba836706cc5cb4c3f8c06181459c4c1f9876307a5cbc61f172e180c3028b3f04fe30f2111c223033530f659c856b113904260228109018d30e62b68577187130ee2b28571187323c400980110029307e48d88eb0ad6004c0088774937315b44dc4b3787461202153c8670aca218a0d9c6d9036602bc05580b1014e178427785f10f421f045f68be70f5a1b3c60f825b026e2cdc1538461808a066a0d9c5e109de17c43d087c117da1eb43398c07172a2f9c0d986690ea61e8c4a887a90e3a118461d829f0c3e14dc59b8c3898772fa43144b37966e28f261ccb950cd21cd43408aff0b6e16cc58383950b0a294c38680cb17dd) (ReplayFast.packedGroup 6 0x8bc3d4871d0b6616dc3398c2506920e5451c872f0e6a040c38685870cd1006e021801b02391be64df895105ba050452e46b5814e0f1208ec2830fe5006e021801b023a1556141889488971b8411b43f78aaa0aae19a8780823b0a0c3ec888b112222742f887a3137e25444bf87a10bce1854143828910a6205422586170d5e226429f854f0556225c32088a30bc2047405380ab01622fac077866701921cac1d783bd07ee0b5422087c3111d04762f887a312a21eb433986cf077e0f141d783b105ba1cac08e8667008a04a404680c68557224c3ec888b112217c43d5875d0f4625443d686cf0bce116432786210e8e029c05580b101ea03bc03280c9010607ac1558045022a11a404881290336199c24d872b088b0ebc1de42ab8e8e02c405585f10f561d743d189bf0f5a19cc36787a1055604142328469088a0314386804b0e5e0e5a155c6eb0d022fec03d865b0bae1b8437c813b05561ad413a47478be21eac3ae87a312a21eb43398bb5168a2964386872f0e960e5c2348463020a1132357c15f04b6029c393444b850e214c144888b112222742f887a312c626fc3d686730c32103c2048419112e190445183b504e709cc5f9811d8e561abc2f88c59023a28e21dac891014e02ac05883bb15021d1a139c5f10f421f042f08bdd0fb2222c448889d0f561c7c3d189510f5a19cc3678af7008a031c046808f025206640cd813704e622642b4844b09560ed42858313111d09ce4df848918d612741da8799049e09cc32d86b70d7a163c0b84af78be231643d087c10bc22bdc5eec2a5169316443134af797de28e23f2c7e5117e265a566c5c30a162904179401b80860a0c00d889494ab16143134a51904602d43cd49d380960c423a3c88b0fb222641d286878d0e1272052c5f10f46258c4b788911132150c3a38619081202924b7c4190a92186240cc231011e16da3a6c16102be1c2e0a88744858f0dcc1bb846283ef0b1c16183bc81ef07dc17040a58be21e8c4df83a512a21eb433987ab0f422e5457f8683043a08c45f780f70692030c020818d093e2edc25285db0ba61764052870a8e8f17c43d4871d0f46258c2a18619081210643a3874986e60de42d847478be21e8c4df83a50f5a19cc60a8a39015602c41dd849d05921a1e244894c874b122c61a401b85120a1c2f887a90e3a1e8c4b189510b52179c30a889111161f6444988530caa193440a84590036057c12d80a7016a1df409387270c3228e420484190d06084c1a4888f08a60f8c23e8383074a16c456680830b0205f40df82108d0717c43d4871d0f5a19cc3d185b70b66023c34180f70692030c1ca80410d0d1c9e29b861714aa12c200dc28710a60a242f887a312c6185444c85430c32102420c801b04b60574356c14d0ef9006e44c881511261f6444588910b52029c05a877d024e053412a8a390d5a084c00d808302fa1ae60df81348d5b17c43d4871d0f5a1b3c3d18c6b0b6e16cc047868301ee0d241ca86878e62197412783b10d0d1a0e08e8bef0d5a161c38645ad89f212aa296cb9515fe265a225c25b0962029c4b7435991d222dc3f18996868f05443a84043800620cc02187ed108221341a3844b06b21384422861f0c0618142b88bd2892f0f8c23f444b906a213441f84970c8e18e4421884f022e0a7c51087ad0e0e112a24bc84d10921f4c41e85e70db218842f0829f1442194c3d087ad0f4611643e0870712a22f9c3148627050216b440782bf092e044c13f82971062029c5ee43599092187c2b5855b0c0a2f4a1a3c347109a20d430f86030c0a2f4c2bb8358868f21043f6884d107e17c43d68707068e191c31c88351086213c08b829f08970a0415f880f042609fc4188bdd0ada02d43a886030c0a2d5a1a3c8350fda0d1c05380af101e2f741acc27f10610d1e42485f10f4625443d686730e0e1e843e0884d0fa620f42f383470c4217845f3829f18b2194c3148459052e28342e243478be21eb4339884f0c76298c421412f8b0612e2001c043025e221c632812f000622820ddc0410e4d017e35c81448037019407a89d304a60cec1a388188007010c097880b121217c43d5871f0f5a1c1c3d087c10dd6006c44388f900be000c05380af105a0d6403a8071053a040c24b827f042621ac07780f518c60324032891f0106319c0dd8935175e18a448a844117f212020ddc86b015e20b405380f500da03bc06482130b521eac38f81bb122a2fe42408ad908a223220ddc7ab0eba1e8c4df87ad0ce606ec3d04359901602c405580a70be21eb43d189bf0d9e1c1c3d088f7118e1fa41ac89350bc20a7c29680a7101630046144359901602c405580a70be21eb43d189bf0ce61b3c38387a111ee231c3f48359089614b662d8c63123d112e40580a7089624542298481074623740258c0888ab044c332444b901602c405580a711ee231c3f481170e92112c48f8bfb083b01140624359901602bc41680b10156029c2d485f10f5a1eac3ae87a3137e1c1c47c88f7118e1fa42e985e3124e16743a68915022e0d64116821b0cfe1994396865d18c6247c09d852d09410d6615f829904fe18d407a886b08aa182403688c88007010c097880b0006040c51c413d85fa12f2001c043025e242400d805f101617c43d686cf0e0e1e843e0888711ee1fa43418003053e18a43138441027a)) (q (ReplayFast.packedGroup 6 0x21e42af8571155d30d621b8aae985f0f7c1e74c278a1a275a566c2831599304e28d8ab498131c743814bfb8d5a214a5fcc159095d2fce1f083da848b0b542758a591392129211ec24504792f761358aa494e3054c5b745f594e217d41d980d7150f2a1c5b74b9f857e1ba43814a7195ee29c2344c4bb097205ac3444aad882202bc3aa875712b625444df83c516c62ed41d88aac94e32454208810d015e2e7c48f8bdd109a145c28d892d14e223725eec4cb122a2e7c48f8a7b11ba14544968503124e04340578bdd17222d8a5eec48711ee231c3f485d5075e0ec45c987770ed62ab4250849d028204ec2a2853912992ab624382dd05b22ab417e87110cb604ec5f14aad897a12e40b48aac973f2454284850f0a2224b446e88b510991a2634482fc97232ae439f497787960f341d0c03305e902b602080ad018d04762a0811c8397072c09a424384860e844bb4b378c4a260c2d84af784d22a92566c28d10a209540ae814d13492aa6134825716de053435749998aa22e1a4a0c15f15c9206624e85d907791f0e134886116de095c0a68a508e170584385474782c21d12371c827016a1dea205c40f08161862359c393022a2662343c40f0c321ee439c87670d0d1ab61348b6f04ae00c4356468784d22dbc12b8137014e127c2ec8aa883eb2dbc0ae814d00290036021800d099613a427781f510fe220c4b68851051a21ba2c3c2ed0595102e3dc8739078907d600684ef09ba13cc274804305060a1c44c888f11362274429856902be16b208ec489170d029643f8a2d10e9006e03280f4801b029408e8883008621bc1468851051e204c3f8887b0be21e8c3d0840b10fa161c43f801b0a7e153c30b800c8037029402187f110f617c43d1881310a2161c43f886f12c618642048419003607d22c3ca810d0e307200dc0a50036161a343c14d001e15a44b684b10a160bcc19d8b9e8b0f21e42298481073e2502205c86f051a214414788130fe217c43d5875d0f46258c4a887a1022e103c234861906a21a1c43f853f001b1f0c05380ab016203d4036800c823b0294021886f051a214443d85f10f46254408e80a50fe221ec2f887a90e3a21bc11785b7070616cc3d189630f5a19cc36787a10f8221dc43887d70036010c4b78619081e102443e848108821acc2f08629054216242058587184a21fc35bc0a715011ace43e8453111104762a1868710fd0296021811d014a155402146af816a22c2347c24d09161b9232bc24f07621b9224bc0450dc6066a1f9c1fb03e6064a139c1f30e450876244849c80bf195c02f41b7843a3152052c5f10f462544021801b014a09cc35b8283050e0a2444e881510a61abc44c853f0a9e06dc1f983af077a0efc16a80a7111e03d4077806d01922ce43598441166e225c2218609114506de3ec88910be21e8c4a881f70f5a19cc36787a10e4a06dc24b80450d1e02ac058865d02521b8e04680c48d1f01141e280c7093602340cd44978be21e8c4a881f711221cac371872510a61f643d686cf132e08dc6358497014e02ac07a865d00d2309a24bc89d112217c43d1895103ee31644518747092e225a0dbc95103ee1a3c05580b10cba093409d848b036d1a3e4a881f7077e0f1437c85dd0bb20ec424d865d036f059c0db868e8d6f010c30b80a48d0702d439945838e4a122c32e43b58fa2205c4cb42738be21e8c4a882830a86152c44c86af10a502962f887a312c626fc3d686730086006c30c8283050e0a242078409083222444458853102a225c1da80a5113a125c13988a2892f224c2f887ab0e3e125c2ae858307060e8c447804b06260b3c16a889902be12c22c1c48115b208ec5c84497892e12041d18bd8892f11445cf8b38814b17c43d189bf12c60a0c30c8419050e214c20483b5081e225c14488150fb2222c44887a90e3a029451c815f1032096c05a877d024e1a0c10e8bef18b2228c1a4888f08a6125a00dc583003621bc3f8887b0be21e8c4a88043051e0a3430b881310a21a1c43f853f0a9e1f0c05380f500da21ec05880ab10fe17c43d187a1001b1adc00642518e4a1c4c17e400d92a221dc43887d710f2199c006872b04a20fcc1d78aaf077a12543cc85e10c1222223e1c85112a221dc43887d7077e1be41d783b10e56199c35bc1270f851a1e437828d0d5e21422c1c01b008621ec2c1888310de0a3c146881310a21a1c43f87f10be21e8c2c1888310de258c30c840f0812106443e864103eb07d444446878ad2057c12d80b512da2b3425841f58be21e8c4df887710e21f5c1d281f5015602c41dd868683eb17c43d189bf074a178442887ad0ce61e843e0887710e21f5c61286f9069221d40fa872b0e1a199c3e186b70d020a8431385810b262bda35bc103189d07d642888770fae12243e18bdd0d6e189c0fa8c0303721b443404bdd8b02163c57bc8810e9713fc3a547c3983a03d403489a48e9705fc261458390de0a34428828f102618542f385a90caa19342f887a312c618644b784090fe217c43d4871d10de08bc2d985810b6e0e0c22c87ad0ce621dc43887d710f2161c43f815f04b6029c05a8c25134a1d2c44085830b161c344cb872f0206294c1ca474b82be05fc2648135037e2e441eb847c8b0f17c43d4871d045e16cc3d189bf0f5a1b3c63583a50b0e02ac1dd866714161caa2c3c5f10f5a) (ReplayFast.packedGroup 6 0xe3423346e98f822b4a024c2690091186e2d786268be72dd44ae84a882db05ec419404980922e2c0b68777009217cc321888309ae13c441988810bbf05ec0d5c3d7098905b63bb80490be631fc43786430c6e2224441887d02da25ec0d5838d171506ae23387610d9e06ac2c085891102130c0b2817b106608bc5b981928357119c3b0875b0e3a19cc3aa895b0b6a084c1178229106621440d5803f018a1fc20d5c1ab035a05940bd81551102281c43f416d8eee01242f983e707c221d443d816d059e0b5443f861b095105b643b88710fae31fc43e87770c86220c31b888900920f9c43a83e110f621bc3f881170be61ba43ca838d0886111c3e48c65106605b437389530e3a0c4c2da803f042608a410f81ad10a21a0409b815517c621fa0b6c8330bca0e3408b87d710e221dc381875b138211a43328681081a1afc386848d0e2e0c4c01f816d0976256c3c585b50b62084c1148539161206b20b6c69d02da04b42ef83b701811c5e24687170e36256c3c784bb0b6a16c40b28213045214e40d38b0996122142577c30d097229d64ad87168f9321dc43887d70f2a0e3422388810f921c0c3ad8469081a27044558b47061a1c6c3c785b50b6208bc11485370a7220cc428887f02aa2dd24e0c2a1043e0afa3e4c6e70e3a0c342da821f11551e561c684470b1216342c288ab168e1034168846918aa0c32374c38d022e08cc02386e90b6a16243118881057e29d438182d516c221fa374c7970f1e1e54339871b0eba2c6c063404998fe21bc3bb86430c6e2224441887d0fae21c443b85fd09961ba402488750a1e140c28d887f110220cc24385890bca08bc3e4844313820e4c58685b505fa3234389853917a9270611785e50b12121c15082a30d9a1a24389895b05fa1e2c5868bb112b11f2643787770c86220c31b8c7f0bfa012443a851b1066222428188810b12143c43f84870dd20a8c265887d0fae21dc3e485e5162d1f261c989c0809321bc3bb863711121ba463f887d0c86220c2fe84cb0f92220427b887f0a0a20cc024822f071a2bbc23387610d9e2dcc5a187f095df21bc15c86e8809308bc15082a30fae21c443b8623155a1e2c3cb878d0f1e1b3c4df871b15de01245b9819a95df0e343408c910da2122408e85390dba28be1d281b88f930c143bb8637111221bc3748c7f0c8617f4441887d096a0c0c57785e50b120e3426587c90c49270608c823316fa119a3e4c7cb0f921d7438e8467057616d2374c7770c6e31fc43786430bfa132c444888310fa1f5c4388877145e20cc282851b0a22220443a887f0b121794243838d171e08cc10f89c116b21f2c3e4875d0dd21c7425d85b102ca14e463b8b47059e0b54231887b08020f2a4e0c38d090e151416989fb138212725c7c875071a16242da8b8f0f1528be3bb863718fe21bc32185fd1112220c43e822f145e21fc27b850f110221d42c48c86945f21bc3bb8643110608bc31b8c7f0bfa132c444887d0fae21c443b8c8f173e16242c685851102140c43a838d19260afc38087030e0a1c6c38e875d0b6e11a4233854507ea111c5178c90992731fc43e897b10dd32465a388ab05a60c325cfc22f111221f43158b9f10ea321e5568c870f2d2e7e223822f09961f5c43b83050a0622042f28487173e16d43c5879712b61c1c3448119057d2e7e117839308be2e7c3444c8f845e1f34643c707190d322e34086ef052928be39280490e260bfc5174c778f8a1f2c3e489bf0e3e1c7425083130b6a04dc631c03f04260692594c42507992c5e34487730f8e18924acc39316511dde63f887d0fe2265443d886f0eee220c13485f912b2318c26585090a2a13f4419881310fe21d444084870096322c63b825510a214dc09b8221162e127a631c5f912b214246314c8b8eee220c2b6899510f61fc41348c7f10fa31dc409825512d217e40af8c639066145443f8a7b10e92da62ec84a294b70634063495d806a0bca3bbc777106621bc4ae822914e221424aeca5b10ea1ddc419826d18de220426b8c7f10fa0e344ae851110fe1fc463185b50f1a26fc4c9887b16d229ac409853718ed318e3bb883304da31bc631888098df14142fc4b0d8ede16d24c4c989057d296e3bb88330a36296a556c38d09e216d250cc5470b6525ee08b87f092730fb449c48b5961a21423bbc7770996257a3bbc7f112f614dc4378c7f10fa045c3bb879518de31dc43d8813015e2e4a3bbc86f18fe21f408b897b0a6e08bc3eb887110ee31bc30f8c7710f6100436c8813015e22d443a895f1432140c43f88810b12179455684870b6a11941c984470d122e4c3bb497b90de31fc43e897b0fe2322c52d887492f71fc4437822f18fe21f464588750a1e140c43f8881090e25ec646c78d137e2dcc24f4c8b822e08bc1c6804b0b6e1e5c644c6730189321e3f88c85822e0afa641c1171903012c062476f8ede12e263bc8790c3e10a421e8c7698ff191457b4c7d893a27264e483bc98f71db43678b4298f319145524c778c062aba63ac6430a12257a639c3df126d31c61f585fa986b31bc5868563186931be30f8603186931b63d6867314ad17de1f785f6986b21e42128c3498cf190c4af4c6589b208bc08b8b1d18c7162436c4c4990f218143018c49155e10c430f4c5b82ae05244d24c5984d2095a62ac6e70eb5312e1178b429893)))) (q (q (q (ReplayFast.packedGroup 6 0x7745b74d51838634ec0a681e69a9f183c30685a497671c043c78bb3057d35163088d451a9e34e4683892c9a9f35140e18d3b03ca181c573892c9a8b18340e18d3b1a8a35360a681e09a972e843664d498c0e24226a3c4ef0be13516109814d0c22070c69d8d3f03ce14dc69c891f126a178427085eb0f521c742d98589124e05fc09a4ac58c0e2282532ca650141051e0bb8146847308e45624d4383ca078429b8137093d350648e892b0a8624c269fc14f1a6a079a521c14f0aea290a69ec5a91a62138c4224d358ac234d269dc61100da1fda69cc5770ac6004a69bc14d12e534d62ba80129a6734cc69a891909b2246a69ac4d309ca248a699c845109213344234d319a62139427888d49a63246c27588d89a5f150c2524d2d85c610e41e54d2b806a0b2a637c26d18dd34a6451863f112d349e49989130c8224aa692c0ef01e6025403746f981621be259ec0ab1679348e22186250b56118a4a5c94b0be1348627785f10d962d0a68fc4ef0ece25fc24f85d3158d2e162c48b848e431c840eb49c385aa270a68ec1bf03c12c060488b009a37057c4b94d19881e1dda68bc2d5196534562ad861e9a2725fc2f44d118c5207f43124d0f92c61862686c5190755001625884ab06c60012685c5590955126624c819a99af18445c049eb920a335c4f54613868a0d0c3094add8ace1564464411b95ba046a561c9bd19b61e4a534c6c714d1051e0a38ac290af13ac42b4d098e7e1db41e08b150941341e2b7855d1191341606880f2988b00ec62249c3827e270a128c2c504a1330630686090c162aba37bcbed0ded2fc657f8bf0988b2f846224b4786ee0a5a58ec4f11639270e27889c28d2b0ddc34a4b0d86f22c324acc37312b1197e37d865e944b0ddc5a347db87c61f6a128c37704a11f9647787e4876b20741da40038306000a02ac0551449056e27d815a994315bc6504b41849a2d0238ac5610e2929ae2688a6a805300a44e343d784d60f5a2fbc6490bed28ae2b38a2a97970a0c5e548ab807a22aa59fcc39167d32ae6698896986713fc6194c3b8aca32aa357c0b90d5d30e62b18c389373157c61d42a793720a9a58fc85d163d2abe43c8aae917b23d445e4afd8c1e3302442c04911091c560a78afc825f0ebc1d886670e2a1cac17e812e9a07136411781929a030314537819099ff026c02c4cfd84d62a521ecc701057d0f561ec83d506390946221825080ab144c02a4cfb82f6131a67cc42518e508662a382190b6517ce2008a58835313045b5833d0a6217ca04cc09900b606a254fc179055e09921d0cbf317020cec1fc8a9f07420f2a67bc38f023211a267ac38f062533ce41280b50ee933c60a481570f2533be05d87908edf1dbc2d84ced879e0f341b182f499d705240ab801499d30a2440a4249834e0264124463182f6130c318826499cf17942c48543099a324c2d982990f1609944ad8165199526162a1840f0b66261430c4ce58bca0a84671c5930c4d324e2a18c9299c3272c66fc14902ae1e4266dc0b519b5337605a877c99b7055c4e549d782b2275a66cc36505f1335e4848643120933462a189d119a1335644e86431141334e324889c99a3150c667c487099a127a666c5e50f91332e24384cd097500a619b837b06fa00a418d4cc980ae06b2663c11714a5262e1ee898a805300a417c4099834e02640d4415b82b6052c16684c494770b5427185b50f1a25444df8a5c87af14142fe83d702f61414262481f903e28ea662c5050bf9131e28384c6998717b43d1896312a2103c39386189983181c30888c8840f081c105813494ff0db453f4cbf82a2095265ec55d15f932ce1e085db8bb212722ebc5d70bb632cc2f74407880e110c2324cbb871a118a2c1c4890b0532e62c484ba996f036c06e8468996b064c36585ee986b30d44284cb3938a127a658ca370bd932be02485f1110932b635f8664995713d42544ca989ea25b2652c0b9085e0f420e6c1e903c215740e64c338b3228720b6c049110a13bc0b68ca492f3132c0248885186621fc27384cf09d225e44194c5b84ce316a650c241148125e6440897910e930ce4378ca1110e01244428ca9106613bc26e84f31106220443a8565175621e43018c329953329c4418049110a135444084ed10ea132c0ac89dd114e096c60e81771459329e0ac8c26898f0c042634ca58092221427684e101493286650888310de012444284ef194a20ca650c4cb009222144378ca7106613a4650887e994f21bc652c2671599316e62d825499470f7c1ed4ca1851a25b44284c9f8112022c2db4c9d81fe28e264dc4f5156d32662f184dd0bd5325e1f4800c992b09042e4451b8a0a146c181444d8cc61d3c2264c93899a2e3a648c07d00b5323e2008b1a991b045c643c40f08c92676314899d08c931de29f813b1299263e05c898e98cb029c0634ba39746189a62ac0ab0162196a5eac5b716a20c4a5cfc0a90cb92e3e5ac8589174515ee24e857b06192e2e28885fc96fb13dc2fe4049809221ba5bac5090bf12d8615082a3132d2c6e16783d0962f146c1f685fc961b16342c28996961714fc4cb4b09804a00c40d44a91871a135c4fd46318c62083c15a4a0797261ef2024c0490eb6221a4bdc0a71725257626685e50b122a423e4c4cd16151e562e98777929617a22fbc5150bed1d6e1348acc8e2f) (ReplayFast.packedGroup 6 0x207a123c04d005223c4040807f06f60e0432185cd1af2091a026cc3907020dec01488f1009a171c13188a88e8332fc0b08740915323e419f8341066e224c475864e84c730e447c88931ade013444987fd187223e447a8d61066e0cfc1a0838106f600a447885c711260a3c40f89d104c617b43d686cf0ce61e843e085cb048220fc32088fd042622a43ee837d06e20dfc56a88ed19ca0f6c1f188cf00960d2406280fb02262b3c0948c550d012b561308ad4987323d4026802911e20dec1c085cb0b8e18e432388e711fa224c109860710f20a7c3fe8a2112af255c642404d91ea224c02688f918720dec014838111e2191c2e682131ab2132c19f8341066e180447e85eb0f5a1c1c565833f06820dec1bf8337053e0afc07f8281090210d440f4c3991ea01344498c39099623e46ac85e90f5a1c1c47c860111fa23e44738029067e020403f8341066e181c43c8281053e207c6bb825504b625cc13387fd024a3214021821301d6259261cc893009a23e419f8341066e217413f8acb8c0e2aba026c8f1009a239c4498029067e01fc1a0837b06fe0cdc1468283051e2174557881f13a22b2c12980b50f3a078c0f385c301d603a42404acb9aee096a4e8c9d10cef02d44ec874084c71784131864111f90136449804d0ced251608c866891d70a0c6b64677959623f2026c4591126185401488f106f60e04310864f0b9a23d426585e10bd61eb4339808100fe0134475850d0a1613d441f8247119e251412d80a71ae901362f085eb0f561d7438f87ad0d9e19cc38387a10f820a3442e8241107e01345fe87fc809b0d0419f8337051e207c146885d0426178445487dd009a0afc1508d7712e63544471854f0a7e2894643404d8bc222a43ee83710572045c31486270886117422f8af90a9e14fc512872519ca0fcc0fd87130cee0bfc0a0849b03320c340264c1f805607a2579c04b119d27466bb825c8d0f03fc060402991e20cfc4e880290d0e35a4475889315e6217409f8d5c95e71a1c47a8d69112623ac47880290b7e098c0c18537067e30e46838d71026e04ec0a08d4d11da307c57988fc9a9b132c13185eb0f46258c4df89511ae204dc45487dd06e213fc46786191a9a238c16a84190812087465987250cba02ac3fe426386fa0dfc1c085e10bc623f4476863504c613226b8c4cb151223b427f88cf15ba35864718d771a99357647a88eb099614dc1be8341066e0e040e782210afe35642f58a890f5a23b4367819302ca13226acc5e11ae12bee09f8a8895bb0b5457d85ee94cf178c54440298d0e23d46b48add11e20cfc5338c391a0e00a447e8c1f91262b2e19b8283198100a6478833f1ad21a1c47a8add14ce30e4683889311d613a429b8341066e17842f5828f0f46207c4df8acb142604dc6a8897311ce238c53588cf07c600a2565cd5911d9299e44988eb09d2060c29b808100fe0d0419b885d0afe091c09f8221159618e447e85e1151217ac47687ad15aa1b3c5334add91e20cfc4e8c56913723572343c8f1067e0d0434388eb183e15a46b08adc8d0f35a41a0833709261a1c2bf86010c0e09a4249818301022dbc12b803102c604c415a8264938f26fc53546879ad223c41be833f070230e4683868711da13f426046878a6e134c0c189d1119e14542fb88e7138e1a1c47149c786fa01fc1bd83ed0636271c175805893a30df41bf8d7306f60dfc53589d10ece239c3dc86490c3210041f2847a93a3103c4e88a6a9af32dbc6bbc15d029a1d026baccc70ff935ce5f988e29ad335a441f4d718c0223f26b7c28d10b9357642e8d5d11f135b63068aae9ad704dc39b4d698e6e05246b44a89899e2a226b4c73702ae1d026b0c85d1abb0a344494af38bca132c25a837b06fe23d428f85eb0f46258c30c8d5108022bcc4734d5987020df42604d518f6a238c6a6c33f06820cdc1478973103d34ee0d281a70a32016a665c37d070213224fcc43d0852004a48bc4e3071a27e245dca9f01051fde13689bc8fcb354411c436190922c0c49542398c22070c69d8d3f1a6e07743fb834b0c1a08e448b8d3306c23534109814d04b6079c5b78d55026a029c29b808502ca359445d891b120a248c497889d1256121c15085e5054632643d08af912b6102425d858f0fc922ee45d8d611ab21e2c4ad8d5d193224cc48e85e5199522ee3d687a30f5219cc36789630e3a066430c85b3007235a42c4889b120622ec1518409161935a6451880d1acf0ae40604d65909e211c424884b0b1228546b1c7a50b6535862d98d599ab235764948a151249356664c858912652e165c28cce9a9b070c69d8d4c922f2b9c2b781e486c334ec0e182390c1a1fdc0ee86151a6e184469f8d33029a07840f38b6f042614dc1b483610c9a357448b891b120a248c497892b0bca17ac68c87a10f5a1e8c48887c10e0e26fc6ac8b8f81fe0afa48bcb8f1242242c4998a4f0bd626ec3d087a301fe1f044df8d59122e357e2078d0e971f2e3c48c8903124a293c2f589bb1a321e843d180ff121e1f044df8d589abb226444d88a3192622723fbc6110fed356e27288989ab3120424284410c520f8c485892914d6237a6abc4e502820b746974d5583c204d4100824a9aa7012c0cc8a6f94de030a6a8c1c302fe053409a4d4590822404274890683bb070c69d8d4d0c2235446a28d391262)) (q (ReplayFast.packedGroup 6 0x2d5439181071bd5046608c82bf012211a26ffc15704b902ce07f80b29bfb05542b98df71bf7180c6ae4df986f20ddc3154df78956187c2868652922f151c1148917166537d65288c2b04b937ce4e6889a871725642ca87230f120e2c3344df190d60a0c42842ab86a20aaa6f7c411022226726f6cb0d0c4d282611982bf0e021c6c5044deb97720afa6f4c9d91bbe09526f3c14d0ef137961dd8de38b06128230dc09100f6186c370823493c705344f14d59888617b43d189bf0f5a1c1c3d087c1139a0b643138b591b5a163c6ac8de18232089c15f4d8f85060a34442886904b61f946c74dcf8282373a6efc15d0ef537760ae825a9bb705743a14dd982ba1dd26ebc08b08d1356654489cd05b20aae1558556931310946ac4945845e262438b410f845a043c15f4107820e25126eac4a906ba0eaa6e9c6030c0a34e41e84dd1805e0bd26d1c25d197e367a349c96f161902ce0688da2803f0ef4392801f07621a4c0594dcf85ba12826e6c7e50e85372e43182d510b13726223844305aa26fc2508adf0912103422e86270e1a0afc1f9822d0d010d1e0b083469b8f2dec12d4dc584422a044344ced99da00d41e747198e320c3a6e1c30f0dcf1b9c3d44dc18f822ef2362c6c5097d184e0a686129b7f09fc6dec74d16dd36ee1578082927f109449f4999890e134c4cc4db985d2142c18d4db794562ce26dac38308d130662218c189b6715b40f441ad847a06b26d8c14902ae1df26d7c14902ae22c26d6c62719ca163c51249c9890e0b544e484a09b57238c0f44da98c520ae42324da78aca142c2554da58ae612c26d1c42901dd368627485e89b3f05843c94d9d88ca0d3c201870c9b3704ec32e4d998cca1b3410d82be9b2f09cc15f4d9582ca084c65a4adf85aa26fc4a88adf14b1364e08384649b2334443918624835313dc0d44d3d899606a469e45f98c8617e26c7c15d0f09363612c815719d9362e1348b210bf613f432847fd937a095c3fe82549b13009c01a831e9b0f0e7441f4d85817227ba6c1ccbf13b2200c4e187ee98cf13f46334d818022004c3c84d7f8136172a473c03b11cd35f627485f09af715842584d79926a17944934c958a0232524edc15513b535de00880130ee935d63058d389ae705fc2624d71845e2ab249dc5d5127514162828ab587ca2ad25b2c5d309d62d926b7c80d0bca20126b4c80b1ac3181c3f849b78a0e26da527ca4f12653576214843d1179356621b8d5086830ecc19f83409a5b0f7c6964349814e0d226a8c01100261e6a6a6c2251a41351e27984e911a934fe1cb84629a730bc41778cf980260b2a4dcc4f913fa33e44dc4d35945622f21e9c3d305d60b2a665c60b0c12004a656c10b0181325e3068884987b004c3a14c3985d602dc1e94c09913a156c61e4bcf89e613bc46c4b579a8e24ba592cc890f592c7618183da95e723fc21a882095cf029c0604ad5859e0c4a4ffc6d9126927e6307834093a31804484493f886e2ce247ec8fd1076134442348fd89d6134c46b4029805227e245dc02911751f9601487e4847300a411c48f9805234e247ac0291a6923c60148d3e83bb00a40ee423d805208f2476c02916ad0046014801091d700a459240138052004a101c0290405238e0148ae6810700a404148cf805224fa454c40f048d015627d805482b70f2c01983cc80ab056c02a80989127180c5b548798c0e20ca42ec603107f181445e47fd80621e123a0c5d30e811f76272849e8e83151c2728b868d8f025c02c45798d8e312a1bfcbcf12610df632489a0869f11941a7846686e332041cb4341921220b421c842711910cfe21d8425086e207a19bc9250a2e248a026c04d057d020600e86748053224c0408879005209fc42e408181020cdc57e4263806a0bd2040c08111250376133825c80532a2c014408180520a34545885c805300a441f407f816a01a40794029912601fc0c180290b520204125822f06e2185419f8341066e0a3c141828d103e2abc660885d1aee1ff406e826303c50dee0fc819284c7098c47a8371005213bc47e8a150f521c743d686cf0c2a16a41be8341066e14dc2bc85b30b1223b46658b6b02ca13e4579819881bb00a42d4807f06820cdc3ce8069016a07a4540857881b7037406d846486e3224c47c833f06820cdc1b886010e810dc647c88a904c623d4014822f09de0cfc1a0837b06fe0cdc471860d11fa17843fe85f1118a1e843d680ff0206044c08587c10d9e207c21a847d07c6233c02581990252189c01487dd06e216242c688e7995a05c2471c87911f222a413188f5005213bc0c1833f06820dec1bf83370be223143d680ff0d9e0a0440f843508fa325c46787fd0006312c09b89729153180413188f5005208bc27788e70ffa17c43d68707190a0cfc1a083370e8323f414f8aca8cef181c4424381874a05c2131c8931af22174131838104d21d045b74381870218dc6bc8183010209a45b782570062058c09882650c0e0ad21c0caf711ce00a4449822f06fa0dfc1c08bf311c626841f388cf0ffa13c40258a4d022e0a6458e863511fa188c38b826917121d82123c2d50a860ef44ff8618809b30242da4029805209a402640299126013401488f106f60e0412385170b96171c120864310ba098e14688f8848f098c12388f884c70a3442e833f06820cdc14782570cee) (ReplayFast.packedGroup 6 0x180c30283f10a1628ac4b68b1e87e30fc442c8ca91639025635385a90c2a119c1cb872f0e5a1bbc33f829504de2ebc00187c7024a25fc03e80951442230c4348d9d0ada14844b245c181660ca42068401022e0afc116821b0d3e170435a8629088e116c3138719118624745128dad09d60b542918529115615ea38cc04b0bda13cc3d687ab0ce61c7c66383bb06251ad6206811718321a9c3e687c50f8e19cc4df897f198e288405880ab0776230c48e858309d612822e0c3050096045c15f86150aca33ec30f86070c52348c00185c1013e3752194c117057e08b410d8c190d4e1a7c2d48d9308ca11a4332867f0d020e0c389872d0e320e5c17e8329065a0d341a886b519c20e2c31387c712fe28845b4891c99c3322448e84d3090e12943b1876b12b61cf425e83c502d23152644c5ed09ba1e843d1895b12a20f141de8c550bb22a8a35ac2210426159435a850b0b96160431387c50f8e25444bf8ce107891ad646d88590bda057c3d1825b12a21ad238cc117057e0e0c02583851a461c6464487cc8e330e1408b869f045a086c03d87870cfe1dfc11085a90c2a189c38c833311862a2645b85950aae2a2238cc6270b020e1402581170d3e08b410d83830442084c34a8dad0a4622ac6ac856d0b96132c592891d05aa2b7c38c4b25964a17b26acc86910c613cc56e4d23822e0afc11682130aca337c67dc1170f9a1f1c339897f018e338651080a71b89337e08b869f0c4e16042e584f5018a28cc3d58a21118636b4492469f8fce1a7c60a4bb9888e267200cc2a3022e28843d6870713821eac3ae867308d22ac41c980c50182006433a455b857e08cc5dc45358ab614d2315cc19151235640e984670c56148c1554bf1815e03025d4c61d0005041e12a880103162ea465f814d100e200c3f78a3d1b06151c27287f9170a35c2059c107100e02cc5d487eb050238625d9cdad10092ea63218b97087a28ee2b5861e816702cc3f6826719be0952504c7eb0316153613389bc85b7099c12b42d18bda1e843e08615141102ce2a680b3014e200440485ed0f4626fc4a88107100e1f3c3fa87fb0c2a0b4420887eb03160b6c4018b4f0ff228ec40284ff060235ca16dc56502a2181453e8da717510b462f687a312a2029c5da87ab0eba26fc3d686cf0e0e1e843e088070f9e1fd43fd861502320f141df85d90c4e087c40184e914760b6424f83f30a461c8a10fc0a70c520f141678d930f9e1fd43fd8493187620146d68ce505a22c1c16d846917e20444093818b0fd502ce08388070a9a200440485ed0f5a1b3c38387a10f821e8c3e787f50ff6185412d821f100613a4059840108221fac67087f91476201427f830117660e9e0168d8901ea0e9c0924ce19b9218a2059c809043e200c27488010bda096c3d5875d0f461f3c3fa87fb0c2a2b7c3fc8a3b100a13fc619830101662ece6b98790816705746c487ef07060e74145827f08d236043f580b30fe128ee2f687a10f8228266ac8628843f2ecc12d41079002087c6f68cfb08221fac50481070fd928267188ce0820f200410f8ded19f610443f587cf0fea1fec69180a7031637bc4018e3309ca08bc201840d071a0b5451d858d0b1216145aa8725020e1c4c4a28a2505fe28226f7c269197d37b614c826904ca095c12a813100621e4267dc21f10021f3c3fa8d23014e33ec3f6826d1c621fac0888def0886111c54a87f90eca1d543b087570f821c1c4a882bf078a08cc1688dec9c631fdc0c54cfb9a46029c10f88010f9e1fd4718880319f638ce3fc8b6f09ca08bc129803116ba20145c285470fde05343c84cfb848a151467d4e3196de057c0a887ef031638b614587ea9ae32d744024d2398b2087a67dc4e515be1bfc3ab878d0f8a04646c98e0f161a35c25d9c16102a21e4210fc5a910021f3c3fa8653101217b43d087ad0f821c1c2a6821f08021034201861f172e386c2bb8de10fdd153614f8d60843f20242f687a90e3a1eac3ae87a312a21eb436787070f421f044bf87cf0fea046410f8bb5078a189c5ac8e1b0b0220141ab82d11c5a1fe467d87ec843f20242f687ab0eba1eb438381191b261e8c4df89510f421f044bf87cf0fea029c2a6880309c22b5c5db83bd05b218a42218a25161a087a2a6c8090bda1eac3ae87ad0e0e04646c987a90e3a1b3c3d087c112fe1f3c3fa8e3109de08bc716825b1766348c0af8b0d0a9a1fba718c7ed02b238be06e87ec9c5b364c277822f03262ecc2db81fb0b0a383c4ac4d3f8cd2289439a8d3e855322441544e2b8a922c32714c1f9097519e62bb8b38809f0f1423480c701162c1c1848397009e19e439a4e27887a10a459c4e258c0e21ba70dc6271c3618a2711c28f104516462c887249c431f0431440418082031a10fc21f1765251e14f8e18846b251c11a4e1f85b20f1270ec40d071211a25dcc2bf1bda111c5dc4e1b888e2c3270cc6070091385e30d86269c2b181c43e4c63818e318c15f4e13811203126fbc1550ae637da708c4430c510d561aa835b0949383e2218da89c1b143c2554e0b85d20f3a704c7a10f822f326c6c25902b236324ebc50113ad146e28d8a9517e62e2c22b833b084a25da703c7b916d31d9c39c8b6907793816053825c9c07054c12e451b8a3617f2700c4e715bd364e2238d928c370afc23481f30c3537ae206862b1bf2))) (q (q (ReplayFast.packedGroup 6 0x1d740638c191b2611a470e862701162c32113c117057e08bc168404f812a06844158411016602bc3f388f3022e16a411387cd0f8a1f2c383867312a21d7415f80c7078a364c2348119003a2c1c1848397009e1cb410d867e844f16a404a81a11056104405980af0fce230c4798117044e1bfc380870512a21a6c3ae83c5018e30646c9846901162c1c2d742278b52068443480951056104405980af0fce23cc08b82bf044e1d843ab867312a226fc06383c5141a0b3c4ce8627088e07cc11a804b031e116c46d82d9123a142c4a0445b8886189c2d487e7118636b449282731952148c294849f1239089e4158117082202bc234822717222c1a113c117082211a41c181191b26260460c82bf10d215b42d487e7118623cc199822705a32a2c42542278426012c53d8cdf1239068604a80b3022e17b434f87a10f5a1eac3e087070eba0afc0d08227065a0a2c1148828844f3064208840d102e156c41441a18166045c2f687ab0eba30643d68707057e1e843e08df90f4626fc339869f012a068414581d3042e089c1108817101e116c653882505a20e7635a84890c52127c22384e707391ad62068a251bd5116e40788170b5217b43d087c10f561d743d687070f46045c2328469163a38041c2882513ae36b441341a18b5202cc08b85ed0f5a1c1c15f87a10f821eac3ae871f0ce61a7c04a81230c2a0cb42008411081a205c31486270c0e116c0f988130086229465381a1141a20942738b188b5f0c2419940958166025432985af1692186e6fd8b128b5f194c08b85ed0d3e1e843d687a30f561f0438389bf0eba0afc60c85af08021034303861f0c0a180c30d822904fe220a30dc537167e23142ad82c910aa20dc6fb88b68b5f045c2f687ad0e0e0afc19682290a6b09fc251c60711050cb62f687ab0eba045c2348d930f5a1c1c08c8c19057e1e843e08df90c4e16bc30d81f31b321c4c196804b16490cb62f687a10f8237e434087a312a207dc199832d069a0e2c17e8c88812b02542518535169115ee13387fc8a6b054c650885c8947025429a8ca7081a02cc08b869f030617b43d087ad0f461f043838673137e37e415f857b0342378413f81d3042e18a422386270946296451244a38a522b4c1cec4a307760b7433a80c68343045c15f82131bf21a7c0c185a90c52189c223858103e608d450680c7014e16a4302860304b6095c59f81530342216458f839d0b9515ee05981170bda1eb438382bf0f421f043d189bf012a14d46538403081a1a7c0c185a910f2378413f81d3042e1ad422d857b14b30b2445b457b8c4e111c6fc8dad132e22ac2948ad305aa139c2bd48b78586128c45b4879822e17b43d68707057e1e843e08df90ce61a7c3148627088e2a2229ac0b3022e1a7c04a85a910f21f343e287cb0f8e1c1c4a8875d12fe0afc08c86a71b2611a4510821314b2236c29a8869042e19fc3968ce1072d21e60598117012a21e45b487610eb21c1c4bf82bf1442084c46d8b490a6b14640a9856d0a6a07a40348785197a361a5b4c1170b5230646c9846916d21bfc38089510d3625fc5108b8319c32c1c611c0a705b52e0e4618df9022e1a7c199883f8116031229ac153048215b465081e30a6a20fa5b4c1170d3e060c2d48b1d15be364c6fc81831c2d2c7608c8117057e11a46c98c191bf217b43d687a30ce625440fb8333160e02c431381f30cea031243cc09510f21d5c3ac895112fe288452c48798166045c34f8095030621e458e86ff12a2296652c8b4995be21a252ccdfd02a624744a78a58963b045c6fc83ad15bf09fc33b487988d20e0c67b8d931bf2060c2d485ed0f5a1e8c3838e01057e084c2e0827f0c4e160443c8ad38c0e21fa43cc5650a1a172a2e0cc23046902560598117012a212c2f687ad0e0e19cc3d087c10b5221e422385c1057e1f4c41e8627151307cc11a8a0d018921e642586b58bda38843d045c184fe21e21d6cd931c2d025605981170d3e02543aa87610eae1d643e0870712a226fc4bf82bf1442088410d822d0b82236c1d6840d15110eb646d8df90166045c34f85a9075a0cb43148441088e01ec1f88787123a0b641e283bd0c4e2b5c2698594875b0eb44ce45c18166045c04a87610ce632020c8c4eb15bd025605981170d3e025437e87010f821a6c364897f1442320c46d85c1081a1ad448e8a9b045a01140cd81910996134c0b2892515a6130a54dc8db151318a41d6c8c30c4e36b42c083ac8d6b180c3028d348b8302cc04a870112fe288408b84691b261bf43e0869b1906230c60c86a70d3e16a42e0891d0d6a1dfe1a6835116d1170605980950e0225fc510811708d2364c37e87c10d36320c46186ff12a23064353869f0b52170435acbfd0665170658380a7094e096a199c3970e5e1cb43868b490cfd0ca61108856812b02cc08b86a70d3e035c30a82bf0426088410d822d0652100420685c1012a110422386850de60a5413783f106661f1c4bf8a21118621a4512856d0a42181447688bd166a2a6a199c1170d3e16a430a86270b021ad419988c31b5a0eb61d689248667189c08b86a7088e01ec3c3867f0efe22941998a88914b17b43d686730f421bac3d18627022e1a9c22386850d521a0460c8a251b5a14a432b80cf165e093438ccc5501811ad646d88a51a8e23542f68a250f46148c2948b8287e3) (ReplayFast.packedGroup 6 0xfdc10984cb0f0e31ac1f981930b2a05a4333418f8922045c6428213031e20b441588290bda19ec37487a0831f12446428213045a086c0c7840b0f8e25fc51087c392621ad614188848817045c313858108160a0c442867b1105102e08b869f1bf218a422386850de6231c498832d052a288420687ab0eba22920c7cc85043608b408b869f031e1f143e587c712c61d744bf86a718322884461886912621f942078b350c32364c2348dc506a22c2c48e418f84de321410d822d0426045c34f8df90c4e18a42c084470d0a1bcc14a818f118619ec45f418f881e18a43138c85043608b408b869f031e24ac2f687b50f56148c3ae8a2506a211a20c7c1170d3e321410d822d1bf218a422386810c4e1604109867b10d2063c3f28b351b8a247435a840f0c52111c2218df90816343c12282d90eae0ccc234418f881e086c1168117014e31546e2891d031e1ad6291854f1449063e30c87bf0f7219cc3b380c5031e0e9233dc40f0bda1ed43d585370eba36d42e64491822e1a7c248884d109620dc20785ed0f6a26743d087ad0f56152422187c10e0e1d742ad4491822e1a7c462822f118624c4642840f0dfa1bfc4ce81b50f82258c221896f1c350dae3fd87f50f9e202c40487ed081e0a3c2f682830f6a1fac3d087ad0f461eac3f8828d0f821c1c367875d0fde383c31381191b261f94715852303162a0440184e91c02153c1f98d3e809f02cc248804e86bf2bb41b5835f041308244b2449181ae09a4543404f809e02cc33d87c28167013c05984910d53244c350ca210cfb1eb4085867317e1124602784910cf709fc70a45f984ce26f452882568b8328345a345af93b237d2248c04f0c0e21f414f804f10c2181c54588431046244c0598a210f5a1c1c30a8353057e03fc0018429087a180c6a8445b83360fcc05f8b4686a7244c51087a10f8218a44308a8b10861e8c4a887ad0ce61f84116821b03ae029c6018b4683af2184616825a834320ec48b884481270684418880f13b20d4c62c404f809e024c303827f0091033e11082d081031c143ae811717720202049c04f128e013c05980cf0822024c22d8c59014e0f640eb826d128629dc43343d9822e2d14116869b07b1116e08b8233044f0afc380869b00c20302049c0b3009e033c201840d0802089c70c845b0922068404945299bf21702049c26f0c2a010c09180b502462dbc6df86050c062cfc30f80930c8607d2248cc59009d116e22d86fd0dfe1c043e089510d3637e45d7862717ce1614296445b822e0afc117845a88c3205c05a82c088b706845eb43f1816a00521dbc80f10621f941a9c0b50ea10b464cf82be844f018402740cf822e033c0308227141a1a8408c42278e021c1434d875d1bae031a0ebc80f10622124321856d0c3e1814301843d17a506d6119839314f20afa067c60700920a0406787d50fa209a462c89d9016a1bea067c11700c2033c55c8760819f033c0d0c12b0fee2dbc54580310e89033e08b84690c0e0184024811703420a0415f899d088e110c1bb8bd71b7e086c1178d990d0a1aa43028603167e06d453186970d321f044a883c5160e0b0c19982d7019d06d662c8b6f006209a41d880bd012605340fa87750c86319c2fc8bd10dc6132c4e487428127058c43380290125033e223844306ee033c32e8a63049a1a5c34c86eb0f8225445978b071b5906864ce84470e0a1d74030808082571fdc4e5815702a61d12049c6430c3d02062348c190dfa1bfc38087c112a21a6c031cc151bf2031c1e28b0705860202030c0a718b1013e027829f0166045c34f806300c219dc15b85ed0f5a19cc0e7829f012604ac0538b450c0e229c60e854d106504ae3d686cf053e181c4bc825704ce11844194093822e17b43d5875d0d4e1eb433987a10806103406082a305421a04334829f014e0edc303897910e21cac62a82570922099c3cc8833025a32d2030c0630166013c14f8677022e1a7c2f687ad0f5619cc3ae8469107e045c2f687ab0eba119431184690d4e1e8c4a881f70f5a19cc3d0895b0f520a8415186cd0d021afc53180c50162315403082210cea0c2434a830706160ef40da84910125018608b85ed0f561d7435382a305421a043d1895103ee1eb433984650d9a298c62a80b1015e031433f867b0cd21cd435f862308d21b6c3d0895b0f520a7c030838506a60d4433a81d70256116c65a406183ee289403081b50922075c29e839700960c24183830b077a024e25c85dd02de1a32031c04f053e19dc027829f0342104405981170d3e0a8415186150bda1eb43d586730eba1a9c6458e130c2a02cc08b804f053e0a8c150869f034210442f687ab0eba1a9c64587a3137e1eb4339897f0182104430a82950de619f420086a7081a0b4432984030d3e02c405583bb00c620fc23380930882011c1f8822708b7181c4bc42d18c0e22d2113c60710fe21c46f141a18166045c34f804f053e185433b8095822e17b43d6867317e2045c2f687ab0eba11a43d68673107e045c2f687ab0eba1a9c15082a3053e322a027c095034220ac145804e81030c2470d8332809f02540d0882b082202cc05788f3022e013c49582270f9a1f143e587070ce625443ae82bf1382031c1e28d9302321d941178080844f0684027892b10d202544158411016602bc3f388c3022e089c38087050d36)) (q (ReplayFast.packedGroup 6 0x1e8c3d587eb0fe21f044a8875d0fca383c0c58a811006126c29f854f003e0f12185c269003107762f68885012b21a404a882a835b0f640c680811909018e20786991466254468787ab078a17b424d891c803329b4000c6210766006413486210766013c0008063109a0064538886b15860a2c41640cf84aa0c2c12b40638c420ecc02780010032018c024827f10d6095412b80310c25018e31083b3009e000440581ad022e018c208882d04aa095c01880a70f260774067886a80c718841d9804f0002202c0d6811700c61d8438382bf04420e7612a825710d60c2e0188bc280c718841d9804f0032000440581ad022e30646c9846908c22374185886b044232144b5806286172db448f82570322029c34c8a52835b0a64132805197820952004c28d051e095c5668255076e00c400340018c420ecc185862107660064000840f009e045c134800908d20144048808b19ee06b4292839c835b06b41cec28d08c221620d6c25504ae00c40af814d014e1dd406386990d3a2544687866f09320f12028c28d022e179c14f88850532103c1ce852510622a5454f8a4510b2020c3b2874510ce055c0288517035914964a1825504ae00c4291c14d0ea10e7608b82990c420e74132816508c2216402582b71a0111861f38ab2873b095412b814d073a0a3c230439d856e095c12a803102be05343ba866704aa05340af82570062045c35382a305421bec382877480131d843398b78800318841d9830b051e103c31083b30032179c08b828d133a0a0c1bb8447110a0e7412b8255014e00c43a6840b0a46001c1db83d9000202043b08c850ce6086c1178b950e69001e4a189bd0e890006207811708d20a3c14682570a4600c4053899d0886111c1bb83d900c6321410d822f0e0a000400380090faa053432f452390aa0534230440b904a218c3f28774873b18841d9826900310106058804080c71c0434d86ff12a21bf43e0811707b2018a183c28f060e1faa185c04f101600640dac269051e06d43f54307851a2b3412b82170fdd06d612a8c590316053414687ee831f15a42e840958fca2cd200cc04f0c9e063c0da829900320cb4146893114421eb43398267148a298c3c980a71bfd006614f839d022e1a7c04a801902df2a2c4344019881e045c15082a3030617b43da87a10f5a1e8c3d5895b0f8219cc4a8875d17da36a40fb80190c4605bc20785c682df045c2348351183225440fb83f70a4a149c41f895103ee045c15082a30d9a19fc34086bf0e5a0e5c0628a6306120c2c1838c55077a12e42ee816f0d15025614f886b012a221c0a9841104ce20b412e87e5075b02d43c9439d90161fbc3f8828f02a6099c3f5836b84ba085e3f2818a836b060c0da832d022e0a3434f88c711ee24c451087a10f5a1e8c3d587c10e0e19cc4df875d1bc20afc60c8229042e074c1b58a83123e18ac1ce436b822e30644a88183163a364c23480631c02029c4fa891e865b0a3440541b583060dac08b869f065a103c147828306e2288443488851056054c3f28b35150224740da87550ec21d5c3e0870712c6189c15f86190b02084c29b8d41148217342e489711a1906d643488c3081e26741bb818308d20e0c33d81b51256090420583ad0f8a258c30c85370b9a078c2e881c7038214042d3440b8dfa1bfc3e0896315c106d64ce8443036a150c70d87b30c310dc64ce837708150cb608b869f0306231c498832d1442103420187a10f5a1eac3e087070ce61d7431482bf0ab6111c709852886d71fd43e7880b10121fbc20785ed05060a3c3da87a10f5a1eac3f887eb0a6e1f04383875d0fca18a431381191c1e364c0c585811c562a044038803192a153c5d9418f809e063c1b5852306e214f6146884c86e30a3411081170d3e0a8415188c711ee24c451087ad0f461eac3d486730d9e26fc3ae871d0a7a2ff4498829f110e23dc46382a1054619a41b88b550f0e13a408e4787923e2ddc5df825a8eff012c279819a86e3045c234837106962bf229ecc1909de2d9c70e819b0a7a01144cb4523822e1a7c15082a3053e148c426884b106220dc41e8833081e17b414783b700321eb43d58a810ce61d7442285c788d220fc38245238a4610441478095822e1a7c04a89308a47045c34f85230b8e21a414f888510561f9459a8d8e8e6b103c34086a50e0a1d543ab895112c62cf430c80cd0a9e14fc5fb89968e0b19a439a840f183211a433d8997072e14fc374c2d51c0e186233dc54f0efe2af2333c40f0a86139430c89850f7a188c3ae8c8c8b8f103c08b82a1054617b43da87a10f5a1e8c3d587c10ce625443ae8bed03ee306423483510b8e2ff41b8c2a1054619a439a83708b8f14ec4ac4523822e1a7c15082a3053e23dc4988a210f5a19cc14a86f317fa1a121b5c2a105460a7c3fd87f50f9e202c40487ed0fe2103c2f6828f0f6a1eb43d187ab051a0ae415b87eb0d9e1d743f784690fca0d440c58a811006150c2748e010a7e066c0458d3e831f013c327836b031e0a34498884d144208844ab418f822e1a7c248818f08220a3c196893089232134425883d081e17b4205c7a10f5a1eac3e087070eba0eb20c7c491022e1a7c0c786fd0dfe1c0438287c112a2258c364897f0eba37e45108c19118624c4495840f0c4e186459e84690b02148c29b838306a217342e383350e56) (q (ReplayFast.packedGroup 6 0x1260fa8049109a0dc40008347925a08bc134834716b6247c46e8d3100960b545c4873f0eda31645b780a7026e29722edc69b0d922cb20fac80b009301240fa41b58fca176a024c1b5051e0a3414180490d17008c1dbc3b704b5184e5d182bf0b1a040c08986130d26102430c466f904a218c3f28cf31bb2096a00cc22f09ca1c0c38e85b70dfe26fc1d28d570e021b245d1858d0c261864204896f0b0a000422c80190e561c34361872f18c20e52309c4e5045e000422c87bf0f721eec38386cf0e721d9c38e82bf074a16dc08181130c26239c0cc438785860b2424e41b586e206d4000866f051a0e1c2a1867a870f0a0c024828d051e102c0004019845e13945d1858d0b0a012c16a868b17aa04ec1c383910d2e18642048725132e197408180188d2f1efc3dc87070e360afc18781031155102e1348b6f18b22d6c09b803108161a2c40d8dcd10b11a2e5348c4a8cf7218c338cb6f02ba05343ba466f84d20d1a333c1c10c57233c0784613807202fc58385288bf300e401d81988bbb0a8415186810da20a7c1178b61161a2ec4244878b0f1a1b744df8a2e8bb70fc42c8cc3104b50dc613483708ab713641178d03033605ac294c04500962a5a0c3c49d0c32061c1dd80c68a472fb44c18be089a700f401c803b0d8a066211cc2390dc6377c12d437186e21176004884c86e30dc44938429851e0f665b78c590dc605341cec28d10c90dc61b8892d03eb07d4146886686e30d4c000822f179601241b885e708b20e740c6891f06fe2c842fa8da3197e0eb20c6c4d903190dc61178ce7051e0a341b843c385320ae4132867101890dc66de882510c608e46798c5886a70c1c40541798a3208f41a98179034d0d4e28c823d1992020a04ccb0901310d1e1f28b7c86672eb421884210c0622f2185c5db07850b461628547138e1e32162c229143108d60ae814d0f0908b65ac8af1047d087e0a4879283e70b1416484b8835b1924552418d827e151c5c2418b82b20d1a091c48709a62e1a011c0230233054c0a481570e89008e418815d0a45000600080231086046409180d70bf1048e145882282330004011884315162182059c1f30469018e089868080470004011828d009f09fc70a891480471884000804f122620042f687ad0e0e008c0c183b310c2018c48a80b30d5204dc411860704b629441a98029057e03fc00640638002388c1478063021f0a0c43e40638fca29443f28c2b04b5013e5b986210766000402789150eb6188400083b3009e245414680628103054425540638c420ecc000804f122a388c06b88610fca294462c402380020a7c43e80230c0e27c2011c00105320a7c43e80231002018c354813710461f94528825a80c7000414c80630046244a031c0010c420ecc0278915053e21f4147882300c627c43f28a511501018e0008801030620e403182b91471018e31080010766013c48a88010bda1e8c486818310721be44df88b30fc223940558063083210246f240638c4200041d9804f122a20042f687a3137e060c41c890d15ae02ac4a887ad0d9e1e8414f87e111ca2be41de82b7092a32d40cd8799008a04b435886cc804709a45b78c5904ca00c4098879a803302ac1684001800204dc12d800100c60c2c0118019022e1a7c053810f0bda1eb43d1870712a2046457f8080821f043c1858019109620ac2a68b348233045c0e882be821f008c08b830b00c6006434f828b0822043c1b885ec821f0c2c00c828b02de212a040c1170f561d7460c87ad0e0e0afc33987a10f82031c5068371081a156c31484470a5100661d980010032018c1858023021e045c34f813704b6029c1ec80810802100c20681190006048c074818b0dfa1c043e0869b12fe294c51088c31536386c495418b822e04dc642821303a2063411780c714661eac51088691b6624aa08cc00100c60c2c01180190c0e043a040c3d9022e1a7c0d68bb90102031c64286970d321a6c51981d1045e1f044a887590f5637e470783c508d2119451082c3160e0ccc434892b1b5a0b544928ca91239043e08b869f118e23dc49885ed0f421eb43e087070ce63214020821b03a20634116886b018e029c05780ab1502247c09d8c550cba1a043788baf0529008e0008137004638bc031830b1012008c3f68a090bda1f3c088841105160dc2011c0191ad2000409b801910160c2c031880904b6043c3f5818b0bda1eac3ae87a312a21eb438387a10f82029c5d7827f0c52189c3f7802308ba0afc3018605042623e44764023824e2ed43fd87f50f9e04dc08c83c5077e0b3c01183b11b4a196c32e88030d020b642c8410f8bda1eac3ae87a312a21eb438387a10f82029c3fd87f50f9e26d40888411021e008c4628bb9077e201c6cc83b1043e197409d8802805303ac214802911f207140f345c784ba26f41d6452795161fba1d6c3ad10590776328895e80c7000409b829f00c61fc40ee88848923099c4264063800200645b980630c0e04dc49881dd929e1bb2031c6071015007e01782f2803318540008019003e045c134869f03ba0a3403182670921018e1348117081e04dc12d80a7035a031c34c806312a21c9c68741dd803e00640008269026e0a3414781dc8933096c13383b683bb0a7c12d80a70d56077200fc40f0c2a00043fa87fb06160cb440487ef15f2288414782830f42) (ReplayFast.packedGroup 6 0x1a4e14f87f10c27181c00c41a59806017a0b7c5ed0f5a19cc6b34019803205bc49683810c26001c49885ed0f5a19cc1338693124e05ec0d28007126217b43d68707057e040c28887ab0e3e1e8c4a887a10f820004314892708b226dc46e862709da249c3f485810b1a25f44558b47123e02fc58241a5842608a44358153034a097401f8b2a8d2700640b7892d0702184c003822d12611a2e0858bf08c27001c49885ed0f4625443d081830002116414c829f05420a8c4438491151a249c26a8a8d124e16244ad88f7118e1fa454f82650106059404284bb1b821a14340848f0e9e31545f44381901605be0b78019051e20a4146828310ce220c0a987e507e20372139c15301b905be139816f0bda1eb433987a312a21e843e08bed070218a44b1896f0c4e16142c687070a22156c053828d003217e60c185dd84ce008c12c455b98062ffc2964511822608cc15f416f851a0064003816e870300641c0828d0532144426a826715162a344324511803209cc1c0828d0572116e0c182671472008c7024381853e001c4428267051e0a3443480951c0509ce139836b85061fc2139c019051e0a343f587ef04ce054c1b5416d82da220202fc6270c5216345a34019800e017c00c884d126224b427785eb0f421f04139838117ca21343f488f7000e24c41c084ef0bd61eb4383822f057e044c081800108b20dc435f84ef0bd61e8c4a887ad0d9e1e843e081f5017e2d1c31443f589de17ac3d68707045e0afc08981030f46254436787a10f82000422c86270c5216345a3845b00c604ec62a4381800e24c427785eb0f521c743d68673045e249c47b87e90572031402588dd0702247c27c83f50a6e16b40408d9e87eb012c46e84ef188216ca1c0c2a3054208bc27785eb0f5a19cc15c80c5008a1a0437786cd0d7e0a7c3d189bf0da60a5409f8547070232d2139c80b003300640da408b8d62186420482730912087424f83bb14b5006600c808a81ef0a0c419408b851a0a3c141868b106500661fa805f0c42001c326800108b208bc00c808b158e13bc3d087ad0f461ea429187c10e0e19cc367895112c61c7407b88c50c4e18a407f84410ab6185c0fb85f90b1a044c081822f00c61a4c5ff80bf0252315207bc28d09de124c11782a105460ae460a804101ee06640cd8129028a2b6c0b840f792de08bc022804b0a5236642db85b50e1e185c07b81f7077a0ebc349408b851e001c14682830a2100661178621000e193400c8ac709de1eb43d187a90a461b3c4df89630e3a022c56387a312c625bc3d4871d0f561c7c4a887ad0d9e1e843e0822f09de148c00088c50c4e18a407f8103022616142c684410ab6150c30b85ab0fc60d641b883af17fe1c3c45583bd017e0c4407b408b92de0a34147829f0bba13bc117808a803308bc00388c30fce23cc48e8d4109ca1b1400c86128d8b0a3c415829f110a0a3404a8d8e87eb1fb41fa8217851e0a3414182168cdf0a3c28843f580be061c1418ac70f46258c4b7828d051e1ea438e89bf0f5a1b3c38387a10f8208bc58185230c42001c326800107ea18a415f844101fe156c2a185dd8cde21fa2adc9a70b6e10044cd43f5845e200c045cbb1054208bc2a189a7070e0e942db84090e561b0c0b881990072022c2ee4187800e202202fc007000211640c383f500be21343f488f7126224b4269c58909b208bc64c87a90e3a16cc2da83510f5a1b3c33987a10f8208b467282a30a52156c09b82b918ca096a02fc1b5000e017c425828f045a0a3414f88311066057c1db405f8b12124c003800108b2136411784d3051e0a3429182830a222b1c11687a10f5a1e8c3d482a10546256c33986cf12a2258c38e81f312de16d42d985290ab604a415c861700822cf402f451190d2221404a8a8087eb202c0c388070fda001c26c828d101217ac3d087c1179a0a3c10bc7ef0fe21fac10b8a80830f14440c384b51a66001c0008459109a1fa446388f71262247c496822f0bd616243d087ad0f461ea44ad87c10d9e254437c871d0f9216d42d9816906a208b45de82a30ab6126c62383af07ea0ef20c3c187036b0a34433828f10520a0c0da88828d6310642a78618830f12d46998007000211642c48187123a21143f188e90bd608bc11687ad0f461ea415082a3057219cc4b1871d12de16d429480c4830f12d400386210a86061c4258d65056e08b20c3c543090e16241178c930b662e1415c878b0f2e1e344ad8673137e258c0c387c88d57344c3e345119016001c40384b51a6616243f6822f1012200c2f585431ac501266f38810800f01240038511156a000234fc15916dd19263228bdc800f1a7c0038001009219244b4412b85aa138c659849d015602c42c140638206018a003c049000e24b4147828d10521fdc1f8812a800f0124000800705a2141449342d184da060c004400794e209b40c18007152a0b42003c26d15860a3466d800685a30b4400488dc85a30b4426bc82d051a2042168c2d1123e0a3443142d18b120b44147886a85a3135c16846a9802230f2024c0490d3f31fc0004699914e1a6434ec6030c0a207a34cc431148d1a5e2b6837f8c3e10c45cb437d8bce11641bf837c8bb715bc1cf806d06de0bdc01a88e3148108e6413823910c9012600081ad009111562ed8700835b09a40d64371820611520fac12918bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126c38e844708862844586452798fe012228dc8d100be23621fac6030c0a0fd222ac455057d10a6110886488170294024434784d6146a0d5c283051a19ba024c0490f86012420540518d0a0f42024c527085201241a385af09ee09a45908051035516be3108d79000e24241f085ae8853149c1be890907d601245e58885085210ac57e437d80be0df449645f58ace12a22efcbf307fa2e022d7c30319ad15e63088d388a4f01241468dbc85a31f943578a8080c30594666404980c201241f0862105a214164c7882d05162f221e0c22f13ee29cc642404980c218841f0828f051a09a4168825716de263c05d804887430f2c0ad82ca866f02ec00a42d187c20b446c5830285a30f841d041ad873e15bc62b406180c218840d685e5066e0b4448183c10a090b462f2805f05a2249c49683c18a2e177a0d6c57900c306b42d785270baa174c0c38061123e213446e826900960b5427580cf10d608845c48d0880c309a40048061051a19ea030c2690bea0184147875b04aa206c3f28dda80c30b54030873b12a62dcc5b240618baa01841e045f58bea0a3442c45f5851a2184207893b04aa1cec09b895316c906b60d685790bca0f9419bc26d0bfa3314481805f066d15e600382d1121106b60c381ad16e616bc2e98579036a24b22bcc05f11a2242448088410a8615e43ee45af800e149e48484d3851a12f6147885f1552208222ec2a11a9510a6307861107eb34e41e54307886e109458742278c1e18446c040b7816e1e420c3c18704d220220c3c187060e1ffc404880b07c236143f582811ac100f601e803b0979061e404818700be18843498269100e2c8c6b741dd8d861e220d2c54f0939041e147880a81271784658405f8126117402f81a5053e316a02fc22708ba024c2f085ed0f5a1c1c000805f03ba18541d9880f106610d414f8043020e03fc05382bf04b608a401141a59846041e2f081070bda1eb43398b95020e17842f687ad0e0e14443d087c10f462544339800108b20692113c1070d42024a0d1c1530c0615cc30284ab034623b2049c09300be06862bd884a8127017c0ee8107000e09a42ea85e518f2089c06b809316de31640c5813707ea2d741eb81a110850fd642387f70dc5089e1348a5f044e2d741eb883b1086203c1c68b630822261a113c847104e2a2c0b6c28b10c9017e11781dd020e16a4310822700be17542f285e1124a05b41fa89130ca6293464288db0dfe0c044a889bf16c620ac30d88690e82247427c889287eb089c02f85e10bca24940ee86150766181c44283f5086a000c46588cf030208d412d86b916690fd602f85e103ba089c1b8c607174e22120b6c05f0bc20774052c29f0ced017e083818303ba0ecc0008459014a05b42f688c50f421eb43d180ff0216040c08987c10d9e25446fc86c508ba0034200843503ee229c1fa88250d6e017a0b6c0a50002089c083822f03ba18541d9816d08ba0dc44158435000603fc46782bf03021bf438087c10d361b2431385811776236c5298b1516850dc622e8295850222120b6c0a50002089c11781dd0c2a0ecc492845d110a2f343e682810e0e20ac15f843501fe000a00dc8cf003502960008107045e077430a83b305420a7c21484b508ba22143eb887702da13bc3d687a30ce61b3c4df8371009601142698813086a000c08f8aeb052a06040524371818a07d435f837089a7041c33e85ec88530a7c22e88850fae10a4440445d8c0e0772214c4ef045e041c2f687a90e3a2f84000845909a5091e1458868844f041c11781dd0bce001c13485e50c0e221414f824718f22d7421488d3022e089a214c26903ba31e42f381070c0e221414f8281149a09fc2d78860848f08bc63c890f149a321446b86ff152626fc48c87411bd22192095c543048e106409541dd8b5200642f081dd12621ad40ee85a900321784205c931051e0a3404ac869012a0f0e11a825a83bb16a4310826903ba10a4282845c83bb16a400c85e103ba0d1e5e5888483bb10a4083826916ba07745b78c59026e02d41a388dd0e860a343f28858868f029c0258a6f18950776310810708520f0c0ee826916ba20b440d828d149a20447118b6d0ce2150c20541dd8b520a3c2fa834703b90f0e21482690c42041c2d48b5d045e060c1d9829904ca05940bf83c318b2029c05a82cd0e8634f46a943c3820e10a41348b5d053209940b28527045e206c278804b0785149e117828f015e23742788d52885316a400c85e50c4210a46bc41078a4e17843108d6f1012194429385e1101209a43828c79020d1c1629385e110121a4e13483528ca30f5c3f641078c0e221414087eb16de316409b81068a0b14143288c6e814b0294440430b85b21514185461389f6276a293c0010b521a4c00c80070766202430987050fd610d42f687f10c2a1eb4383871b04fe149a38dc7ed008608bc5c747058c260a043f846138b52184a01cc37300710636112818c8de3139c56e46ed8bc62bea36ec5431a3d017e2f0805e8a530b1c69f412f8baa04ba1c5c379071500e601c85288d2f191c34b42ab86e60aaa28dc3e10a35160e1648582801b060c00643338c8e0cca369c42d13111b462b68d068d0b0d9c6e84295856e0a8c150829f0d9a1a1435f86f3052a06342a383a5027e31420b6c5eb09aa05b2362c03900761f4c11784ef0331) (ReplayFast.packedGroup 6 0x1c946cd84a08347238c0d1401b8382006c3ce41a3800e17842f687a10f82189c2c0827b04f2095c0f2806501060984108411380d205746d540f7800e17842f687a10f8218a46728063800e17842f687a10f822fb43d189510f5a19cc0008459184a300c14b400583460014031828f05162134545886a80c7001c2f0801900c6044c28680f6822725b41b84063800e178400c8063051a044c0af83b7028b14344b6411380120a34133883080c72a0c4264005800e17842f687ad0ce61a2c00385e1034600642f687a312a21eb436787070f421f040008459000a018c14682210fd2051446e84f3009608e43bf8199057e04dc081811304b6029c313862903f62d1a0a2ca2b15f9018e0318005000e17840d1801906fa001c2f081a3003205142858063000a020430887470a16342c25982e5163d051603181a3000a001c2f0801910b208e40a2837d8ace156416bc611163d08e600385e10bda1eb43678673056e0ae43bf8b1514a505163a68063034621ac00385e10bda1e843e086290c4e216c42a87d5000a00643d1896312a21eb4339825b14fa029c11c8c2518062ffc672858f132e1c9c20c861880c7001c2f081a30032018c285896c80c7001c2f085ed0f5a19cc0028a81014e2e540e781a3003232a411c84dd09261eac38f86cf0f421f040a2881d00c6206a0a2c0070bc217b43d68673000a2a040538b95039e068c00c8ca90472137424987ab0e3e1b3c3d087c10fca02d4341874300c7012c5298ce505720af403186270efe066409486bb096e051416b830e800b068c00283719be20d3e14689f2800b001c2f081a3003217b43d68673076615a4654815f04b6029c61282a7102602d44b680050a16003443a834781fe294a153c0070bc217b43d68673172a1e8c4a887a10f82000422c829f050618a44938c0319ca2d1a0d1c0070bc2000402f834703460a0425141a380be001c2f08001068e0a9c42488290a6a0564433825b07e2068c4a142a7800e17842f687ad0ce61a2c00385e1000217b43d68707068e017c1d98829086a181c30186150926220c001829f04fe03fc1538867057e057c302821304b623b41f843478aca191c303861f189210d4140869881ef03dc426401f86ce007a11ac05f020e0d1c40382170aca191c1bf4217842e202a083c1070ffd089e1d185190b9506b62048444820f041c1a3805f100e181c34b8c170fe1041e405836b020e202c00385e107020d1c14687eb0fde1f941378227086606b411a82e706710d1e00385e100021ffa199cbed0e1a302c6c842358fe21fbc3f585db044d06a64408a8f1065061e1ef8d84814b119c1a78396800f001c04a80a5009206a40c3843710b906a60d480a4830f285c42e40a5800e241c02f892b012a01240c380a5066600042ea85e5124a13fc1808c331ae608d41a3882a846b0ccc489811705162d8c434873f0ada1c1c15f8785078608d41098c1e868f357459a825b074e1e12052c0a5012906a61ef804882db0ba42898bf8812b001c498828f000e0a3404a86b481370bf45514007809233f4003804901362dc40b683ed134231641b880bb0ea105b604d8007014a01241f68347009a061c6c289a104d2316405d81a906e205b419b43718c06181430e8a3f002505b66c2822f190a1bf43e08b59104e1dec4ec816c835306a4411404d8c862f42003c04907ce026c0268615134209a45b78c590c862a4c5ae8031017a001c4f5890112062aa40c6885e800f017c00385e512450d1e04d804907de19144d0415b82b60f2c14ac2e319f1026e02483e70c420a5404d804907ce0df428289088137026c02483e70c420a5204dc04907ce17dc14781b5068e026c4c78825101e08bc1348ce716ba0f621a3c0490bee06d402f84d281370f9c2878a931c16094c4e7402785d20c8418d809b00b2009c4e7429584d22aca026c45510810126026857b052a01340248adf10d20d1c41580b907850d1e0d48048852b013414a804911b6061c483805f000224ac2e985d50bca24941a3891d0aca129c53e43479096012c489811709d60b5468486730d9e294c053825b026e08d40cd822110d10a560268049066624ac02f890707ba263c1b841a98c0e0a52026c0490c4201340d48649068d06a6026804914ee09b453887f704ae06a442f86af051620820d4c05f000e17941eb8922809b10a4024804d08aa06a4420404d8852012402681a98c4206a41f082690bbe2df418141a987c210b41fa404d8852012463a8187009210a463f840b0c42146c30388850a4e241447f822f09e20e341e08117009a0bec2c481a91205149e02f828104d220a462c8cbf07e110a6214804908aa2104303888507c23614140880e88ab017c00388490bca319c4234429809216bc32189950a4e16bc2058049030e181c44284550c8610a413f885f169a0fec30181b3087a2e6a214c04b000e0a042f285fd022e09a4633891911fa10a44ec86e318b1115646880070bca319c46b442984d2319c21484548bfb319c48745af830e102c02485270c0e221469885af07c236142fe8281103517f61f08d850bfa0a0441445fd87c23614117804b14be2dcc4aa45af9a62146c2d7891b1222241408b800705aa174c2ea8c591a12029c3398a528b5f012c02f822f12021f7c45788ff190a045c1c68b310e0625544a2804d05a6)) (q (ReplayFast.packedGroup 6 0x1bc14c86270b020672077c025000e17842f687a312a223dc053801b10d6001448f89bf0f5a1b3c33987a10f8213a409f8c25023a297416c8afd00ce03bc14c86270c520fcc2ad40ef875a01be13e81c90105014e029806f109902ce307836d0afd01be10f80dc80a721ac00280070bc217b43d687070002060c1108053086603bc07f82bf04b60a640b1813304f9014e00385e1000201bc08f80ef0846183c46440258036001c2f08019000a009429b8af90802183c2bf836d01e2014c05a80f280a7001c2f08001051a014c053874502de233c0e4820b026a044c0114025800e178400d828d0032009441880b3016a055e0ab80dc81670a3400d80070bc200640128831000a17b43d189bf12a21e843e080010166014c053819f0e8a183c0b782990c4e1604113820301e2108c2198b1e81670a3400d80070bc200640128831000a17b43d189bf12a21e843e080010346029c3a280b30532189c2c0819f047a089a0cfc8631b9621641e284e70c2e345a0cec27704aa04d40cf819d0b95068e2ee8830804b0a3400385e10002009405a8053017b02d4016825a804b0a3400385e10002009405387450c1e044c05e816f040e233c07884230866004a0b7c60f0c2209f400981c9086618aa089c007000a0a3443184e90faa17842f687a3137e25443d087c1026e04c40998a5d04fa372c14c862701ee160455f8864817b0a343a2860f017a081c041806705ad02f614687450167183c308827d002607240338082804b001c2f08005051a060c000802500a703cc21184330057183c58f402584b6058c099860f04fa184400980671b75006e00385e1003200142f687ad0ce61c1c3d087c10002017c1d981cf003620b440e88250fa2044c05e815d11c6009400b880f00a6029c01581e10382020c04283a90f6203fc063816f0c4e0afc60180b282df203c40e800705460a8433a84e708b5014e012880f076602f40ae80dc804b0ecc05e88e302ba001c2f085ed0f5a19cc000816f03c2070404183a900a6029c01286870141014e04280070bc217b43d18005104a13a437c815d0a6e2be420489630d621f4440b881d137e25443d087c10346189c0ec82cf05aa00dc029881a83b307ec0558cb28347001c27485370bc217b43d189bf0f5a19cc15c8b61018a087401f82cf03b102f63bc80bd13bd044e00385e100360064089815d1b5605be0ae802b04b5044e3bc88e313c5038e00385e10bda1e8c4a889bf12c61ac427486f901261eb436787a1056e01740cd8cb5077201143cc86cd025a1972049c1ad0b06128463b849c80bb001c2f0816e8037001c2f08019000201742ae856f0126006c0e7802309320022049c7e5075a232421180d10125006e2b7855d0a6e1f9400280070bc217b43d189bf12a21eb438387a10f82000402f8af90802102420c80e301a200446bb86fb059a13a447181a30c4e1604089801b014e03dc68b877b0e8613fc260401b8fca0b0400d80f51a8603fc24484871b2d068e2ae856f01a2238c3f28011058200146bb8537000e17842f687a3137e1eb433987a10f82000422c805f05460ae408981a31a8612740e0879d0776233c1d489668347122424383328227077c072825a81c7001c29b8af908021f9400285e10bda1e8c4b189bf0f5a19cc38387a10f82000402f807f0df61dd416084e901c60a64313811301e203cc07f80a7057e03dc045411380ca36ea071c27d03b6199a02ec0070bc20064000805d084610cc0d180e30226073c01187e50ea209040f480eb01b9068e3f288c9178a1e4c0e3806903cd038e00385e10bda1e8c4a88401167a07dc00084330fca00144b189bf0f5a1b3c33987070f421f041d98af917da068c07180e702260be437d82cd0eea13a437c86b1042218a4313858103f6126c16a83f30e86018c1d18c2904260af42e6846f12ea0c72108c0070bc200042f687ad0d9e0adc47181e503d21e7409b83a914c9068e08980070bc217b43d087c117da100457c81830f46254459e81f7000210cc3f2800512c626fc3d686cf0e0e0ecc17c86fb059a1dd427486f90d62068c31486270b0207ec24d82d507e61d0c03183a3014e30a410985cd08e611bc0768ba50639068e00385e10bda1e8c002877509d21be4166895108022cf43d6867300020a8c15082b70572031401f804b008a1d0c32f83a3063e04ec27f8cb502d21dea02ec7e5039e001c2f080190346017408980230ea209040f189710f39068e3f281130f25024e079806d15f9017600385e10bda1eb4367800100ba0adc15c8093014e044c3f282cd03060b2c471801b03ca078c032813700b21dfc3a183a307c60c72049c093000d017600280070bc217b43d189bf12a21eb433987a10f820004313858104222e5407b805d00fe1f943ba877b00fe1f940d1826111c608e2130c0650f3908e616681e3026e13045a784ff0e85068e078811f0f3a238c0f2405d800e17840008113000e17842f687a10f82189c2c086290882060c47181a301be03940f2879d075202842e5847d06320172108c0b10156029c00385e10bda1e843e086270b022fb40c187e5000a1e8c4b189bf12a21eb4339870700020ecc10880f300fe03bc036806501fe0be402c8c15057e0b343ba82c1042613a435881fb05aa1d0c1d1831d08ee1732108c0a7034507ee0d68a0b0b06) (ReplayFast.packedGroup 6 0x1fc32a860900a60a6400287d710ee330443e806f022e103c5588caf10ea1e8c3d589630eba186464386b30a6e150c22080fd10fe18d41568bab03d6168a03fc283053201ac02c86090c16014c30a8cc100de32bc3d68673051e204c43982b906e201b406080a714c101be26a84ef035101ae029806b0506220a035c28300d6014c00287d710ee21c4660887d0696045c20782b712f22b3465782670f5a1e8c3d588330ce61b3c4a8875d018a010459e8c8708d2011402580fd072e0ab443a873103f228ac32e8193027621fa035c06b03690056304860b0022332c00a406b8532014c1418cc100c60a3c409406791c61732031c64108a60e7c219863509021684467405d8506222202cc6b500a70014147828d0c1a21b441780378fca1d7c015c0b51bb9009605a816104b5006e025881a802f160c2504005800e17842f687ad0ce61a2c00385e10002017c00d80051052204c141882d0c8e1a62002c01b000e1784000805f000a0094441827f10ce005c05389df0b21005e02f80070bc2000400d8005004a220c13f88671516005a012c4350c8e187c68a86050ad62cfc13f8aae802f001c2f085ed0f5a19cc0008005086a185400d83b30d0e010a002c01b06e2005c5e28025002e001401580df016500ae012801b06e2001c2f08019000a328400b8241000217b43d08887053e1f04314802b197a23242118183088209cc05380e503d207840df8083010a258424882a70b7e18c2015c3ad0165001601280c90036005c443829f000a247c1b880070bc200642f687ad0ce61c1c3d086eb07662134274802b001a03fc07082bf11c607a40f08537035e09d463485d68057001c012801b0bc2000421180d4804b001c2f085ed0036005c443829f06e21eb43398707000200940a9802b01fe233c01b825d014e0eb40b98c62806f060c248402b80360dc400385e1003200940a98ca10482060c00b8001005632f4464842300a500ae1d6806e804b001c2f0801b002e0dc400c800107662134012814d0056003446788e3037e0784074825a8057053421184330da2004c0e281e701d6096a012c0070bc217b400b801b110e1e843e0829f0c4e16041b8801900020eb401288e30056108c23984710da21732015c07f0f25009662980ec802f006c1b880070bc2006400285ed0f4626fc4a88001050621fc4bc802b002e054c1208025006e038402e403782a6090413980a701ca07a40f08537037e345c57588750752015c050401780560a0c00d8371000e178400c8001076620cc00b814d00b200340708036802f006c1418371002e05744d2401780360a0c60e88330056001c2f085ed0f46258c002887f0d6221c44bc87d70f421f045f68371003226fc4a887ad0ce600041d98059001a03fc08f80e115d608ec0f4855d0ade2abc00b834280b3001c2f085ed0f46006c1418979000a21fc37c802b12c61ac443887d70f421f045f68371003226fc4a887ad0d9e1c1c000840110e6039c59e86190aba024c24a81e90936038c10986290c4e30a41f980628057001c00d828312f2001443f85e10bda1e843e08bed06e200640008025029a00ac1208cbd10e6037402c80e900bb34744674059800e17841b8814d00320904029c0f100ca003c13381751a7500ae0a683b31066277c015800d01d200de46788e31a3900ae2f687a30df2258c35888710fae26fc4a8840110e62cf430c81c5197a024c24d8d950269009600d8283183a0dc46ee89a48037181c00d84d70036001c2f08019000a009401588f7118e1fa448f886b006e213467882670b8d00de00385e10bda1e8c4a887ad0d9e1c1c3d087c1000211642748221027e066c022803718520afc08186290c4e0fcc5a34037800e08842f085ed0f5a1b3c274813f0336011465a87a3137e047415182a1057200dc24583a5025a154c37283af132d00de15182a10d02001c2f085ed0f5a19cc38c402b800a001c2f085ed0f4626fc4a8828d0056029c05a819f0e8a00dc4188023007f099c0bc4037800e17842f687a312a226fc002828d033e1f543d087c100ba189c07b85810e962192015c28d000e178406880010056183c58f843301ea014c3a280ff000e1784000839f02ae001c2f085ed0f46258c002828d10c61ac442a87d50f421f045f689bf12a21eb4339870700be20c427480370c4e0afc00b84e9026e00d41b7853714ce022a00bc01701820314055803f17be024a01bc00709d21f542f085ed0f4626fc3d686cf0ce60adc01b8137006a32d40cd836f008a14dc1d28a6708b900de062803f009600dc173885880a703fc002828d10c621543ea8127000e17842f687a312c61ac43d087c117da0a3413789bf12a21eb4339825b026e008c27486f9018202ac56b866101261a441dd86e5092a1862015c0d1000e178400080e701c200ac1cf836700ce01ac1468745000e17842f687a312c6001443186b110aa1f543d087c117da26fc4a8800104b60524011805909d21be43ed8dcb033e02ac049402b851a00aa012c0070bc217b43d189510f5a19cc38387a10f82000422c80250fd2014c05e80a7075a05bc14c862918062bf421980f101fe233c06381eb0b8102f6079843315f9014e05e80528167060c037c49104b9014e002801b0166009400385e1003217b43d087c10002014c1d680ef109a052457e839f00ce))) (q (q (ReplayFast.packedGroup 6 0x1b7c370867f0e5204145fa4075881e17c43d686cf0f561d7404887a312a22cf43d4807502ce07b40f7819703260e5c398872f0cba1bbc346824d0525064e3d5875d0f4625442318469017e2ed4226416781222cf40c9819b02ce253432e8bb50e6202fc5fa41f19142064444a840f0fb2224444588a30bc21fcc51087a10f5a1e8c3d587c10d9e25444df89630eba2cf413c889909d21be435881db0a8609ac049849b012209ec1f9862703e20dea13dc40f0a5228940828c868123045402284690122066a13cc8a30bc2057c13ac25b014e330a135c6b105aa024a0c8c0b904d6214c69b819104b509ce2528c8f15f109ae450818304e617b43d189bf017209d413c889909d209aa13cc0b904ef0ba46174275911e22840c184f30be21e8c05c89bf04d602e46e342738bc2003c451426b839e2264089855104d6323c252426b8f2a127a130c173113d00be017836705f1091e1758294848b218c0d8886484870874429423985960f2a113c58b02d612fa10fc2d5111d05ce0b98c58843b158c33c41d98c12182c6db419182ba1df200bc4eb0df226fc4a88191169e02ac00b417383b222740b98bd1111d05ce44e8173113214240ec895e82e7089c44a82d50926087c44b80a703b222744af8969099613f444d84870d5a044c10e84a111421dac39e85f302e5089e0ec8994843f076457b421d90a6103c28b85090a2a20d444c8113111e154412241d98d5a334c44e863d19aa32ac3218853052220541348b6f18b2084409b80b5112a0874207889903b21184447421d997e1df2108cb6f031e3162103c60f0af107fe3b4861883b714fc30c41878e1e1cc20aac7e50fdd03ce0fd80f30416202a079c0f31ac207ec14081870fd503ce0fd8211101603cc30387f1040e077a079c211101607fc0fd87ef043a076c14587eb01720f44342815501e5076e6e986030c0a094c69c81da843b07ec4f48e2c8423082c0fd41ff83f607fc105c28d051e1fbc3f582079a6e2d4c4b941ff83f60c1c40541fb846a1ffa0fbc7a50bd1077e14087ea83b712c42b88b9683b3154437441c982a2096a0dac4e11a5d06c626789d4835f001c0d4c90b000a20320d1c0310ef9068630f860511f1063e018877d029a063c429419f89ca1d9c4bf87410bd506761f083ca831f02e440a818f050a21ba0c7cac502f30a4440a41738c3e1814604407f844a01fa0b7c95b0f8233345ac8165053209920b1c50d031d055e303885082ab181c60d41139132214c09f8834801f044c05c800f07a204e63048d74801f044c05c83d1079a0f7c342860d0272003c17a833b14c104e608980b907a204e401a825a8273044c05c879e82670dc44508853050e21ba00ac4cb0c1200440098d77059a138455b8014825b27344df87a31351044e21c842701ae1824660834105062ce2081ca2702a2058416640f99be6226207bc9cd10fd03be098826481db03e4062406b834201ac134852481cf109c68240e58ac212aa06fc51902aa0ba4572406b80d6037c407828b1061037e06f80e701ca0f5c1358b17060618b45f940e781be2654072c06b000a2084145885e81c734e42fa40df80d6091c415406b8c0201ac00281a110be20c413589e880d714f40d0826b00722c5c05c83e11b1900e6002828d121100de31f8c70800b00e4002803711120a0c4ff4037800a00e401b882f051e27b201bc00513da001401c828d006e21b202ec851151620ca01cc0050db200e202cc80f1516204201cc05900720ecc306860b0c120dc406f888711920a04416806b01c603fc08b805d0005038e035860b0c122324462892d0ade238c5e28a4081bf18341b8805907660a0c06e8cc1151620cc06f80ff022e0034219887c81bf0a0c306837100b2182c3048cc1151620cc4bc8caf0f5a1c1c06e802b00720afc4628213110615bc476833881bb0a3c1418812802f103420183bb002d033e34782e081171d14146879280b3016404540c98802343a045c08b0506325a05ec40d1c3d02ce0d881fe81432aac25d852b0d19025e09d865a80d712444268cf104a9014e133893c807300e4002805313fd018e27385ef138a345a02cc0050db100e600286d9007101063c782c48073014c47b87e905720adc14c8005076602842f3860d0c16182402c837111920a0414d829d069620b4067806d0922099c01c891500d61eb43d586730eba010403186550b52031402580450cfe19a43968753072e2302020c2b900a601643068371050220b406784910c12182c464806b0f5a19cc02087a90e3a1e8c4a883b305320adc14d829d0072245401588c711ee1fa42c08097125a2ab427785b50b6623741c985370cd21a04059891f0a722d5459e8c5d0cb502ce0af89ae812f0dc4464882d00da168436888e312c901ae2f88a0309de13a446e806b1259018e48a83b30c6a02cc22087ab0eba119423384010706010c0928097013a01f41218965125a0d9438b80bc8073033c133802b0c12182c464834b0c1a11640318433125a010c27788cf0be21eb43d486730e3a031401c85b70a6e2f143c981bf153902f61ea88dc816717c45018c990996237450e89268143014c045c93117960162042c3af077d01fe272813f032501be09c8169168101ae515891e80bb10cc48a40598c0218344434053800a014c02e82830c2a01ac2d480590bce) (ReplayFast.packedGroup 6 0x12b628684ac8033005400c44d7885a2bca1d3c5e5074d116622c864a89a71164327412588b20492241c4590ca50eae22c83aa88af116422b404f8906013a23ec47d009d1206240804e88ff11fc027447b88f6013a242c485009d113e227804e8847108c02744218842013a20fc41f009d0f761ee804e88ef11dc02743e387c6013a23ac475009d0ea61d4804e88f311e402743a38746013a236c46d009d1146228804e88a7114c027446b88d6013a1cfc39f009d10ae215804e886710cc02744318862013a1cdc39b009d1346320804e885f10bc027411f823e013a21ac435009d11be237804e885b10b402744c98c8e013a263c63b009d0fae1f5804e898b191402744c38c7e013a1f4c3e9009d130611781ec89730ddc1bc86010c4a23ea25bc1dd11c112d600980110e6510fe3d5875d087d056e301860502b5129e17c829488e317b423887a089471b9c186449989da07dc3a4443f887e1fea188c4f300960c4437385ee87df0fbc027448b86ee0de41b98b3687cb0f94027447391f611c63e08bec88c3150c243876e88bb0de41ba8373090e134416a8aee8827104c448445b800e224222ac60111f5111622287fa889b0014470444591c20014448443f822e1a9a214c8e1082700143fd440b86ea0de425c437d850a0df429884a887eb001c36c43f1861e0bec14d85bd05290f5e0df8082809f013c44b434581763772087c5f1138a34ba027c04f021e013c1a283d7051e208c1f8815d12e504f60b4871102790fc61eb87e50f350f9e26d8a3887af013c430828d112d061e1a682df030e0e5219fc17f026901ae0c1806a83af04fc599404f912e075c43e833f009e02e4140882283af181c48a404f809e075a1b6c56506d90f064d685ee84cb074c252415b8da6056a030c3c100c2099219fc33f11fd0d1647f8897067f001440042c1832e07440cc41bb888e03ec232419d8efa022e3c8803786720d0c1a280370f26067445e808b037506762f380070ebe00dc3008792806f0b04003875f0f0a0014458861506720b2c1a18269001e00dc21f819c8583022c14183e68117022c510402787be009a0ddc6010ebd022e04582c1000a22c43d6867303750b0600288b106720d0c1a2833f05022b2a0ddc79f014e1abc656877881171e4c3d5875d0f46258c3d686cf000a22c439986fb05820b2c1eb879b022e0a3c3bc80b90f3e0f3c20083df15f2364c23284690e860a34045844306a20e3c4b98a81026e008c3ba877f03b606ea1f3c75f068a0ce41a18d6c87b308942d943d787ba11641658345194a0e843bc86d3051e1e4a0ffc40f09c60b542a188a90bb207fa00ac5e1000d000600a800087ab292c00041038206000207cc4b501f1091625a82448787223400043c1951a00021dcc61300010ede4eb8000875b26e400043a7896a293a1cecd730001015602a8000828f051c000439798de00021c5c4c700010e06654800086ff2874000437d96d600021bdcb5d00010dc6619800086db29f4000436792720002199cc3b00010c7e2d6800086331d2c0004307896a2b3a181ca2700010c06516800083030604000417782ee00020bfc17f00010be6180800085d7167c00042e78b3200020bdc17b00010b8625a851c85af13dc00042c58a02000215ec4fb00010ae62838000856f12d428f42ad8a060002153c4f900010a7627f80008537132400042978986000214ac4c500010a16260800084f716740004279896a169a13ac4b5060509ae27a8000846f102404242358de60a4a044ccb50112065a0f8c15f1af507b627085b4822b045423441dd800a08d20ecc4ed0bd107560ee85968203043451b40e7872608c42db40d188220402016c33b01ce03440168d248377086c4cb41938a9622b20c8c2250375059e2ca87890886111c1c58723082611a408a8668828302ec12e410182021192082c6151751000644d8105113600040c88827051e076449340018002243c0a0898b124d05060b3889a8003226c0c9892508b205042f0800112060754493828f104e02e40b3c1670739075644d814108b2064c49285e10002240c0f688270172059c432827f03a907b644d81d9850207563038880828324a444d81411206003c413828f0c02249a0c9c1930282240a0c9c26904aa095c01885e70ef603bc4c9862f1252001c44d416782ce096a0c8c0b9020b0414481416782ba05343bd414191360416002880480eb23d42584025804a22840c88895081e2be445187b50c32178c3dc889b12fe280c2f8888f09d213bc180889919362272012c8a10a6e01d442985510a96226444e8105111e142c04080250ef90416279807510a61fcc2f887ad0d9e02fe0e981d50efd01d64508191112a103c3ec8891111601d427980bf11321fcc2f887a312a226fc4b186f9167a09aa05fc4f302be17c43d686730fe6096c0258b2a80eb14dc0c888951142223c03a85431132057c2d6889b0bc609d203ac88f03e2228444e80bf0a7e04142a78074820b13a40c8889502820b743f980b10cd502fe0ec889880eb227444781f10c42073c29b8191112a228406b87d91122222c3f980751132057c285825b0102337203ac40f09d217c43d687a30f561b3c4a889bf0eba2cf404984950936024403a8167046e066c0828397171a1cb45da867f017e303a082c7ab0eba11a4082819282cf)) (q (ReplayFast.packedGroup 6 0x1940098a7f153a01e407840658f06071410081e700ca092a09cc33b07fa0bcc18a831707b503561ff80d4820720d405a877d0fca053401481a10c0618140828c3f11da01e454e409d951601da04ac077000a0ecc0fd880d0c02202c00280b50f221f941b54079813a0f5a03bc7ef000a214a039c3a3009f0a74026c2f907c60c6a000c001088901261f08b208003000402488f71122025447d828f001e2072000c04911ee0cc4197832700f201dc03980010bc223ec00783b5051e2242000c04f11d2012447b8103000223bc2a184e10932122c46688fb0c16182412340018206013c474804d06ee0de409c84e7099e2334171816d058e1d543e0862511f6182c000416d809a012447b8401082e207405c89488273040c167804f11d20ddc1bc837506e617a43d087ab12b61f0438f81390c4a0c3447d816d119905de14e837e8207013c4748103119a139c0bb4103809e23a408188ef0406133c0bb410389c207dc081420388e223ec0b6c29d04f60dfa09cc4cf0405013e09c817704522334265804f02c2273a027c229119a013c26e816d1079013e02783028453132c2798bf9107905de02488f7009a0ddc1b985e90f561d742318401082e207405c83d0827311c409c88fa809b012447b8331065e0c9c03c807700e6224402688fb001e08f2081c04911ee0de41b9854309c216c2026c891045201340bb8331065e0c9c03c807700e6096441e84e902060d6212cc267066201cc03c8077064e0cbc02488f704ae02e411ec28f076908a602683b702ef012447984c306cd0136026839680af0a7412c404d82ee23a411484cb057a13a427384cf11de20f446683a3009a0b9c02b404d8746013402bc23d0b9d01361d183e9009a0bac02b832507fa091a02bc057010509661d183e9089e0be41b88247063508a6026825908a608a447d4203890e102a0bbc04d02ee23bc15e839704b2080c46683e905d2114c1e788fb0176122c399853702a212c21cbc04d0092114c1b3c891012a23ea101c25906ce05641bc837506e617a43d587a90e3e1c741868aa70b6105de0268397119a05dc47983eb04050e5e1f482e90a16287c1cb8a2b09690e5e1fc83ca82ef013412c817706cf20f41b387fa845308a45f6436786ea0dcc18842598bc2114c47d41778a1a099c0ac830506f20dd41b9825901760264399816502ee12bc2f184db097e0b3c53a830c809f0544399404d809a0f74027820306420d9c47d8429083e11fc1e6805f017204821b3c5e108e1040e26e84f302062332101c98d11e5013e1ee804f134223ca027c36707ba013c13a83da809f01241b385e311d2133c243840b0ee61f1c5f688fb0ee226fc02683dd064223dc1d1847b009e107c25a859b0c6a080c56c85cf10b614644cc883c86cf01341ee832106ce0e8c23d841f06e212d21b3c04d07ba0c841e188f306ce178447d86090c1612d21b3c8cd11d20f7402683c311e6139c1908977083e0d9c25a87a10c1211ca1b3c04d07ba0c8420f84b50c12285447d4321873e10ac23d4103854e040a15ec2bd11d2138427184cd11e60d9c46642bd857a135426c88f3107a0fac2ff42bd8996040c46684f109da20f41cb88f282070fa408182e906060c8418d815902c233fa04fc2a713f90136477804d07ba0cc4197832700f201dc03983db013e0af413a85e3087e0d6463982e90856107c1e784b501761ccc0a88533096110fe02488f706f20dd41b98460857b23bc026809f07ba0be446683b711f610fc16782bc887f0f2c215841f0853182425a43b786ee0de4209422998861f1a050c2f91945027e26a84ed05f2233202fc47f013e11ea026c99511e501260268229009223cc26289a0809322440268049085a028425b860911f50126026889100be114c47d84b7009a08a402483cb059e056c46684db057b0dd41b984a30be1017e026805f182208a423f847b013e11146c281208453224402683dd0851028602684310141017e22a804909aa22442f1804d00be238421683dd0742148c117854d107901ae1f285fa809b22440268229000e23ec03587fa845310fc5118048809b20f415e80490bc6013411442bd907a224402688f3076e23bc134837906e6001c11788fb0b6a2d4415e43b791e609a4024864317a223345ba899311d2238422e85e50db1013602484dd09be136447988cd009a23ba15ec63706ea0dcc54288cd13a61fea024c04908a90ab61178d2080930ab4466804908b6139c2f082298d5612e2024c331065e0c9c03c807700e60d64024822902c205441a14229866201cc03c8327065e01dc1ac82bd107a0ab4466836d11de13c41148890857b0ab44668159076e0f54477853708b60de41b984ed0b62310c3c74049866201cc03c8327065e01dc1ac8049107a0af40ac84af07aa0d942af84b480932244156833100e601e4193832f00ee0d64466804909e608a4477833306da00d40a8808a84530ab40248015045207dc5f044138bc20ee63558624845308bc114883d0772216a156c891055a0de41b9841309960a7415c82a711de20f447484c10f4e1e3a209c89108aa104c47083df0c420be41ed87fb07da02ec1ce803687db2ca41e6845708590ab644888f3000e0ab447d89e50ff60fb422640a1884212d2005c00b014100b6213802c81c70cec071422789b2089a0adc3e902b5) (q (ReplayFast.packedGroup 6 0x20441cf80b9026e1edc1e882ad032e187c167886702ca09141f8409d86f2045404e85e10c0221b204ec85300ee217c08a839702ae094c3018605048e027458f415790a601dc42f811502ae0e7a1c8c17f0721055e1408156873f25cc408439784aa0de442f834710621fbc4f4881102161c2c43184e90bde1eb43398ae704ad0e4614e84a68013099c004434784ce26f41a382da822b214c435811505a70a3c408411580ee217c00780b912e604dc169837910da178405c83df022a0f3c70582cf04890b4e21783e9079904561ef83cd084e00b617c845707b5000638583970722216405c802d026e0de442a87d510c6139c1ee87ef001e21b42f08a210f421eb43d187ab0f821b3c4df875d022a183c58f843907a2181c167886b094a06d431486270a7e00041f98022822b0de451087ab0eba1e843e085e110aa1f540d88a67059e0b4c1e88401087621ac31486270a7e06ec221859304061a5408a43978e160e4405c8cec87230f7c1c880b9026e382c1bc85e3132209121c8c0b9005a0e441ef82f907b60e5c22b842e872f02e41e64391817200b46968609163d0de61bc807710bd0de61bc886b10d209a44f48811051e214a1bcc3f510a50d1e05d8744830b06142d94233884a0f2a0fbc40f19a1057e1ee834682ab00141d986d9012a041a061c807000a2412060c3e90746121205bc7f10fd6055405b4025804a2052023c465011e118a00ac0c1102a001c00a80c302be20b40238607114d011e40a80070182030c0fb801502be20b450d87ad0ce6011c3d5875d0e3e1c1c1198b4d0c0e1324409869d071e0a7c19c8a0d15aa0f4219cc0bb067108ce2008cf70859057e146881102be07de26d84e7070220920afc28d10220d142f587ad0ce61de4023c9df0fd6029c02385c4828327640a040c3818220540038015105213b41c88233018620b406e828d102207dc2db85370a8620940af82070961030e40a8829000e181c409829f14361eb438385110fd5030640a81dd1041021e060808701850dde09c874e82831de40ae814086eb144c4e74373937e2544270854319650dae4a889bf10310b46147828d0506208442f82d110f50d8e2238443144a151411443318752020a18fc11f01050c261638468807f04dc01f42c582ca0bec14d41b38366217c44a828d0661061e1338daf04a9007627085eb033e1eb43d1878f0d9e26fc2a3813f044a066c25285b7193e00741848186834f057c18f415382a6099c0bd82c50482069a1a3c45307b506ce0d983631211082610481e483670dcc30f86030c0a06cc21e8821068e0dac43d437386c624242bb856316210dae140889486cf0a0c43d4363868e155443d435985f22b421a3c8951a920a3c19ac32710410cc6484827f065f181c43d43278fca00ac4584325884210c403c431b8bce060c6a284f311a213bc48284cb063624242b28da709520204695431b8bce060c6a284dd112a0a341c0885e862f0bac2e542e794420b9c6be892085cf0c5c51082e704d6280c46f830102fe2d7c3af431794422d5a186c41f126d015e17c805719450b9e2f384dd074e17ba16fc2df0e1e0352172c54b134d059e32e80c8810f021c10e4095812a0b940a8816685cb058404a41678c06181419c8078800300040b342e38002239a163c0011719005e00080168017000400540938002024a15ec001129904ae000812a84b300042c1411b8002046a097c001025d092e0008688847b0004623422980022d9a10ec00117dd080e0008996840300041fb41e180022f8a0e2c0010a590686000833482db000432c41398002198a082c0010e19040e000872a81e30004340407b800201ea075c0010cfd035600087248193000433240958db2025400380f0812b096c36c82550192035404a81dd04ce20d2064c0c90ae2035425584cb012a1b64303887b1082309c1ea8905112a38242f840d58db202540648571096212ac1728363014e132c2f086070c3e03542f587ad0ce6077444787f3068e041206ac0c90ae212c41b18095095600cc16586070c3e060c53f860510f6225413f885f03d2170c06a8b9a819318143018078812b18143018d39012a180c3028d39006203240a8833881d3001c44f40c98c06181469c803100260672018c6050c0600c4008809d886e0f4204ac4b10ae201e60098011033901960578c6d0bd100a603b8095013a20d405a877d0fca05341d98065020601e401488a101d2227407883b309de17c400680c90f4503a6074856f0aba2ce2074c0b50efa238c0a68cbd11d901e60818065016a1df40a687f301d203fc0538079043a04e2074c0e9016a1df40a680ea8207019405a877d029a040c074816d01d7047c04181bf01d6238c0f0416d8fe6181407f80a7027322842078a070c31040e41a80b50efa05341d981030052009407840298fca00a409c4103820620d209cc6150085040e05a877d08461f940a6800d01e32dbc44f40eb81d2047c04181bf1aa901e607481e900f2079a032c3b30a6e20d405a877d029a019444e8173113e03ac07881c511c623b2078c53701e103ae05a877d0fca053407540f191c6078a075c3fb001a03a46d540658a6e20d405a877d029a16a408188a10a86226425880f101d60d8c0f482f300ca3834009889f004a108a078c14d0962020409c80d50e2a23b206ac7e501aa) (ReplayFast.packedGroup 6 0x209200dc4290ef10056409881506d220b4117838f105613bc50d87a90e3a1eb436787070f421f0419688210fa212b415f80ff06c600542db8383011e12dc2f0862901f6110422f807b0236135c360847d03ea0fa400d436390260da41c7882b14361e843e089e7062317845f340158a722054117838f1056286c3d68707057e13bc3d4871d0f421f0440b87d1096e1784313862901f616ac25c881b002a0d8c08d88ab062112e61c7882b0bc218a4220832d0142208225bc81306d2279a256c29f13cd10f6196882102820ffe40a835786ae10f21f1c0bb006e33ba1abc28d0c0e20b2126c1371a5d07b64b185510c31002e24387a3137e373c4a887a112b61ea43478beb074a09340b4813b075e29741ab8b41001606262ab81a10f0103b63e0895b099e178c2c48ccd044e0d1c0b581ed13f608c40c485390a8a2d640768202871f0e3c1968820871f09a44c983e3105a179c31b838e865b0cb440a43e380520a3440a438f905e001c40a41ef83861de20cec38f00ee1dfc0f783fe80030e2400084ad0366055430183e3073e227c1928e27033a313440a4001848212b40d981550c0618141f1883500f207f400044ad8c0618141f18471886e01e2173c2e708e2045c4514075829e01d2173c4ad073e014c427893305ce1eac5c980a70852096c45184b582ba022a256c4ad126a0a3445144ad895a025449044ad895a15444ff44ad873e11c44ff8053109e04fc49984e905ce1e8c1488d5f137e258c41786191216129405c8c8e88e327fc4518471095a10bc05c8244895b242c00288a2873f16a40b984b5095a179c1cf44b5851a00a2256c5e70c1a22142d481730c022f2a251c80b000a242224cc7f9000a2342247c0a714a51236066884889171434685444789d20b540494353820217b20cec4cb09d2111c44c402997f600a40ce835303660014023432d800a1faa014c615033a0d4c0d9800518b200a4196435384d206742f38353035e2fea1a9c63717f60d4c0ce8005097a24221f0c3e112010cb6196880a81630b740588a5c833b09a41f5819d0176057412e448582ba00da1f0c3e1113111ce2158b3888e30a3c4174463851200a440a4369850633a21b2c14d1a550d7e1b28369079500061af8000864f0c9c000406780ce00020a0c14100010826104800082a7054c0004345868a00020a2c1450001051e0a3800087030e0400041cf8f0600020b1c163000104ce0e781328227073c08940e581ca0002230c4ad0001037e06f800088bb346c000402b8056000222dca810001115e69b800088ab290c000444f91e20002124c1cf049107360e68000889b2504000444b91da0002223c9dd000111160e78a3c887f23ac000443d839e229a21cc8e3000110a64ef8000884f278400041bf837e000211dc23b0001071e0e38000884b073c2be43b98ac20002034c0690001070e0e18000876f259400041e783ce00020f2c1e5000101b60368000866f15d400041e383c600020f4c1e900010cae2ae8000858315bc00042418ada0002111c573000105360a6800082bb057400041fd848200020e0c045044502ce4ad83f3042a05ac0fe80b281b3012c16040cf93c60002061c0c31139033644e8807000a241413389bd066e33ac12e40a383820002023c389101500861d78443065617841dc85e90b1a1e843d187ab0f822fdc4a8875d03760edc5da830d1976011c23280c90e121a9401080d90146197406780cc881717842c484d507710cd619a800080eb01d400043ff80f6112a1fdc0f30fe50e261c487f287f3078407843f7844a28621fac62100590fc62a388ac871303cc1c4400f8db2003c3f943898c022032196c3890fd50aee29b854b0e9a12c20fdc161054e28c20efc543129501060cf8040816f258c358400f83be0004007880b03f60a0c14787f1016e1fac3f2842f068a1e7a0efc32d001f07ec2168b97001e181c3f881df04fe00020efc6070fe207ec5cb81df085a187c05c806d057627ba1f5c9d900010f8e5a6800083e307c400043938ad200021c4c28f0fe5094612a818f04ad089e2c4895b0f82189426c8589071a0e4c1c48447049612345128251044d0b36180809511b9069e0d38000829f053c00040118026004416643e1800a200a1ebc96d00010f0e2878b20877b152c2d941d989da07643d28ac886ef08dc1bb8be8876f344402380f0876b123c0b48cb880ab05ec02a43a9816202ac12c415789d60b544a889bf0df2055c1de43a78156106412c439f800e27fa027c3a3094a284c167804e872f2a2c000437987d617ea1bac3dd07b50d1e221862483a7074c0e88a12861b100c1de41fd83fa38a2115c22b141d0b4e3018605048e0f420a5c14b06e90aee23b80f484c7105c550424587ba0f320d2c3e90619041e002810680a3056c04a8050832f0f443db826304b5055e2ec83b1022b0694049409d88321a8a03bc4f3184100b61ef802c801f0d94004c3dd07950006429811510d6000400488308003027442c87ef022a21ac429800f00ee04cc42f837914421eb4000804b0d9e19cc147881112e604dc3bf82bb018900061478811000225ca007c853022a21ac03b885f10da003c1694115813a216403b885f10a60de430080950c0e180c302886d10a22c7c2f08347086e0de443184e710621fbc2f5804b0f5a1eac14086cf0e3e))))) (q (q (q (ReplayFast.packedGroup 6 0xc3207bc0f71109023e2f08aba806b053c0474031806a00c20b1c1fd02c50c7e0668360831f351c0c74107820e009a0eec1dd004d0c76013889486370ce43db43178446030a168c5b50b660e342a588dc859b0c7c00042b188a2014a119c4c700a5061e2f083f3054a189a0aac89f000a2022071c33d01c501060aa8026807318340294027804e02541688908804f00e4483802700a6010431b81b2808324241468232807301040618233004e014c3ff80390c7206ca020c041030e2102020c2331202151c2708027008204fc00aca67002908ce013805313a20b341b340438562014a013c043051a009a021c0270c2a001c2f38621036619342d484d304660d9a013c909004e0cba015c34d06a21292013c0f3000e09fc1378027072e2102013c183121221ec14f85e10c42179c0d982810002009c2d4822f09060cb404a8043120203fc4dd402790f60a04000827f0c42009c484829f036628042f887ad0e0e321410989090186090430186050056112c04542cd851e0cd2119c0c3064e0004111828f1211081e2688052818b06941f482e90746142c6dc8a1f06c60042050c3df053a028417c844108ce03141c183228043100c01041798b0a0ef207ac2f90639015e07a8000804f015c1cf8179004e356c44e4179804e081c02b839f02f1015e02b8027113d081e2658057040e08cc17c839d0f0a0dfc17c82ed06fa12a425785bb1b1108ce10384cb073e0be41be839d0b0d081e02b802709b209820eac151139d05e60bc889c831f34c41cf88db09d624720bcc4f1111d015e01384f309ba015c0bc888f0606063c13b417980ae13bc26e84f3004e132c447889d06e222740fd889500a605e410388a10aca0752103c1fb0c2a103c103417994562ce40bc84230c22003418f82eb06ad081e4508af90a6e0756040877c82f3088c450817907ad06d62f087b480af13a40138898806710e418b8082805b088c46e402780a6001c26e84ef09d213cc0138615005a00cc5e782cd06660db40988d2a8067001c26e84ef075a055418d402d80a606d446a891b03aa0f7c0508391005a0fb411980330685009e029800709ba13bc27484f3004e06d446a891b123e0f7c1c88057005a0a3c3ba835918720002013c053000e13742658183067e081c17c8026840f014c19f800709e6132c5e788dd040e0da413f887486d3183c07186110d51081e1c984a9040e0a0c43a433f800e077418d4175885e0cfa04cc17501310d8e2158a2886af060414b434181a6091219fc28f00010cb621a842f05cf128c45042b7873e227c07480531012001448382e7065a0adc1cf860907ba0c8445e432d873e03a4192c45300a50b9e1cf80e905c7182c02942b7873e16a40748d2684bf0e7c2e885cd056e0baa10ac21505c5075626481d508422d2c19d83dd02b625da111c60503a907be152820283ab13243018079064a28ea0dac899020e24020d8c4890a82127a065c0af019506be41a8005108106a624c888e833f0884222889c832b227c0bec0251069057e1e8825b059e04dc0da40b981720002011c84d0fda008c41a8005051e21040a3c9730001008e0118145851a20d208dc11b108105060af805280eb0ba40d28074823720d400287ec81bb30dc2188c3e81a710bc000408f82fa06fc09a4053811e24d4029828f1145014e000808f126a014c40688a3000a242c146845c811f02540294059814e02e4529810b0001014e45189210352014c427808f101a0b9c49780590db224d4048c28f0002115c1a2808a811f24cc45181af011e000405c8c58811f228c499828b005101ee0ca8c9f072901661128547027e13a40cf8a670f1e16cc00ac5f10a8e04fc3d687a30d9e26fc03f83f3023a0e940ea8170801310ac0044001902a0d5c19688210002204c1a2814104be07bc069400180020da44164001871e20ac40a8a1b0f421f04000861513ce005412088290c0e2f3440940158c2a005419689e709ae0e3c415881514361e843e080010c0e187c40984c9179a20a200ac32d104201ec4168059011e205400a80a7065a20843f5838f1056286c3d68673198e206c03d882d147e1a7200ac07b071e20ac416832d1042000400a88250bc6096c09b81b1059e0f44047c603068101ee3f5807b102a03741c7882b14361eac3ae87a3137e1eb436787a10f82000400a8825099e205c3e8808f04b617e43068137101e20bc5098ce50a7e153c30b81050122364c078408f902a045c1c7882b002a209400084cf153101ee40a80dd071e20ac50d87ab0eba10143f5811708ca110c306882e802b005403d8223105a0cdc1dc881f102a0a0c308881280f701ec0538015102a0cb4410838f105600042f1808f105e1d3425884ab14361fac16782e907920f1c26587a10f5a1eac40d87c10ce61c7c1038813179a0a7c41481450c521104407804b198e294c18980ff070611f2047c07b002a2054196882107c61154665407b88b6005640a809500f500061ff808f002a0e3c415843d14361eb433987a10f8220540a68267101e1fac0bf81350386204c06e882d0852000430080a7099220bc663829f0972206a047c3ff065a20841a2877880f70a344164015902a0d5c21e801504ce203a00dc5f9028e0f8a00ac815105210f41968821002a0d1400d825307c6070c19f401590260da44168095002a) (ReplayFast.packedGroup 6 0xa41e6825b07a220244958d4107d204dc16784e5045e129463d88da853f0994002802910110996035889e822b26fc4a885d90762373c08a425f8a620dfa120c2270b6907360e68898842302e407580d307a20fa41874087810e03ec51c41d189aa162411f87a5077907360e6828d03a1073610881cd085212d412d4213810610e412f4211851e074648f801b0db1073605c83e082e713cc10841258a160ba42264111815a28d42f840f780962b8c365885680bb13b446e84d50996129c277884d09aa05ea028c3dd026100f630f86050c0611c200dc01b007a05cc02e8607020e001c2f0805101ee21d42f687ad0e0e0442028c0b906c2065c1b0861f079a014423b805681ef041c05c80f7024a044608883fa824b001c2f0870112fe280c57182db1089044608b810701720d8400385e7057e09fc10983d10d0a015c092807d02221edc12082f506b210fa088c603076d03de08380b906c2001c2f085e710fe139c57187a10f5a1e8c3e08707137e03cc08b82bf04260f44167868500ae049403e810b085203dc4198119186a07341ac410b83a2099207bc0070bc23844438887f020e02e41b085e707a230d4167868506b2015c2d480ff04b60afc3018605026e086c313807901ee282c1a5872280bb05cc01e801b000e0a7c02e8d470be21eb433982ad02160fec0888c808217001c11180f302160a04462888280bb0a2c02e42ad850221d202ec28100b90a7e303801a82e700f400d81730c0e0ab414f80070bc221d4419887f1b421eb4339830c80b30164079430d81e6042c64042ad853e041c00385e10172096c07981370c0e21d4419887f15c60ab43d688830ce6320c11142f981720b6a0b9c10702930e5c133828b02e502960a4825a807b006c08386030c0a01e421b8a3e80370c5c46e80070bc2006c18685eb0f521c743d686730e0e1eac3d0884d123e041c405803d01490a8e05c82f8814b0fa40758281014a221a075c0b901a60f32052c3e915fa10ac50b403d8eba0c8c14f8887000e23744ad88c70fd200f4076861107e900f608b88dd0fd224b4050848717fa0a8c15080070bc203ac01e872d0c460292191c117000e23743ae8c85118a24b4634897b07be02841e782cf02590c5e0038107061a21342f0801b0bd61eb4339880b00b2001c2f0801b061a17ac3d6884d10161b3c48f804b06520c565e3825a861f1a1402b430d8306041c2488257137a0f8a17cc0d31291006e003891f020e133c274884d00360b8605c849104ad006e140828b0036221a013c005004d0ad619780788537174c2ea81b305aa31f20a0c275028108a61fd800504510a16144886e84532be445041ed83da1e8c6d0401185c60cbc008828484230b5409f866a84131784102c66d0bd907de05c834083df21bc09ac1c3026904ae44e8223114101fe44c82d500d6227c2a184e711161f642f887a312a226fc0d6849d0bb204ac3f9404f80d6227c2f0888b0fb213a409f85ef0f4626fc015889d044622842a886f1009e223a015c13f09d217842f787ad0d9e07043d4871d0f461be44df87a10f82151c599822500fe0c9c1d2802b072a311439880fb189e197200bc06b113e13a42f085ef0f4626fc0d887ad0d9e07043d4871d0f421f0444587d9175e005c44780cb113a0a741bf8581068e07bc31340cb8bc22ebc2748547044a2f9c0108228809b01ac44f831d062e223c0fb804d11161f6406e89a303fe181c437800d187e11b423b80cb00da0dbc18a83da81971e843e08be70f4626fc4a887ad0ce602bc0658109180e0fe20ffc46f08d60be41ed41f7873630fa026c3170f521c743d189bf0f5a1b3c447804d064e0c8c03f8547038200ac1ca83f3074a2e84398404d8f4626fc18e895103ee02bc52e82cf009907de035889f06da181c0068c3f0c060004036808303020a5c10282088067000401941d785be12720b9c0b904ad04c61af897680d701ac108831c825f00e443740ef861a04ba035c06b0fe600a40b9839f18b209a45b78b7f1132068c3fb80ef026220d41bd84e5111e012c0eb82d50ed61c7c18782fb0536083c1998d4f056905be05a877c80d70b840ff8b3b114205bc035817304d22dbc549813703ee2262170cbdb00d507fe0b9802916de07fc41a8b7b031a22620ffc269152a01aa0b7c06b07de05bc609883482df05bc03583ef005205cc0c683c3113105be03583ef1a522682035cb7f02de223c0b9889904d201ac0ff826d8db22282035cd2900d505be170888f005205bc136869f113109b60b9854714d61d9c3c78a91173105be136817300522e2c44c854714d605bc3b142e1873e0e3c5908b7f05c10e3e41a83e5005205cc44789c316fe22621c1c05f01050df61b48b3886ef00041b3848082430cac033411f958222ea06bc0d70241000608f800086db10d40004369886600021b3c423000101a60348000816b02d4000436188760002036c06d00010386070800086b3188424143578c4211621a1c62109a50ad631082b4867f188432642798c4209e219ec6210b49014e31a80528673130c02942b38566014a19ac5a100a509ee13d8052866718cc029432f8c12014a125caff06ed04be2ec812e810f2e54043403d807a092a113c5e5044d0cb627783d880cb13cc03242df85860b7a193c4e507e10c8e27283f6861b17941da414f875e)) (q (ReplayFast.packedGroup 6 0x1ddc3d180b9080226fc1e882cf0215010e0a2800e8077003c03181cd002e151c00085e10b52077c68c831d051a0a4444780b90eee10044a4400f802e000403185e1039a00ec021813f1a9a003c571838d04261ea2021c001003620d403080428163005c00080630b52077c05981cc80c3000403185e1039a005c2d481df0076006c41a85471ad62b7201dc0170002018c2d481df0bc207342a38061016204fc112800f1b4200743d189bf196a0e1c015c03b005502c6000801b111e000400d883500c6005c0e6808f0f4626fc03b80010036005c0e685470502333a030c061039a005c000818d0036228444587d9111e02c418e860507e90186000801b106a099c03082510639018600b81cd0b52018c0ef80010bc217a43d087c112b61e8c00d87d91116008413082670002006c447888b002e018c2f085a9039a018414c8a5501aa1c4c17e895d057205ec1c58db1041e0922059c58d043102c600b8225039a04fc00080630b52077c2f08547004236843d087ad0f461eac3d487c10db626fc130875d0e3a032c1d2811d094a0684196822b064e0b7436b858d161a28940de80d10e4101de15c817b094d018e000804f800e099201fc37f04be129c106833c802f005c03b80b0802f02c401f8291063a005c0fb403f873e0004074803f04da02c42f081cd000a1f64031888e807f02c41488017007e0a8c18e403f802e02c430a81cd000209b41d98005009e06bc01f826702f6047c099403f84da0ecc00081cd002e001402781af073e03a40588551007e299a058c0170063000400d812a802f005c0188077851a2272018c0170002006c44e4017802e0a440588017008e04340d18001003600c42f081cd11161f64089883509d2368408887ad0f461eac33986cf137e1d7420380770116000408685e1039a36843d5875d0f5a19cc050831c80ef13a408e8123139a154c06a82df00ee295c0b48b9e816300c4000801b0087065c18e403180020ecc083888b002e068c0e6826d006208cc41a403180020ecc0838042802f00c400b86150346179c18e82f900df0a340ca40318002005c0e68551036a068a00bc1a3008e000400d85e1039a22841408017063a02e41b082db04b620d451084e90f421eb43d187c10d9e26fc0e0806f0c0e0b4c018886f111e1df45d780f700ee049c10a406f963603e200bc001003622840d180470502073403780b105b620d451084e90f4609847128001002e0732058c1cd014e05bc2a6883502e60e44447406f85021f6444581a3000217840e68487099e17a43d087ad0f461b3c4a889bf016206c416d8835038238943e0806f175e02cc32b81668363133c2f487a312a2299c2a980a702de2ed409381b0850304dc39b81128363133c2f487a3137e254424387d9111606c405882bd0c0e195c43740f9980203e2136c3fb0001098620685530501068e000800704c1050e2748c048003068c000814304d9068e000828b04d9010e13382db0e6e26f40d140018db209b4000818300860a3417084a280870004136813304ce010c5228db102de0972140c2d906d509b61cb800084d302943be40018db20002119c4e9027e02bc33582d9082229ec08685f10f5a1e8c3d5867312a226fc3ae8109176a06c4184408b9902223a01cc10d17e1000601c8001021e228201cc0011142022c01c834e84271c74193408b85ce02e418a400180020a3c0458001000a0c7414680b904b610a42424001800201ac00a81948417105c08684e90be21eac3ae84690f46258c0ed89510f5a19cc0578a7b035a02dc11b8109058d022e40587f30416022a108c28d0121022e04587f283bf179c0e684e1063d06b6274841b03bd065e133825082870a4413640018db2000401c813280c72b8c3d189bf12a20b542738551035a1bc4031836b093a050c1d34177914208cc06e4001872e0002060c41b05aa1fcc05789b30181054e0e684e103bd04864df84e10a860dcc1d4849c820702ac1e040c184ca29240a940018206030400086d9021f00e4140888682070304147800080bf081c02f40d7853a0a5a029c33500a50306060826c81a70b041b7405f864a0f74190832f00f2107c23f805f01ad03060008015851204ba000c0010fda07dc0d74001802a0004146800f000a07dc18e401584da073406080010fe600540fb82070b52154418e86ed04f6034c0bb888e81a7154437684e9027e012c16a86f1094a174c14d876d0ed622e420c86cf0e3e0bfc0e083130e261cc41cc4015833e2274274813f0dba1e3c1de85510029030613286d90182128c498833904d20de2060c265051a0002007c00f1015000600080c1063a034c05c83d106ca096a060c3b3000a003c045c2e7050600e43f84067816a022a000c6d904262284081820700020c7406980b9079a019c0cb82108003081c060800101060cd408740c181820ecc149410f864a014e159805281830d9c1b482b480cf034c10380c107460fa4000847b01060ac419a812100ce0b0459c4103839a084c274889d02060c7406980b907a2096c1678137021d040e3f9888b0fb2040c09b82ad807221bc231825a852700e4006410389d2150c2f887a31a1e102420089bf074a02dc37c83b3176e040c15e86f5052609bc00680ff189d084e36c82b70559065e23a8001032e084a156c1cd053e0c7406982650172) (ReplayFast.packedGroup 6 0x340158da10f421f0408388a1111600b43d1860710de2ebc3d5871f137e25442748031111e0b54025814f164e33d418982ff11560e1438982a501aa282c313403180020ecc083800f004201ec06183910ef9008600083b3020e003c0178001001a0ecc083888b0fb222847128001002e17840e6800309c217a43d686730f521c743d0802d01da00843d186f9137e254436787c117ce2ebc01981e1006204ec11e83b10156093c07387af017a0712019c6bd01e2011411881f48063025c0f0401780020ecc00b402d8712202c006c0010766041c035800d0306185400083b3020e000c00781cd053e0654445820b07f500361d9802a800f000c00080db196e110c58082c680070004003810704ca001c18e8001000e041c3ec888b039a0184274802d0bc2003c1fd85f10f46000c137800d016e00c4061804d059e0b5444783a30066269c20086110c1e01e403680d28067073400085e100c2001c083888b0fb20fec27485f10f46003405b804d006600b4001800f0a6e126c02b804306d20d9c307807880af05340678d950269010e0b78042809b13a437c89bf12a2045408180928067001c0008107005a018444581cd09d217c4001826f001a00c4061800f00660b04195861100f100ce007802d059a001c000810700c2222c0e684e90be2000c137800d0062030c11d80a303ca0384157827c8063073400087a3016e1ea438e89bf12fe13a42a189a7074a1024039400d8006000400381071589000e00083fb039a018427480070bc217c43d186f912c626fc4a887ad0d9e19cc3d087c112b6041c3ec888b005a21bc00180b70062030c019800d08020da41b3861903b62cf40ab80790126223c24a849b030e0dc402b806315ae0af432e879904e228142248497019100ce0008007020e00c40618003039a018427483fb0bc217c43d1886f11161eb43ec802d016e1be44df89510ce61e843e080ff059a07ac026888f0066269c1d28077090e127432b83bb0cba301c0638045019101de0c082eb01ad00ce0008007020e0734030888b0fb20fec27485e10be21eb433987a312a226fc37c8003016e03fc026888f005a0b340f58031018621bc36787a10f82003c29b853f0066121c32b80930936018c15e865d075e1e641388a05089210740644063800226fc4a887c1039a13a42f081690d1e2fac04483af180e0712019c3a3053a00ca026c4470156294a018c001000e041c0e6806109d20fec2f887ad0f4621bc3ec8003016e19cc3d087c1005a0c442a18d0f081204841dd8062800700040038107039a018427483fb030617c43d4871d0f5a19cc3d0895b005a003c09588a106da000c06e80ff059a11dc23c807b0d8e013429b8cd90062320407a888e809b003c01681cd00c20004003810707f601ec03b836d09d217842f88c3f00da0dbc16782f7060a01fc12d8137025a013203fc16f04a606fc0f3407b82ba02d412d407787d605bc12b4073801e08d40078001039a1b5409c84890b0a14bc0db81b880c7178404340618002001c083802d001e20d4133811904ba26f40b74057846e0af4082813c805b001c0008107001e00b4017c397106900b600083fb000e0c740e68107005a04ac04787a3137e25443d0895b001e228406e84e1015e1be40178401077e0f14185821f0fb2222c18280ef03fd00be0008007020e00b409588a10c0e00041fd831d039a02bc2708c9d000500b60078001000e041c1fd802d106a046418e841b0c2a073411482890a6e150c437848d136203040f481e3111e00bc05181c70746146403982790b9500b6003831d0836000405781070fb2222c2f081cd09d206b46d0877701861e843d1853f0a9e256c4a886f902ae2cf404283c5111e096408282bd059e1c4404d8072800f000402783dd01d60f74003802d083e10ac0ba828915d22ce2028c349048900b60038051005a0f2c3078611048d001e1ee80010036228421683cd014e0fec0ad800100362f64003402d801e0f3405d8239029a070c0164031839a13a4000858914ce0614666402d801e0f2c098868503cd007601688d8800f00040e68031003a20d400d80070a86138450a89a70f460a3c20089bf0172057a028c0eb051e0a12021c05700d21df2018c04307d200c400e8835051e03aa021c01d0062123441a8175001e0f741e5805107421a140a6843903d100ee1f1877c805700040838835003b003c1cb4017820e0992007c001039a005c03185e10086003c1d9803b0039003e0e68043027e003c00b800100c616a40ef85e10a8e018401587ff15ba01da015c1cd002e151c03185a903be00042f080431b421e8c4df8387044a04fc00e802b196901de00080170b5207342a3806303be003c03085e1008636843d4871d0162064c0f6813f0f4626fc1aa83a5070e1eb4367818d044a1ffc20481e10d7a1cbc0b8807a80c318542f085e71a320d5c0d940438002003c00b80630b52077c2f081cd0a8e010c03087770bd210043d18291137e02e41e8825b059e0932030c00f002e000418e810700fd010e021803b0002003c00b85a900c6077c2f081cd0a8e0184146888f0eee0fa42008291017202941e940618002005c03181cd020e023c44787a3137e01dc000800f00c6073400b81d303a100ee000800f002e018c2d481df0bc207342a38d19063a00ec0ec8ae30522))) (q (q (ReplayFast.packedGroup 6 0x77418e82e707f6222c3ec801900aa00fc2f687a10f5a1e8c3d487c10ce61b3c4b1871d005a06a4279804b0022030c4b78031033e0b940c881790252102415e80ab173900c6004831d01ce096c033846302fe07ba008c4f30bc2030401880d902ca0a5414b82fb0b02004431382cf03f201fc09b808c805b1784004831d05ce0fec02a85ed0f521c743d189630f5a1b3c3d087c1007e07743ec888b060a012406184ef12de01bc1148409005a0a1c0cf81930dee05e42c6816d020a1cb401980710729012606e80cb00620e8c03b808702660124036817f063202040e580130b72020c1fe837680ab05ec06380548033002400c82e6811b17843bf8c81011a03ec10e406380c6057401e406f8a6e152c06a406780ce05ba02ec0a7002d012600481dd0ef900fe41a81af01e500b6067803f01a9006e02285370f690066004831d0bc21ed429b801b005a035400c402d852201ba00cc009063a17843da8537003617b43d5875d019e039c00c80c3012e0654447838d196d006e01580d080130254004401195ea13cc0258dc2801700b40664009801202f4024400980122284005801105c6027c02a80bb125a213449888dd00ba202c501828b0f5a1eac3d486cf0e3e1c7400d81f68177039c064400b914224c4005892d013e0154426802307f608bc46e8d2101430a2c09b81468047039c42688dd114224c4010ca030f5a19cc02c825a8017030406780e315fa27ca004c023004202ec171806d02fe03d4004828d0fe50026171806d02fe03d4008800b065e0b8c00980a100110156133805481eb073c04d4021804202ee056889e8043008c01080a90fe5008601d801101ea002c1718021065e10ac03c403b817600ea010c3d1065e0282005c09f0042003c00540f581ce0b8c064c32f0137028403c80610085008e07a80f7004605fc03683fb067e013c003809b006a073c0648013083e0ff41ee838281ef008c1a2803b002d0326007809f813e032406580ef01ce0c6c299842481eb033c011c023052207da011c04f0042060c148828d02f90086011802104a9008e1338022807f032c01f4001824a0002071c0e3000103c61b18000818b031400040ef83aa0002076c48b000103ae0e4800081d309dc000407580ea000201ac0350001039e3a6800081cb113c00040e183e2000206fc2bb0001015602a800081bb07ec00040db8296000204fc09f0001035e0d2800081ab069c00040d3994e0002068c3d50001033e1c0800081970a9c00040c986060002063c301000103061358000817b0b5c00040b782c6000205ac0e5000102ce23080008163037c00040ad83560002054c217000102966858000812b0254000408181020002051cdc70001028669c800081371154000409799860002049c44d0001023e5a5800081131c9c000408794560002001c00304010216213800080ff12bc000407382c20002036c151000101a6285800080c70bb40004061866e000202bc2ef000101361788000808b12ac00040438962000201ec4b3000100c61eb8000805f0e4c000402d8a1a0002015c1590001009617480008043062c0004011800209ac13d80e30021006e11288dd05a2012c4fb8581058a066200bc45b0001003e147889d001b0a3c08684171562223a005c28d0049001e000874d028d000e24980018002013c003888b0005001e000800d051e006a001c00b063a179c001800f0002001c45080170b520d6401e86050485005e001800107f6003408685e1039a003c0038397106a36843d5875d080e1e8c4df87ad0ce613a4088889d002e32040e684871142000c006810d00021784447802b005a008420a849d069a0812016c00b001e07340c481d68057148449f8a3f187d005e00780010bc2000c0e68397106a36843d6867307f600340868c81001e00042f08003039a0e5c41a8da10f561d743d68673001a043400b400780020fec007802f039a13a4000800314421eac3ae87a312c61784006841704c61ddc0ed8351000d0086001800d021a000451087ab0eba101c007818905560d6c1044007839a000c000800d0bc236843d5875d0f5a1b3c33987a10f8213a420b8153001e04340a180ad040a305420381bb01520af409d819d000d0036000804f001a222c16482c3039a002c18e8a210f4602e40a4825b137e20dc09b84e909410036005831d0006003c00081cd0bce1784006861506c2006c3038c370fb221bc1ac85a901720e5c1e8825b05a620d41fd82cf026e223c0c78da100961e843d687ab0f821b3c38f8baf033a0c4a00bc0a1111d0036006801700020734005831d14421e8c4df802109d202e412d813704e500860158003001e0e5c0be400d802e0004010800d004200ae005831d0292008a006c3fb000217840e684e90bd61eac3ae87ad0ce61c1c0018117182a185c2328443001a0a8410d8c848043005c0e685430a6e002c18e8003001e05f44d880b9023209a403481e8802f000400d88a0801b073400085e1000636843d189630c32153c3d087c10f561d740dd81db0f5a19cc5fe82028017000c00081cd0766005c01584e9001631341fd400b802e0ecc010800d0002041c45087d9111617840e68003005636843d686730f421f043d184e9005a1be4303886f175e00c4243800b0cae196c5fe80f1054a338a018c001002e17840e680030766) (ReplayFast.packedGroup 5 0x77406187d90b12135411f87a10f461ea43e0871d012a0b9c19f84130882039c1cb811b02fa096c2318067006621bc37b80350c1e100430880df059a004c1ae8480800700141fd804f0bca16a400e831d03ba222c3ec80210256012408d84dd19321e843d687a312b61f043398951002e02bc20d8289021208dc57c83bf0522027400185d90b1e104c25d862701fa05ac1544017803a013c024811b07f6007c0d48349002d007e00e81dd0b5200840958009044601a400b806700da021c05280130c2204ca00bc01d03ba028a004c31d01ce00bc00b807b0012118c033804305e6007c43781c306760392024c02b0e6d008600e8021007702541734021800a00740ee831d07f6013c2f286150042046c0be84dd0522019405789ab03520b3c03480928043007418e802b009e103c51080330f45007600285a907f6013c01080c5009200ec18385f10f5a19cc3678051003a01740258059002e0884050819a80a301241468091009100ee01080c50b5200ac005826700750126002804f07f6008406282230bca228444784db0bd21eb43678049106a015c02a840100a1015e0248835009e00841fd80c5111e039c017801700860f2402840498042088c4508057009100ee16d809900750126133804880430084031804d87f600de14580b904b603ac039803680430fec026806300de013c0738001012a2374010884c80df16a400580d3000a013c08b82db014e00ec07783e711b9018e0268061812a2282026c211000a18541fd804f0bca013441a817d0bda0a4408687ad01ce0004339805b911e123c12d404d809e179c30a8343009a015e14882f8808b002c01780b3008a016a026c0050b52002c01780b7016604640fe80b100ae03b42e483ab00fa09e2024c5a9001602cc0fe80850162013464880488067254412d80a70065017624682231099016e02682ca80ab02fc57c4045829a0112024c005023202cc042802f01da013402d82791afd010600284d50b12178c08685f10f421eb43d4895b0ce61c740f98c15048100f64bd80e88063001420d84d50bca08b4205823f0eee03f43d1853b0a922544057824a805b00142f180e9014e0d4a008c0af02023262004c0e7005e01a4040803d00c60b2a002c00900220014020806a800b002418e8011000a01aa008c009002205544834011812a00241738011005a0154004831d023600c40d48a030f460a44073805d007f254420d80338112343a018c2910196039c05a80d500c20b8c03c402d80120c7417383fb083602bc1148a210f460a444a880e7011100460088009063a0b9c002803100330a1c0974005800a02a2008c5e10012)) (q (ReplayFast.packedGroup 4 0x2540ca4001800200240958291113a000c0048207064a014c166832f00160cc4240400b86ce0df2004c0030002002418e800f00d6002c36c819480170014035889f0bc6002c36c802b00362282004c005113a000c00b8001012a2284148806b113e000c00482f902f9002644e8c0d06c2023a000c00900d6227c3f98003002620d4000831d00220054095401180220012000c009113a000c02f800500d6227c009883509ba002444e85f10f5a19cc3f9810d106a039c000805a80270014004889d00d6227c2f187f301660b3c009831d015e17b43d18951136a0f1420d812a8013025444e801d00120b9a00ec005113a01ac44f8003012a004c0be8017818a0502009c0451139000e00980030516000c009800f85220182001c0130006013c2f383fb001e009c1cb8095002e00744268023045e009402080e101ae0fa407888c8803b004c147800e802f0254147892c801f00140098003009e0fec2f2888b0fb222741cb8835001e0c742f687a10f561d7401d8005009e00c41138262801f0014027889d0bca02544508ac7001e1e843e08bbd0882005c01280d707d201d407084730741005e002827506e9003e027802d001d004e00183fb0026012400b804d004d005e44e8835033e018400281d1009d004e0028003009e179c2f28007063a) (q (ReplayFast.packedGroup 3 0xa3c001810e800f001c004804680170a340004007800e02e400083b3022e0254004800b11ba009413f888713f20f42005c00509b617c43d6867304b600ac640884c8013000414680068003002c0078009000605dc002806b113e178c00084d50fe6004418e85e90f46002c05780e7007d00460028009001b000c0a080e7004a035c070809a8017000c04a88a10032000c00380e7055a0c72004c00500d6227c00084d50fe617c43d6867300160c7401c806b00920022005c0050fe601ac44f800109aa17c43d587ad0ce6002c086800d106a00f4045400d801e01ac44f80951142003406d83450ef9002e03582f90013) (ReplayFast.packedGroup 2 0x2025400282e6800300040038001006e000a002c00b000700a40018001012a02b4498400380060004013800507120b9a002c0010006009c30a80a880070004004828b000a000c0064009800607da003c0950151000e04a80070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461461 : (runProg 6 (evenMask 217) (s2461461,get4 s2461461 0) p2461461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h64 h75 h90 h91 h96 h107 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2461461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3953 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u71 Z1161 71),Z2329,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u71 Z332 71),Z4060,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u30 Z1503 30),Z2485,Z3384⟩,⟨⟨Z762,Z4134,Z762,Z762⟩,(R u107 Z1799 107),Z2680,Z3616⟩,⟨(R u91 Z961 91),(R u101 (R u71 Z2000 71) 101),Z2806,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3971,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1193,Z2358,Z3211⟩,⟨⟨Z386,(R Z4077 u96 96),Z386,Z386⟩,Z1562,(R Z2565 u58 58),Z3439⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z4157,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,Z1868,Z2700,Z3661⟩,⟨Z1011,Z2053,Z2841,Z3858⟩⟩,⟨⟨⟨Z155,Z3990,Z155,Z155⟩,Z1221,Z2382,Z3298⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z4096,(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,Z1659,(R (R Z2641 u113 113) u123 123),Z3505⟩,⟨Z880,(R u101 Z1896 101),Z2760,Z3733⟩,⟨Z1051,(R (R Z2141 u44 44) u58 58),Z2902,Z3880⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4010,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u91 (R u75 Z1375 75) 91),Z2450,Z3323⟩,⟨⟨Z680,Z4114,Z680,Z680⟩,Z1735,Z2658,Z3550⟩,⟨(R u90 Z910 90),(R u101 Z1934 101),Z2786,Z3764⟩,⟨(R Z1123 u94 94),(R u107 Z2252 107),(R u57 Z3000 57),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3957 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1171 71),Z2335,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u7 Z340 7),Z4064,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u30 Z1510 30),(R u57 Z2493 57),Z3390⟩,⟨⟨Z769,Z4138,Z769,Z769⟩,Z1831,Z2684,Z3620⟩,⟨Z976,Z2025,Z2811,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3976,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1197,Z2365,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z441,Z4082,Z441,Z441⟩,(R Z1574 u27 27),(R (R Z2588 u113 113) u122 122),Z3446⟩,⟨⟨(R u1 Z814 1),Z4161,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 Z1874 37),(R u37 Z2712 37),Z3668⟩,⟨Z1020,Z2057,Z2859,Z3862⟩⟩,⟨⟨⟨Z160,Z3995,Z160,Z160⟩,(R Z1232 u96 96),Z2398,Z3307⟩,⟨⟨Z599,Z4100,Z599,Z599⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2646 u113 113) u123 123),Z3510⟩,⟨(R u90 Z892 90),(R u101 (R Z1904 u69 69) 101),Z2767,Z3746⟩,⟨Z1060,Z2161,Z2907,Z3884⟩⟩,⟨⟨⟨Z290,Z4014,Z290,Z290⟩,(R u91 (R u90 Z1424 90) 91),(R (R Z2461 u44 44) u64 64),Z3328⟩,⟨⟨Z689,Z4120,Z689,Z689⟩,Z1752,Z2662,Z3560⟩,⟨Z921,(R u101 Z1939 101),Z2792,Z3780⟩,⟨(R Z1128 u94 94),Z2260,(R (R (R Z3073 u44 44) u58 58) u64 64),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3961,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1177,Z2342,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u7 Z344 7),(R Z4068 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u30 Z1520 30),(R u57 Z2506 57),Z3408⟩,⟨⟨Z774,Z4149,Z774,Z774⟩,(R Z1843 u44 44),Z2688,Z3644⟩,⟨(R Z991 u28 28),Z2030,Z2821,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3980,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1201,Z2369,Z3246⟩,⟨⟨Z455,Z4086,Z455,Z455⟩,(R u91 Z1592 91),(R (R Z2592 u113 113) u122 122),Z3477⟩,⟨⟨(R u65 Z840 65),Z4165,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 Z1880 37),(R u101 Z2729 101),Z3691⟩,⟨Z1025,(R u57 Z2074 57),(R Z2880 u64 64),Z3868⟩⟩,⟨⟨⟨Z179,Z4001,Z179,Z179⟩,(R (R Z1256 u26 26) u27 27),Z2411,(R Z3314 u96 96)⟩,⟨⟨Z635,Z4105,Z635,Z635⟩,Z1723,Z2650,Z3519⟩,⟨(R u90 Z899 90),(R u37 Z1908 37),Z2771,Z3756⟩,⟨(R u30 Z1087 30),(R (R Z2168 u105 105) u122 122),Z2911,Z3897⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4051,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u30 Z1448 30),Z2476,Z3337⟩,⟨⟨(R Z702 u94 94),Z4125,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1758,Z2666,Z3601⟩,⟨(R Z943 u27 27),Z1958,Z2796,Z3786⟩,⟨(R u7 Z1137 7),(R Z2275 u76 76),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z3944 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3967,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1186,Z2346,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4073 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1553,Z2553,Z3433⟩,⟨⟨Z778,Z4153,Z778,Z778⟩,Z1864,Z2692,Z3653⟩,⟨(R Z995 u28 28),Z2035,Z2833,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3986,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1209,Z2373,Z3292⟩,⟨⟨(R u90 Z485 90),Z4092,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u30 Z1609 30),Z2615,Z3488⟩,⟨Z865,(R u101 Z1890 101),Z2754,Z3710⟩,⟨(R Z1044 u5 5),Z2126,Z2887,Z3876⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4005,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2435,Z3318⟩,⟨⟨Z653,Z4110,Z653,Z653⟩,Z1729,Z2654,Z3528⟩,⟨(R u90 Z905 90),(R u37 Z1912 37),Z2780,Z3760⟩,⟨Z1109,(R u107 (R u75 Z2214 75) 107),(R u57 Z2926 57),(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4055,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u125 Z1489 125),Z2481,Z3359⟩,⟨⟨(R u7 Z713 7),Z4129,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1763,Z2676,Z3611⟩,⟨(R u91 Z948 91),(R u37 (R u7 Z1974 7) 37),Z2800,Z3801⟩,⟨(R u7 Z1146 7),(R u101 Z2304 101),(R (R Z3100 u122 122) u123 123),(R Z3948 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3954 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1163 71),Z2330,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4061,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u30 Z1504 30),Z2486,Z3385⟩,⟨⟨Z764,Z4135,Z764,Z764⟩,(R Z1814 u67 67),Z2681,Z3617⟩,⟨Z970,Z2011,Z2807,Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3973,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1194,Z2359,Z3231⟩,⟨⟨(R u1 Z392 1),(R Z4078 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1563,(R Z2566 u58 58),Z3441⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z4158,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,Z1869,(R u37 Z2703 37),Z3663⟩,⟨Z1014,Z2054,Z2855,Z3859⟩⟩,⟨⟨⟨Z157,Z3992,Z157,Z157⟩,Z1224,Z2385,Z3301⟩,⟨⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z4097,(R (R (R Z570 u11 11) u28 28) u44 44),(R (R (R Z570 u11 11) u28 28) u44 44)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2642 u113 113) u123 123),Z3506⟩,⟨Z883,(R u101 Z1898 101),Z2764,Z3735⟩,⟨Z1054,(R Z2142 u58 58),Z2903,Z3881⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4011,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u91 (R u75 Z1384 75) 91),(R (R Z2456 u44 44) u64 64),Z3324⟩,⟨⟨Z682,Z4115,Z682,Z682⟩,Z1749,Z2659,Z3551⟩,⟨Z913,(R u101 Z1936 101),Z2788,Z3775⟩,⟨(R Z1124 u94 94),(R u107 Z2254 107),(R u57 Z3001 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3958 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1172 71),Z2336,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u7 Z341 7),(R Z4065 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u30 Z1514 30),(R u57 Z2497 57),Z3394⟩,⟨⟨Z770,Z4139,Z770,Z770⟩,Z1837,Z2685,Z3632⟩,⟨Z980,Z2026,Z2813,Z3826⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3977,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1198,Z2366,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z444,Z4083,Z444,Z444⟩,(R Z1578 u27 27),(R (R Z2589 u113 113) u122 122),Z3469⟩,⟨⟨(R u1 Z823 1),Z4162,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 Z1875 37),(R u37 Z2716 37),Z3670⟩,⟨Z1021,Z2059,Z2862,Z3863⟩⟩,⟨⟨⟨Z161,Z3996,Z161,Z161⟩,(R Z1233 u96 96),(R Z2404 u43 43),Z3311⟩,⟨⟨Z609,Z4102,Z609,Z609⟩,(R u101 (R u65 Z1692 65) 101),Z2647,Z3512⟩,⟨Z894,Z1905,Z2768,Z3752⟩,⟨Z1067,(R (R Z2164 u105 105) u122 122),Z2908,Z3885⟩⟩,⟨⟨⟨Z291,Z4015,Z291,Z291⟩,(R u91 Z1429 91),Z2464,Z3331⟩,⟨⟨Z696,Z4121,Z696,Z696⟩,Z1753,Z2663,Z3589⟩,⟨Z924,(R u101 Z1940 101),Z2793,Z3782⟩,⟨Z1129,Z2261,(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3964,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1182,Z2343,(R u125 Z3155 125)⟩,⟨⟨Z360,(R Z4069 u96 96),Z360,Z360⟩,(R u30 (R Z1521 u26 26) 30),Z2541,Z3415⟩,⟨⟨Z775,Z4150,Z775,Z775⟩,(R Z1844 u44 44),Z2689,Z3645⟩,⟨(R Z992 u28 28),Z2031,Z2824,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1202,Z2370,(R u125 Z3252 125)⟩,⟨⟨(R Z461 u26 26),Z4089,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u91 Z1597 91),(R Z2593 u122 122),Z3479⟩,⟨⟨(R u65 Z843 65),Z4166,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 Z1883 37),(R u125 (R u101 Z2734 101) 125),Z3694⟩,⟨Z1028,Z2117,(R Z2881 u64 64),Z3873⟩⟩,⟨⟨⟨Z180,(R Z4002 u96 96),Z180,Z180⟩,(R u90 Z1328 90),(R u107 Z2414 107),(R Z3315 u96 96)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4107,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1724,Z2651,Z3521⟩,⟨(R u90 Z901 90),(R u37 Z1909 37),Z2772,Z3757⟩,⟨(R u30 Z1091 30),(R Z2169 u122 122),(R u57 Z2920 57),Z3899⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4052,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u30 Z1452 30),Z2477,Z3339⟩,⟨⟨(R Z703 u94 94),Z4126,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1760,Z2667,Z3602⟩,⟨Z944,(R u37 (R u7 Z1962 7) 37),Z2797,Z3787⟩,⟨(R u7 Z1139 7),Z2276,Z3095,(R (R Z3945 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3968,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1187,Z2348,(R u125 Z3186 125)⟩,⟨⟨(R u71 Z367 71),(R Z4074 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1555,Z2560,Z3434⟩,⟨⟨Z780,Z4154,Z780,Z780⟩,Z1865,Z2693,Z3654⟩,⟨(R Z996 u28 28),Z2048,Z2834,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1212,Z2374,Z3293⟩,⟨⟨(R u90 Z486 90),Z4093,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1614,Z2616,Z3489⟩,⟨Z868,(R u101 Z1891 101),Z2755,Z3712⟩,⟨(R Z1046 u5 5),Z2135,Z2888,Z3877⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4006,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2437,Z3319⟩,⟨⟨(R u30 Z664 30),Z4111,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1730,Z2655,Z3534⟩,⟨Z906,(R u37 Z1913 37),Z2781,Z3761⟩,⟨Z1112,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u57 Z2927 57),Z3912⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4056,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u125 Z1493 125),Z2482,Z3372⟩,⟨⟨(R u7 Z714 7),Z4130,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1765,Z2677,Z3613⟩,⟨(R u91 Z952 91),(R u101 (R u71 Z1988 71) 101),Z2802,Z3803⟩,⟨(R u7 Z1148 7),(R u125 (R u101 Z2310 101) 125),(R (R Z3101 u122 122) u123 123),(R Z3949 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3955 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1165 71),Z2332,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z334,Z4062,Z334,Z334⟩,(R u30 Z1508 30),Z2487,Z3386⟩,⟨⟨Z765,Z4136,Z765,Z765⟩,Z1818,Z2682,Z3618⟩,⟨Z971,Z2022,Z2808,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3974,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1195,Z2361,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z410 u11 11),Z4079,(R Z410 u11 11),(R Z410 u11 11)⟩,Z1568,(R Z2567 u58 58),Z3443⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z4159,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,Z1870,(R u37 Z2706 37),Z3665⟩,⟨Z1017,Z2055,Z2856,Z3860⟩⟩,⟨⟨⟨Z158,Z3993,Z158,Z158⟩,Z1227,Z2386,Z3302⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z4098,(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2644 u113 113) u123 123),Z3508⟩,⟨(R Z889 u26 26),(R u101 Z1899 101),Z2765,Z3737⟩,⟨Z1056,(R (R Z2143 u44 44) u58 58),Z2905,Z3882⟩⟩,⟨⟨⟨Z287,Z4012,Z287,Z287⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R Z2458 u44 44) u64 64),Z3325⟩,⟨⟨Z683,Z4118,Z683,Z683⟩,Z1750,Z2660,Z3557⟩,⟨Z917,(R u101 Z1937 101),Z2790,Z3776⟩,⟨(R Z1126 u94 94),(R u107 Z2255 107),(R u57 Z3010 57),Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3959 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1174 71),Z2340,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u7 Z342 7),(R Z4066 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u30 Z1515 30),(R u57 Z2499 57),Z3397⟩,⟨⟨Z771,Z4147,Z771,Z771⟩,(R Z1839 u44 44),Z2686,Z3633⟩,⟨Z982,Z2028,Z2815,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3978,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1199,Z2367,(R u125 Z3240 125)⟩,⟨⟨Z451,Z4084,Z451,Z451⟩,(R Z1579 u27 27),(R Z2590 u113 113),Z3470⟩,⟨⟨(R u1 Z825 1),Z4163,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u37 Z1876 37),(R u37 Z2719 37),Z3689⟩,⟨Z1022,Z2060,Z2866,Z3864⟩⟩,⟨⟨⟨Z163,Z3997,Z163,Z163⟩,(R u57 Z1253 57),(R Z2408 u43 43),(R Z3312 u96 96)⟩,⟨⟨(R Z620 u5 5),Z4103,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u101 (R u65 Z1698 65) 101),Z2648,Z3514⟩,⟨(R u90 Z895 90),(R u37 Z1906 37),Z2769,Z3753⟩,⟨(R Z1075 u69 69),(R (R Z2166 u105 105) u122 122),Z2909,Z3886⟩⟩,⟨⟨⟨Z293,Z4016,Z293,Z293⟩,(R u90 Z1435 90),Z2471,Z3333⟩,⟨⟨(R Z699 u94 94),Z4123,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1754,Z2664,Z3598⟩,⟨(R Z938 u27 27),(R u101 Z1941 101),Z2794,Z3783⟩,⟨(R u7 Z1132 7),Z2263,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z3940 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z3965 u96 96),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1183,Z2344,Z3158⟩,⟨⟨(R u71 Z362 71),(R Z4070 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 (R Z1525 u26 26) 30),Z2547,Z3417⟩,⟨⟨Z776,Z4151,Z776,Z776⟩,Z1847,Z2690,Z3651⟩,⟨Z993,Z2033,Z2829,Z3831⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3984 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1205,Z2371,(R Z3262 u123 123)⟩,⟨⟨(R u90 Z483 90),Z4090,(R u90 Z483 90),(R u90 Z483 90)⟩,(R (R Z1603 u79 79) u96 96),Z2594,Z3483⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4167,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101),Z3696⟩,⟨Z1030,Z2122,(R Z2884 u64 64),Z3874⟩⟩,⟨⟨⟨Z183,Z4003,Z183,Z183⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R u107 Z2420 107),(R Z3316 u96 96)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4108,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1726,Z2652,Z3522⟩,⟨Z903,(R u37 Z1910 37),Z2776,Z3758⟩,⟨(R u30 Z1094 30),(R u107 (R u75 Z2203 75) 107),(R u57 Z2921 57),Z3901⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4053,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1473 u61 61),Z2479,Z3351⟩,⟨⟨(R Z704 u94 94),Z4127,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1761,Z2674,Z3604⟩,⟨(R u91 Z945 91),(R u37 (R u7 Z1971 7) 37),Z2798,Z3789⟩,⟨(R u7 Z1143 7),(R u37 Z2278 37),Z3096,(R Z3946 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3969,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1189,Z2353,(R u125 Z3187 125)⟩,⟨⟨(R u71 Z368 71),(R Z4075 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1556,(R Z2562 u58 58),Z3436⟩,⟨⟨Z782,Z4155,Z782,Z782⟩,Z1866,Z2696,Z3656⟩,⟨Z1001,Z2049,Z2837,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1215,Z2375,Z3295⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z4094,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,(R u30 Z1620 30),Z2618,Z3500⟩,⟨Z876,(R u101 Z1892 101),Z2757,Z3713⟩,⟨(R Z1049 u5 5),(R (R Z2138 u44 44) u58 58),Z2890,Z3878⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z4007,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,(R (R (R u90 Z1340 90) u94 94) u122 122),Z2439,Z3321⟩,⟨⟨(R u30 Z671 30),Z4112,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1732,Z2656,Z3536⟩,⟨(R u90 Z907 90),(R u101 Z1932 101),Z2783,Z3762⟩,⟨Z1115,(R u107 Z2250 107),(R u57 Z2928 57),Z3918⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4058,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1494 u89 89) u94 94),Z2483,Z3376⟩,⟨⟨(R u7 Z725 7),Z4131,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1787 u43 43),Z2678,Z3614⟩,⟨(R u91 Z954 91),(R u101 (R u71 Z1997 71) 101),Z2803,Z3805⟩,⟨(R u7 Z1149 7),(R u125 (R u101 Z2316 101) 125),(R (R Z3102 u122 122) u123 123),(R Z3950 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3956 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u71 Z1169 71),Z2333,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u7 Z339 7),Z4063,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u30 Z1509 30),(R u57 Z2490 57),Z3388⟩,⟨⟨Z768,Z4137,Z768,Z768⟩,Z1825,Z2683,Z3619⟩,⟨Z973,Z2023,Z2810,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3975,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1196,Z2362,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z440,Z4080,Z440,Z440⟩,Z1569,Z2580,Z3445⟩,⟨⟨Z811,Z4160,Z811,Z811⟩,(R u37 Z1873 37),(R u37 Z2710 37),Z3666⟩,⟨Z1018,Z2056,Z2858,Z3861⟩⟩,⟨⟨⟨Z159,Z3994,Z159,Z159⟩,(R Z1229 u96 96),Z2392,Z3304⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4099,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),Z3509⟩,⟨Z891,(R u101 Z1901 101),Z2766,Z3742⟩,⟨Z1058,Z2158,Z2906,Z3883⟩⟩,⟨⟨⟨Z288,Z4013,Z288,Z288⟩,(R u91 (R u90 Z1422 90) 91),(R (R Z2460 u44 44) u64 64),Z3327⟩,⟨⟨Z687,Z4119,Z687,Z687⟩,Z1751,Z2661,Z3559⟩,⟨Z918,(R u101 Z1938 101),Z2791,Z3778⟩,⟨(R Z1127 u94 94),(R u107 Z2257 107),Z3052,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3960,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1175 71),Z2341,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u7 Z343 7),(R Z4067 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 Z1516 30),(R u57 Z2503 57),Z3403⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,(R Z1842 u44 44),Z2687,Z3635⟩,⟨Z989,Z2029,Z2817,Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3979,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1200,Z2368,(R u125 Z3241 125)⟩,⟨⟨Z453,Z4085,Z453,Z453⟩,(R u91 Z1590 91),(R (R Z2591 u113 113) u122 122),Z3475⟩,⟨⟨Z833,Z4164,Z833,Z833⟩,(R u37 Z1879 37),(R Z2722 u61 61),Z3690⟩,⟨Z1023,(R u57 Z2070 57),Z2869,Z3866⟩⟩,⟨⟨⟨Z164,Z3998,Z164,Z164⟩,(R u57 Z1254 57),(R u107 Z2409 107),(R Z3313 u96 96)⟩,⟨⟨(R Z621 u5 5),Z4104,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1712,Z2649,Z3515⟩,⟨Z897,(R u37 Z1907 37),Z2770,Z3754⟩,⟨Z1076,(R (R Z2167 u105 105) u122 122),Z2910,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4050 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1447,Z2473,Z3335⟩,⟨⟨(R Z701 u94 94),Z4124,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1755,Z2665,Z3599⟩,⟨(R Z942 u27 27),Z1957,Z2795,Z3784⟩,⟨(R u7 Z1135 7),Z2266,(R (R (R Z3076 u28 28) u44 44) u58 58),(R Z3941 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3966,Z35,Z35⟩,Z1184,Z2345,(R u30 Z3178 30)⟩,⟨⟨(R u71 Z365 71),(R Z4072 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 (R Z1526 u26 26) 30),Z2551,Z3432⟩,⟨⟨Z777,Z4152,Z777,Z777⟩,Z1858,Z2691,Z3652⟩,⟨(R Z994 u28 28),Z2034,Z2832,Z3832⟩⟩,⟨⟨⟨Z87,Z3985,Z87,Z87⟩,Z1206,Z2372,Z3291⟩,⟨⟨Z484,Z4091,Z484,Z484⟩,(R u30 Z1608 30),Z2613,Z3486⟩,⟨Z864,(R u101 Z1889 101),Z2753,Z3708⟩,⟨Z1034,Z2124,(R Z2885 u64 64),Z3875⟩⟩,⟨⟨⟨Z186,Z4004,Z186,Z186⟩,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z2432 u79 79),Z3317⟩,⟨⟨Z652,Z4109,Z652,Z652⟩,Z1727,Z2653,Z3524⟩,⟨(R u90 Z904 90),(R u37 Z1911 37),Z2777,Z3759⟩,⟨Z1099,(R u107 (R u75 Z2205 75) 107),(R u57 Z2922 57),Z3907⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4054,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u125 Z1488 125),Z2480,Z3353⟩,⟨⟨(R u7 Z707 7),Z4128,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1762,Z2675,Z3610⟩,⟨Z947,(R u37 (R u7 Z1973 7) 37),Z2799,Z3791⟩,⟨(R u7 Z1145 7),(R Z2299 u61 61),(R (R Z3099 u122 122) u123 123),(R Z3947 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3970,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1191,Z2356,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u71 Z369 71),(R Z4076 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1557,(R Z2563 u58 58),Z3437⟩,⟨⟨Z799,Z4156,Z799,Z799⟩,Z1867,Z2697,Z3658⟩,⟨Z1005,Z2051,Z2839,Z3854⟩⟩,⟨⟨⟨Z141,Z3989,Z141,Z141⟩,Z1220,Z2379,Z3296⟩,⟨⟨Z557,Z4095,Z557,Z557⟩,(R (R Z1631 u28 28) u64 64),Z2619,Z3501⟩,⟨Z877,(R u101 Z1895 101),Z2758,Z3715⟩,⟨Z1050,(R (R Z2140 u44 44) u58 58),Z2896,Z3879⟩⟩,⟨⟨⟨Z247,Z4008,Z247,Z247⟩,(R u91 (R u75 Z1373 75) 91),Z2444,Z3322⟩,⟨⟨Z679,Z4113,Z679,Z679⟩,Z1734,Z2657,Z3545⟩,⟨(R u90 Z908 90),(R u101 Z1933 101),Z2784,Z3763⟩,⟨Z1121,(R u107 Z2251 107),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3921⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4059,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u30 Z1502 30),Z2484,Z3382⟩,⟨⟨Z758,Z4133,Z758,Z758⟩,(R Z1791 u43 43),Z2679,Z3615⟩,⟨(R u91 Z958 91),(R u101 (R u71 Z1999 71) 101),Z2804,Z3810⟩,⟨Z1151,(R u125 (R u101 Z2322 101) 125),(R Z3104 u122 122),(R Z3951 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461461 ok2461461)
