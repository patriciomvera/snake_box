import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1184660 : Store4 := (node (node (node (node (node (lf 155653) (lf 1843297) (lf 131953610063926) (lf 155653)) (node (lf 3691307043) (lf 2039929) (lf 3691307043) (lf 3691307043)) (node (lf 101717107974297) (lf 3506473) (lf 101717107974297) (lf 101717107974297)) (node (lf 5436448837) (lf 1245208) (lf 5436448837) (lf 5436448837))) (node (node (lf 29138736029715) (lf 66528037642281) (lf 138551351017536) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 1711436586065690716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136901614182553) (lf 3473729) (lf 136901614182553) (lf 136901614182553)) (node (lf 1522266157712302098) (lf 98966247473176) (lf 1522266157712302098) (lf 1522266157712302098))) (node (node (lf 1261025489527668744) (lf 13429734148749316948012) (lf 136355548954736) (lf 1261025489527668744)) (node (lf 91882494582086001678942224) (lf 3195139) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12953559213) (lf 3277149) (lf 12953559213) (lf 12953559213)) (node (lf 2039961) (lf 109962437656616) (lf 2039961) (lf 2039961))) (node (node (lf 53330676293657) (lf 13577312604388730732592) (lf 53330676293657) (lf 53330676293657)) (node (lf 169328347856916) (lf 3326223) (lf 169328347856916) (lf 169328347856916)) (node (lf 175926222913568) (lf 3424633) (lf 175926222913568) (lf 175926222913568)) (node (lf 68725718556749) (lf 139649520484396) (lf 68725718556749) (lf 68725718556749)))) (node (node (node (lf 4630814725) (lf 1585320401323032608) (lf 105565599039546) (lf 4630814725)) (node (lf 10920940888539839889416) (lf 25233924200) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 136902151184567) (lf 3391797) (lf 136902151184567) (lf 136902151184567)) (node (lf 14027432133) (lf 1490998) (lf 14027432133) (lf 14027432133))) (node (node (lf 46730922074117) (lf 16175145129) (lf 136352864600136) (lf 46730922074117)) (node (lf 7449485359) (lf 16980476124) (lf 7449485359) (lf 7449485359)) (node (lf 1531963) (lf 3424585) (lf 1531963) (lf 1531963)) (node (lf 1531274456545771540) (lf 109961363914776) (lf 1531274456545771540) (lf 1531274456545771540))) (node (node (lf 14698373275) (lf 139104396091565) (lf 139654889193596) (lf 14698373275)) (node (lf 132504104607913) (lf 3285391) (lf 132504104607913) (lf 132504104607913)) (node (lf 139100905971885) (lf 3514795) (lf 139100905971885) (lf 139100905971885)) (node (lf 16711950537) (lf 136350717116456) (lf 16711950537) (lf 16711950537))) (node (node (lf 2617548835) (lf 974931) (lf 2617548835) (lf 2617548835)) (node (lf 103366442524820) (lf 3211543) (lf 103366442524820) (lf 103366442524820)) (node (lf 1613893) (lf 3539321) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 109963242962996) (lf 14832853205) (lf 14832853205)))) (node (node (node (lf 13691617421) (lf 1612353545167503398) (lf 131953878499386) (lf 13691617421)) (node (lf 127555161366692) (lf 8389615723) (lf 127555161366692) (lf 127555161366692)) (node (lf 106115288703145) (lf 3522869) (lf 106115288703145) (lf 106115288703145)) (node (lf 15906611405) (lf 1736788) (lf 15906611405) (lf 15906611405))) (node (node (lf 10182981044251920580612) (lf 136905372803273) (lf 131955623329876) (lf 10182981044251920580612)) (node (lf 35737416622121) (lf 139104060407996) (lf 35737416622121) (lf 35737416622121)) (node (lf 104466222637210) (lf 3260747) (lf 104466222637210) (lf 104466222637210)) (node (lf 1843413) (lf 136349643374616) (lf 1843413) (lf 1843413))) (node (node (lf 990895282853150860) (lf 139104127393965) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 3557187619) (lf 3449251) (lf 3557187619) (lf 3557187619)) (node (lf 140200686117051) (lf 3375473) (lf 140200686117051) (lf 140200686117051)) (node (lf 1794203) (lf 100067101294636) (lf 1794203) (lf 1794203))) (node (node (lf 29140078338083) (lf 679987) (lf 29140078338083) (lf 29140078338083)) (node (lf 1396180759362289702) (lf 3424537) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 12101532526851584983048) (lf 3391869) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 139103053717709) (lf 136351522422836) (lf 139103053717709) (lf 139103053717709)))) (node (node (node (lf 1543675923) (lf 7584161833) (lf 116561118134336) (lf 1543675923)) (node (lf 1409195) (lf 8523833435) (lf 1409195) (lf 1409195)) (node (lf 136901614280873) (lf 3359035) (lf 136901614280873) (lf 136901614280873)) (node (lf 132505178579145) (lf 2064508) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 1252030385236402194) (lf 68727060930667) (lf 131956428636256) (lf 1252030385236402194)) (node (lf 35737416605713) (lf 210015244730478) (lf 35737416605713) (lf 35737416605713)) (node (lf 16980091067) (lf 3277139) (lf 16980091067) (lf 16980091067)) (node (lf 2040033) (lf 98967321215016) (lf 2040033) (lf 2040033))) (node (node (lf 1318945) (lf 1966319) (lf 1318945) (lf 1318945)) (node (lf 3691405331) (lf 3162383) (lf 3691405331) (lf 3691405331)) (node (lf 1581121) (lf 3359091) (lf 1581121) (lf 1581121)) (node (lf 68725718605909) (lf 116559775957036) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 12148088997) (lf 8121147447) (lf 12148088997) (lf 12148088997)) (node (lf 12752191671) (lf 3375401) (lf 12752191671) (lf 12752191671)) (node (lf 127557309112516) (lf 3506557) (lf 127557309112516) (lf 127557309112516)) (node (lf 17114603739) (lf 105565330604086) (lf 17114603739) (lf 17114603739))))) (node (node (node (node (lf 141839281831940) (lf 193520556802128) (lf 136351656640566) (lf 141839281831940)) (node (lf 3691372583) (lf 206716307161192) (lf 3691372583) (lf 3691372583)) (node (lf 136901614297269) (lf 3522857) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241755205) (lf 1376296) (lf 6241755205) (lf 6241755205))) (node (node (lf 46730922074131) (lf 62129453998121) (lf 116561655005256) (lf 46730922074131)) (node (lf 8707709976289488486540) (lf 208915598884972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7084382990303170461848) (lf 3506497) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1744981) (lf 100065759117336) (lf 1744981) (lf 1744981))) (node (node (lf 12416393365) (lf 16980517101) (lf 138554572243056) (lf 12416393365)) (node (lf 106114751766697) (lf 3227907) (lf 106114751766697) (lf 106114751766697)) (node (lf 139101174472877) (lf 3318163) (lf 139101174472877) (lf 139101174472877)) (node (lf 16711950549) (lf 116559507521576) (lf 16711950549) (lf 16711950549))) (node (node (lf 53330676293649) (lf 1085498367919587504) (lf 53330676293649) (lf 53330676293649)) (node (lf 1387137825643986964) (lf 3178773) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 175926222913568) (lf 3449251) (lf 175926222913568) (lf 175926222913568)) (node (lf 12839492374438441861196) (lf 100067638165556) (lf 12839492374438441861196) (lf 12839492374438441861196)))) (node (node (node (lf 40133852209157) (lf 1941737) (lf 109963645616186) (lf 40133852209157)) (node (lf 10920940892388331929608) (lf 16712016057) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 101717107875993) (lf 3424565) (lf 101717107875993) (lf 101717107875993)) (node (lf 15906513101) (lf 1523770) (lf 15906513101) (lf 15906513101))) (node (node (lf 46732801155093) (lf 16712016073) (lf 138551887888456) (lf 46732801155093)) (node (lf 7449468967) (lf 16980476092) (lf 7449468967) (lf 7449468967)) (node (lf 1414197357163462698) (lf 3490121) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1531270608053633044) (lf 116558433779736) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 14631256219) (lf 16980484301) (lf 14631256219) (lf 14631256219)) (node (lf 131953275011240) (lf 3326211) (lf 131953275011240) (lf 131953275011240)) (node (lf 16980091061) (lf 3359079) (lf 16980091061) (lf 16980091061)) (node (lf 16711950489) (lf 138549740404776) (lf 16711950489) (lf 16711950489))) (node (node (lf 2885984291) (lf 974899) (lf 2885984291) (lf 2885984291)) (node (lf 101167217803412) (lf 3227927) (lf 101167217803412) (lf 101167217803412)) (node (lf 46734412161093) (lf 3187075) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353243) (lf 116560312827956) (lf 16980353243) (lf 16980353243)))) (node (node (node (lf 148437157003280) (lf 1908841) (lf 138550948364346) (lf 148437157003280)) (node (lf 127555698237604) (lf 8389615707) (lf 127555698237604) (lf 127555698237604)) (node (lf 106115288703129) (lf 3359031) (lf 106115288703129) (lf 106115288703129)) (node (lf 1712209) (lf 1835104) (lf 1712209) (lf 1712209))) (node (node (lf 12147957909) (lf 136905372803241) (lf 136353669906516) (lf 12147957909)) (node (lf 62125695688745) (lf 2089087) (lf 62125695688745) (lf 62125695688745)) (node (lf 12685107381) (lf 3293515) (lf 12685107381) (lf 12685107381)) (node (lf 1745097) (lf 138548666662936) (lf 1745097) (lf 1745097))) (node (node (lf 2214846491) (lf 8523751535) (lf 2214846491) (lf 2214846491)) (node (lf 3557187603) (lf 3482023) (lf 3557187603) (lf 3557187603)) (node (lf 140200686117047) (lf 3457393) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810525) (lf 102266124582956) (lf 1810525) (lf 1810525))) (node (node (lf 29140078370853) (lf 1666398940255895602) (lf 29140078370853) (lf 29140078370853)) (node (lf 1396180759362289686) (lf 3490073) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 12101532530700077023240) (lf 3416479) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 14832804045) (lf 138550545711156) (lf 14832804045) (lf 14832804045)))) (node (node (node (lf 1812111379) (lf 8121032777) (lf 123158187999296) (lf 1812111379)) (node (lf 1523883) (lf 8523833403) (lf 1523883) (lf 1523883)) (node (lf 106115288604825) (lf 3375425) (lf 106115288604825) (lf 106115288604825)) (node (lf 123159329734856) (lf 2080894) (lf 123159329734856) (lf 123159329734856))) (node (node (lf 1253401) (lf 68726792478765) (lf 136354475212896) (lf 1253401)) (node (lf 62126769446957) (lf 210015244697710) (lf 62126769446957) (lf 62126769446957)) (node (lf 106115557138605) (lf 3391829) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843353) (lf 100066832859176) (lf 1843353) (lf 1843353))) (node (node (lf 35736342749209) (lf 2081007) (lf 35736342749209) (lf 35736342749209)) (node (lf 3959840803) (lf 3211535) (lf 3959840803) (lf 3959840803)) (node (lf 175926222913568) (lf 3252619) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332555767885) (lf 123156845821996) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 12148121765) (lf 1040503) (lf 12148121765) (lf 12148121765)) (node (lf 1556663) (lf 3408169) (lf 1556663) (lf 1556663)) (node (lf 181426532859980) (lf 3539325) (lf 181426532859980) (lf 181426532859980)) (node (lf 2089185) (lf 109963377180726) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 2483200005) (lf 193520556802080) (lf 138550679928886) (lf 2483200005)) (node (lf 1384489) (lf 25233924214) (lf 1384489) (lf 1384489)) (node (lf 106115288719529) (lf 3178801) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315497029) (lf 1409068) (lf 7315497029) (lf 7315497029))) (node (node (lf 46732801122323) (lf 66527500509225) (lf 123158724870216) (lf 46732801122323)) (node (lf 3288719403) (lf 208915598884956) (lf 3288719403) (lf 3288719403)) (node (lf 9150449853405433594024) (lf 3522881) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 51132995510293) (lf 102264782405656) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 101165808427156) (lf 16175177933) (lf 138555109113976) (lf 101165808427156)) (node (lf 132503030833321) (lf 3252619) (lf 132503030833321) (lf 132503030833321)) (node (lf 16980123837) (lf 3408225) (lf 16980123837) (lf 16980123837)) (node (lf 15101239449) (lf 123156577386536) (lf 15101239449) (lf 15101239449))) (node (node (lf 12953329817) (lf 1085497268139327664) (lf 12953329817) (lf 12953329817)) (node (lf 169328347742228) (lf 3195157) (lf 169328347742228) (lf 169328347742228)) (node (lf 869299194036617376) (lf 3473785) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 139103322218715) (lf 102266661453876) (lf 139103322218715) (lf 139103322218715)))) (node (node (node (lf 40134926082057) (lf 129757942939812) (lf 116560715481146) (lf 40134926082057)) (node (lf 10920940892388331913224) (lf 16712007864) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 136901614297257) (lf 3473717) (lf 136901614297257) (lf 136901614297257)) (node (lf 15906480325) (lf 1572928) (lf 15906480325) (lf 15906480325))) (node (node (lf 46732801122309) (lf 16712016041) (lf 139651399532616) (lf 46732801122309)) (node (lf 1450033) (lf 16980345020) (lf 1450033) (lf 1450033)) (node (lf 1414197357163462682) (lf 3195211) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1531274456545656852) (lf 123155503644696) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 990895282853200020) (lf 16980484269) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 3691421747) (lf 3350935) (lf 3691421747) (lf 3691421747)) (node (lf 16980091053) (lf 3309933) (lf 16980091053) (lf 16980091053)) (node (lf 1117015867118911640) (lf 139649252048936) (lf 1117015867118911640) (lf 1117015867118911640))) (node (node (lf 1351717) (lf 1007699) (lf 1351717) (lf 1351717)) (node (lf 103366241058964) (lf 3277079) (lf 103366241058964) (lf 103366241058964)) (node (lf 13758963909) (lf 3219847) (lf 13758963909) (lf 13758963909)) (node (lf 139103322218701) (lf 123157382692916) (lf 139103322218701) (lf 139103322218701)))) (node (node (node (lf 3288604689) (lf 8121098345) (lf 139650460008506) (lf 3288604689)) (node (lf 127555698294953) (lf 8389615675) (lf 127555698294953) (lf 127555698294953)) (node (lf 136902151184565) (lf 3424567) (lf 136902151184565) (lf 136902151184565)) (node (lf 62128917192777) (lf 1966192) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 14295670933) (lf 7449976939) (lf 138552693194836) (lf 14295670933)) (node (lf 35737416605737) (lf 1720444884832141422) (lf 35737416605737) (lf 35737416605737)) (node (lf 139100906021045) (lf 3342667) (lf 139100906021045) (lf 139100906021045)) (node (lf 2040021) (lf 139648178307096) (lf 2040021) (lf 2040021))) (node (node (lf 2214846487) (lf 7584210991) (lf 2214846487) (lf 2214846487)) (node (lf 3959873587) (lf 3514795) (lf 3959873587) (lf 3959873587)) (node (lf 140200551866551) (lf 3482023) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332555817045) (lf 105564659515436) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 29139809902597) (lf 8523817079) (lf 29139809902597) (lf 29139809902597)) (node (lf 12752191671) (lf 3522841) (lf 12752191671) (lf 12752191671)) (node (lf 12101532530700077006856) (lf 3441021) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16980353237) (lf 139650057355316) (lf 16980353237) (lf 16980353237)))) (node (node (node (lf 1812127763) (lf 8121032745) (lf 131954281152576) (lf 1812127763)) (node (lf 1417261) (lf 2072701) (lf 1417261) (lf 1417261)) (node (lf 136902151184553) (lf 3408193) (lf 136902151184553) (lf 136902151184553)) (node (lf 6107603027) (lf 92369177608216) (lf 6107603027) (lf 6107603027))) (node (node (lf 18143619768341) (lf 68727060930605) (lf 138553498501216) (lf 18143619768341)) (node (lf 35737416572945) (lf 17114710206) (lf 35737416572945) (lf 35737416572945)) (node (lf 12953559221) (lf 3424597) (lf 12953559221) (lf 12953559221)) (node (lf 2040009) (lf 102265856147496) (lf 2040009) (lf 2040009))) (node (node (lf 53330676293663) (lf 1974385) (lf 53330676293663) (lf 53330676293663)) (node (lf 1482805) (lf 3244303) (lf 1482805) (lf 1482805)) (node (lf 21475369008) (lf 3375481) (lf 21475369008) (lf 21475369008)) (node (lf 68725987057749) (lf 131952938975276) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 98967590600869) (lf 8523800631) (lf 98967590600869) (lf 98967590600869)) (node (lf 106115288719541) (lf 3424553) (lf 106115288719541) (lf 106115288719541)) (node (lf 1794253) (lf 3359103) (lf 1794253) (lf 1794253)) (node (lf 2089179) (lf 116560447045686) (lf 2089179) (lf 2089179))))) (node (node (node (node (lf 4630683653) (lf 193520556703776) (lf 139650191573046) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 206716307161192) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 106115288719513) (lf 3375413) (lf 106115288719513) (lf 106115288719513)) (node (lf 7315628109) (lf 1474612) (lf 7315628109) (lf 7315628109))) (node (node (lf 29138736029701) (lf 16712081641) (lf 131954818023496) (lf 29138736029701)) (node (lf 3288719399) (lf 208915598770268) (lf 3288719399) (lf 3288719399)) (node (lf 9150449853405299277976) (lf 3547567) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1531274456545771588) (lf 105563317338136) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 1270064574955216914) (lf 16175177901) (lf 139654620758136) (lf 1270064574955216914)) (node (lf 132504104607917) (lf 3260675) (lf 132504104607917) (lf 132504104607917)) (node (lf 12685058221) (lf 3490145) (lf 12685058221) (lf 12685058221)) (node (lf 16711852233) (lf 131952670539816) (lf 16711852233) (lf 16711852233))) (node (node (lf 123158188531864) (lf 1007735) (lf 123158188531864) (lf 123158188531864)) (node (lf 103366442524836) (lf 3277077) (lf 103366442524836) (lf 103366442524836)) (node (lf 869298094524989600) (lf 3506553) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 139103053766869) (lf 105565196386356) (lf 139103053766869) (lf 139103053766869)))) (node (node (node (lf 13758734477) (lf 7986536487) (lf 123157785346106) (lf 13758734477)) (node (lf 101166882300068) (lf 8523849851) (lf 101166882300068) (lf 101166882300068)) (node (lf 136901614297241) (lf 3506485) (lf 136901614297241) (lf 136901614297241)) (node (lf 13758931085) (lf 1638472) (lf 13758931085) (lf 13758931085))) (node (node (lf 10182836929063844724740) (lf 15638012073) (lf 123159530176596) (lf 10182836929063844724740)) (node (lf 35737416622125) (lf 139104060407996) (lf 35737416622125) (lf 35737416622125)) (node (lf 104466222637226) (lf 3244363) (lf 104466222637226) (lf 104466222637226)) (node (lf 120960574849172) (lf 131951596797976) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 990895282853200012) (lf 15906480301) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 3959857203) (lf 3416479) (lf 3959857203) (lf 3959857203)) (node (lf 106115691405495) (lf 3285391) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810651) (lf 98967589650476) (lf 1810651) (lf 1810651))) (node (node (lf 29139809902627) (lf 1007667) (lf 29139809902627) (lf 29139809902627)) (node (lf 1499191) (lf 3375385) (lf 1499191) (lf 1499191)) (node (lf 116561924391109) (lf 3375485) (lf 116561924391109) (lf 116561924391109)) (node (lf 16980386013) (lf 131953475846196) (lf 16980386013) (lf 16980386013)))) (node (node (node (lf 5436219409) (lf 7584161865) (lf 109964048269376) (lf 5436219409)) (node (lf 32438613270563) (lf 8523833451) (lf 32438613270563) (lf 32438613270563)) (node (lf 101716973658265) (lf 3473719) (lf 101716973658265) (lf 101716973658265)) (node (lf 53331750363153) (lf 2031736) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 1252017190694215698) (lf 1941613) (lf 139652204838996) (lf 1252017190694215698)) (node (lf 62125695672361) (lf 210015244730486) (lf 62125695672361) (lf 62125695672361)) (node (lf 139100906021037) (lf 3227987) (lf 139100906021037) (lf 139100906021037)) (node (lf 1745049) (lf 94569274638376) (lf 1745049) (lf 1745049))) (node (node (lf 2080595991) (lf 8523735147) (lf 2080595991) (lf 2080595991)) (node (lf 3691405347) (lf 3547567) (lf 3691405347) (lf 3691405347)) (node (lf 139650863194298) (lf 3539313) (lf 139650863194298) (lf 139650863194298)) (node (lf 68725987057755) (lf 109962706092076) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 29140078338053) (lf 991351) (lf 29140078338053) (lf 29140078338053)) (node (lf 1507511) (lf 3195163) (lf 1507511) (lf 1507511)) (node (lf 14027399365) (lf 3473789) (lf 14027399365) (lf 14027399365)) (node (lf 16980353229) (lf 102266795671606) (lf 16980353229) (lf 16980353229)))) (node (node (node (lf 1220629) (lf 7047028777) (lf 136352327729216) (lf 1220629)) (node (lf 26941055131685) (lf 68727732019293) (lf 26941055131685) (lf 26941055131685)) (node (lf 136902151184537) (lf 3440961) (lf 136902151184537) (lf 136902151184537)) (node (lf 5704933395) (lf 94568200896536) (lf 5704933395) (lf 5704933395))) (node (node (lf 1261025489527685128) (lf 68726792233005) (lf 139653010145376) (lf 1261025489527685128)) (node (lf 62126769446953) (lf 3162371) (lf 62126769446953) (lf 62126769446953)) (node (lf 139101174472885) (lf 3490133) (lf 139101174472885) (lf 139101174472885)) (node (lf 1646745) (lf 105564391079976) (lf 1646745) (lf 1646745))) (node (node (lf 35736342700049) (lf 13577312605488242360368) (lf 35736342700049) (lf 35736342700049)) (node (lf 169328347856932) (lf 3260687) (lf 169328347856932) (lf 169328347856932)) (node (lf 21475368992) (lf 3408249) (lf 21475368992) (lf 21475368992)) (node (lf 68725987057741) (lf 136350985551916) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 3691323431) (lf 974903) (lf 3691323431) (lf 3691323431)) (node (lf 101717107974313) (lf 3457321) (lf 101717107974313) (lf 101717107974313)) (node (lf 1786060) (lf 3383707) (lf 1786060) (lf 1786060)) (node (lf 17047486682) (lf 123157516910646) (lf 17047486682) (lf 17047486682))))))
set_option maxRecDepth 524288 in
private def p1184660 : Prog := (q (q (ReplayFast.packedGroup 6 0x3e60c4831502ea0d0c07c81530416089c2008165821203da0a9c15306b6124420041538922107207cc3150686123c07c80ad016e0f541e983d1019e04241aa8165060e054c1be819a81f3102c03983d507a60f44067810906aa0c1c1be80f902a6066e0cd83e08817124c115802b09f2102c20982fb05b2039227cc0cf06aa0c3416984130932105a249c4f9016e01cc15f830d05a6104c0de849289f30f541ad83d08927105c1fd835b82120a321a1c4f9068602d42478492868700ac1ad80610686104424a840e89f302fc015835b00c213e420781c908160034111848f07a601cc15f82f5011913e605f834380560d0a1adc4f9091e0d6a27cc15b08dd13de23780610186057a24bc14d056112361be82b886b70f4c039848c86870db4237417582ea126c24883ee8417089c20e4175831205d4105849907cd082e0ba820b06860f8a0bac17506290d4605f815c82eb02fc156814b02ba05d40dc83ec82eb05d40de83e885e302fc030817502c1066e14d819a82eb0c8c1a3831f06520bc40ba4315874a0e8c18a835b074e06e40de83ad075204241468213092e0e7c11383af016e06541a883b502a6096415e43518536094c12f835106fa066a27ac491075d13460ea81db06690d6e06782a9049a0d6a18ac3a30742082e081828d04160aa20cdc27b04a60ad20c4c315073105de1138265041a06240bb819a81c700ac071830d05a600341b54263844e098a1b1c2d9096d0c5618a836309321022209c00d044602321b1c31506c6104c24c80d5083213441aa44cb833e06a2209c49909360f9a1b1c499074d0c5618a80cd06c610d41d984130056134423744b5816a0db616c831d02b90d8e066848f06b613441aa847307b10d6e1cf8353063a0b6423943558056038218ac399091e0c5424d83e4862b0354156814b079e069618a835282eb01840068223032a12f40ba81a504110d4e05a815c869f003425a4349837210f21a1c0c907f1098605b826086730a6c15b433784fa03c20d7c37d0995034606880d30585063e0c781ae866703340794327819a03c20bdc34302f5000e1a7800283430d6c0d042eb86b60baa160c36d05810b961b682e486070c9c181432986c60ca2195c34906550b761aa835283430cdc0d042c7867206820bdc33302f5004e16e801280070b1c00144a781aa129a279c4c7054913c617682df85be004a1b0c28506c20d8c1ba84ef83ba0a92276c02b08dd0b06160800286ff01fc0444373819e0cc218cc37f06310b3e06682cf01c109ce1bf827286770df41ae431186d20d7c193837306220cec244c48901c113ae0b484e9848e0832097c151025d0c4e066828506260d72273c28f05490b7e1a782de89cb0334235444f86ba0dfc22744e381c60bd404344e185ea038a26fc28f0735137613c80cd0985136e1c18225071d136608380f582a603d226bc36106be0d8c1b983750676135615284d384da069a268c30706270dfc189846a899f09ac134848a86e30a3c13a83710549133613882690661132e14782b6880f09fc203448b81c20d661ac81a8866b0cd40bd42f3805601041798349061e03821b8c48b06e113260ee81a8898f09b40d444c581c6122613881a885ff0afc17ac48905fd0bc61b182f085af0b5c17a42db85b6004a261c2e3050d0c5618f831508d50d961b282fe85a70b4c17f445f88be0a2217ec36305f9130603d80ec88bb02340b0845d05f912fe0ca8208865f0cbc0bd44bd801a010222dc02b03550cc622d8284859305ec164833089770d2417944b988ba0bc225bc0cf08e512d6111819502e511ae13f807f01e10dae03f821f01110c16030846b05450b8e18280de857f00ac0724031800600c415f836b05c512ce13a8284896301640af44af80da037a256c46506dd0aee14782a285730aec13382b889570a6c09544a984d609bc15b433d86c60cf2253c27d01e5129613782a48947052c074430984861072167c2cf0611128609c82ac893f07bc156449d83de126e0a582ac8933051415642cf859e0d7c13c8284892f050c1564495848607960f282a889270f74248c2430551123e12682a8891b03940adc15b06110d96169836489170b3c1af828489130b4c18642d1863e0b441b08284890f0924155445f88be058217bc2e906da0bda09dc24d0555030e16c831c811f046c061808e81cf04ec0734485849a0ac2064c13f05590256064809485df0c4c1bf82ee865b004c0bd82db06da0cb2241c1f50559120612182aa88ff089c146446b88d6058a23ec323068f0d241a3434586e20dcc1a2437d86fe0df223dc36306c10c561b1831488f3092c0bf447785ae0c421acc2d5061d09ce1ac827288eb00d407642e1826603b2166c013059a0b82239c07301bd11c600f80e8867f01840af42d585aa0cfa237c0cf01c1028e04d80a288db01840af82a508d70c74234c37306e1119e081828c86970dfc1a5446586fe0c4a231c233051911860af845f86c211761b1831e858b000c00982c106da0b6a0adc2cf063a056a161c003058a0b0a22dc35f059e0c240704459819e037a22bc0cd01bd1156056809088a70334070432585ae0c92228c373067507960f281ed02fd0c2e168830a8597000c16682ca889f0c4c079430586be0b661b983088183004c06082d906d60c12226c1eb03ee05fa225c0bb02b9) (q (ReplayFast.packedGroup 6 0x103201cc061004e0a34135847f045606d401c83c70862109c00682f2807308041358039053a050c02382f102c5050e1e08423017e05d2023c3c300c200ac13580e1061e0d1c1034027804e04340a18269005609ac1aa830f05aa011c26481b90471011e013810d008e09ac0a182690056122c0e980890885050e0da8027021a1072046c1eb02fd009e01381b5008e09a4135841d0056122c0dc81d30112110c0ee8238811307f421e4027821206d4134826b004e0efc1e1802b06aa122c0dc830b03a60f1418f840b07960ab4248814d078e0edc05d8142804f04240da826904d6056c0138419060a00ac1aa848b03720c3c0e9841b05aa12442648420804f0a2c0da826904d605c4015835509160c3c16a845b02d2009c0ee81bd037200ec06e84c5084a087c00681c907b6091c274806d011a0224056819304c9009e135817106aa0c3c25d826900560a040dc81bd0642009c1578499087105c614581b5086206e40de842f0846003410f81c907b2091c0b880ad04ca064c044806d02ed022610f826b01be0c3c186832b05a605cc107808882e3087c00680610286117418f806d05fa0ca4274808b02d205c20e4c073016a02320adc109036a09a413581c902b61064015848b0372077420d415b8212072414e825d036a06e40ad41c9836a09a413582ff083210840158355091606e40de8219061e0c340e9841b05ee0cac16982a9069e0034126820f0392022a17fc1b5085606f40dc80bf04d60d54185831f028610941a6807305fd10ae0b181b9085d0c86134826b08561264213416380c202fc0b180730641110e13f8404887b11e4154441d84fe0ff21b6c4a108410d461b68354869b06d4134826b064200ac178848b03a606e421e848f07b50c8621a83d9063b053409d4305883a09fc084840085ef105c084827f07f505c61078170847309fc1ff4039807208e20adc15b078a08e61e5840b0785056e1358039085e10e41a48354807300ec06e826704d6018401c84c5017e0c140a1816304720c7416c84690642038201cc443086a02fc01c404784f60e6a01cc15b06a9007600e804705ee00e21a4c30b063e0d42157c3490889023613582af011905d61a6814282c709ac0ba816289df06d421a42c584be0582034c0690589120e0a584828643061c010806e84bf0c8412f44d580460b6a170c03505c10b3603182cc814b00d40524337819a0cda262c43107de0ebc2058438894b043c07b4365804a0b02155c3c5017e10e20c8c1910555024616c8469094a038203dc07b06c9013e114809080930124027413188a2131203ec07d041901d6024813080df01d403782c2897312a423544ad84fa0cca0f3c1e70551095608c840c81c70334071413f810a04fa059c0b304a9126e019838085eb018c0094087843202fc04342af85ea037a051c2950935003e00780a283ef07dc1574197832e018c10441e388a211a426a40eb803e03aa052c13d03c501ae13e82b68083018c095806b014a0b12013c0610979002e013800b0081126e06a846b095a0a9224cc49103a6122a249c27506130c242594365828e11d2143c08706ca0a1a10ec277043a0a0a11dc29104760a8a23ec06108db07741024023804600a4160446183ae0a9a22fc31d08d213ba0c3c2a50546061c0eb832e8827039406f802701a1103e086840d845a0a32205c1dd06b300ac1ac837b06ea11dc19e848886b300ac25282a506aa09b41ac42558432095412f434584720a44151403f82be12e401f4343868a0a9217fc2ff06850a8615083450405081e0ca82068187030c19f43a5852e0a641964363840e11f40b040c3818603820c8c19105590d360618354868702fc209434180ba057a190c2dd0641040608080f6835b035c06c82c082a706b40a9816b06590cee0ee846c86130cec15b405580aa0812029c05302bd06860d0827280a7014c0964241864a0d4a073c07b01cd088603782c082f709040bd834c833b03b403d83d081f303e409f83bd033a0f2c10a8491078d079623084b2833b0f0c1ce83cb05120da423b84ed09360ee20c4c2750671050e0308160827f0e6407c813f081a050c110818882870ab4144836908ee052c1f584b7029a0f6209fc0f902860e94156813f044213d209fc28906d20c9423b82a9049a0e7c25b83a1027e0d4c1d3414381f20c240a184910821050e110828906d211dc156814b07ca050c15f840900e606741e9840f049a0792184c341055a126c15483630686051418443438552093427682d9063a0d4c1a1436384860fba1a1c24307b90d061a1834086b70d4c1e7434384ea0884144835d06fa0ce21a0c22105120da423b849b055a13b41a183f509da0d021a1c22105120da423b819d028a13b41f3434183f60fb20e4c0b7017e0f520a1c143057e01cc1e941838306072218ac0a9056907560ea8204860f09d4105c28506d20c9419f41e381fa03a20c1c1a9030606aa0e4c2c90682078a0cec061044202fc22f419b80b6057a058c0b102b903e607c83bd07960f240ce82ad02960f0c1ce819b0771067624c83be8337066c01584f6833706e41e240f9873203e41cb4153833a07540d440f981f2126c0a984990831054e20683ab02a60626248843082eb030c06f415387d602fc24783d900e6054c2098423039210bc030816306c60c720a9c36305f5) (ReplayFast.packedGroup 6 0xdf415b401380c6058400b820880030e441c6831d00a600040df83970076006c00981d3055a052c09c80b507c9004e259835d06fa11941b3834706be114402a8037006203c413880d701b2069c0d48007002500de1b3834706d20c94031819702c202e41eb4031806206a4136812b056a0bb405582de8063006401b82e905da0b9416f802f0156001c04f401b89660d741be8465095203ca009c2cb00060bb401b805500d60a5c2684001863a014c066803b000210cc1ec84b306620d741b4846508ee12b422b801900e201dc018400180a6000400d8013083e0a141ae8465019a0ccc20f828506ce0d1c1b4847706ba0df401d833101be00b4012807100060bb401b833900aa02cc2044013837e017421480130965017601d80b100ba11042258195042e02ec129825e80bb033425981e506620d7402e8063004a11942568337006e020c27840b184520e5c259821b06d21374192806d08aa057200dc05307aa0f7c259801b07a604e41ae846506ce0d1c1af845106fa02c2009c369064a0d041ae837d02ba02bc05c801305b604fc0ed83a5056d04fe1b48477062200b41b2813b81a201c406f4133851e124a095c19f006d037601284ca8167074c0ee836c81630adc25482b904da0a5c14c80f1055a02ac0e98203040a069c0c080b10669014e029838881630174166409f89a60ad2000c1b707260704000404384820dea000c09f07860f2409f809f07920f0c0218001006605ac0744001813e0efc0df83c909660ee4000801b0779000609c805307760d7423283b906660c9c01d83c107860efc15681d30102020c000409f8162107c20c8043013e00cc05980e88163010c04f80b1006610cc09980e881630e4401984a30161027e029809f07f20f9c189841e80030d9c1a380008147000c173802e813f014c04f80a302d210ca051c053013e04ac05180dd07e104ae029809f0286028c0954001832e015416d801302760bac0008036813f100c1fe815b080a027c0a140438382010c02983ff078a05a421d40438382010a059c14b016505ae0a5813f82b60f2a099c1330296051c1c5844507be0a6c22f835282770d7c228835d08ca0b040d6819f01e600640d440b58536124a021c053008606fc1fd83c10852028e09f84b28087010c1c68053024a0e0c10f80b5051210cc201813b0266052c1c5844503ba028a05ac369064a057409f80b5033a051c1e84169850a04fe1ae837d08ca12e209dc4c101da01b41cb8389070a01fc0b5401b86d211dc237801b08b102ce0ad842080370014067829b06ba0da418c8325025a057c00d815c80a702cc0808052825704fc222409185b21144244405380a601f60e0839680a70e4c03e805307ea0fcc0db815b07d5014e03e8053079a0f2c0ad812a80a706dc1c881bf09b601f4142835f02761124216836103ba024413782910526135c0128053098504ee03e80b182b60e6203ec07d050a0da423b80b1063a0f52058c3bf07ce12dc2048139055a07ac0ff407d87260e0c0df813b037e136c144836908ee0c940db838702d20e440b9815f004a02c41a0807c82e70e1c22c838a8277136c1448369064a04e41a9813b070904de09b848482d702d4143412b836e0f0a04fc28506d211dc0a68139013e0fd41e683e1096e105204fc28506d20c9404f835b0771027e142836908ee0c941ae831902d60ef41db80cf05361164095809f02b905ae1428369064a0d741be833906a60f4a0b4c38706e60e2a0b1c05d0409056e147836081bb04fc222814d02720f7c1c5807301b904fe14781dd054a06bc1b740dd896a116203ec06f05e9010601383b905e20fba013c277004d006e00d804080a701bc0b5832e804f009c03e83b100a609ec13f844709b2100a03ec0530382009c03e810901ea056a05ec27b0891014e05e805304fe100a05ec0530382009c03ec27f0745014e013807d0762014c059c10b01ed014e03e841f004e0ec40b180dd027e111401383b10792099c05982a506de0dec18c832508ee06dc219817300a605541c5405384ce09ac058805305b602f40ae413f879204fc039831d07bd04fe09f8441089a124209fc26b0692037a06ec1bb087502ce0ee81b7086501f620781b9004e01f40e083a680fb070403e802704d2099c135839d075a0ecc05983af044e06d41d581dd054a0dec1ba8477067a037c23981a700da13ac1cf40b3804e099c0da81bd07560ea40ee8195027e0a9402e806306f60ddc23b82dd02e602cc16d407d8382009c1ce81b5075605d41d7849103a6089c1218027073a0374134826b090205341cf8473061e0b540d3816900f905d6013826b069211cc18e839e82e709ac07080df000a0094110404180ba01020b8c27b080d058e0b1827b088d058e013815b838209ec1da405784a207da00ec057003905560aa80fa827f099c1a184be807307b401c402784ee009a023c1f10073092c1544027872e09ec0138039027e011c0dc841b04fe03d41ff413f827e00e401381b502c605c407a844302b610720b8c42102b610620b1c27b089210dc0adc02b03ba133a09fc027081a04fc0a28142827f0a7401c803b04d60efc0da81bd0832105c01584cf001a074c17982ad00b204e409f4143855a06440e7817e8073009c01c81b5081a11fc0dc826b085e0aac1a84047837210fa01cc039004e))) (q (q (ReplayFast.packedGroup 6 0xe541c48397051a02fc115838f010612941c0404388fe0e5a020c1cb0702004c1c6810901e900fe1c480fd01ed00b60ab80fa804b00041cc8295071200941c38027005a0e4401f838d00260e0405e84a507360e5c1b08042807f0e2401f8381020e03da01fc02d072200040128387019e0e240148165072d00b60008025070e033c0138295025206dc0d881b3036a0e041c9838f072e01dc0258285017601b41b4835f06ce007c23b8469068e016c15182a5070a08dc0e980a9071a05040268059040e0e54063809b014100961c4810101ee0e0407e838d002601ac1c8400187120e2c0aa839b01f6053c1c6801704ea000404983988003055407d814f071a00041c08013072206c403381ff02fa073c09b8011009100060aa839b01f6053c1c6801704ea00040e2803f0721008e0128022801300b4020800901c9008e043802280ab009c02a405b80b601ea060c23d04c102d60c780a4807f004c01f40b386d20c941ae8465004e00161a080048043008405a40238476008c00a832e80970744025405f843e017a058c22709d102be228846909e5029609e803500a101ee11d818680ef009c171828480d703dc0818397014a01ec034838d00d60e1202dc05b00ee104a054c0270415029e1cb809f836a004c1c84047808e090c0f3817e81070184041405b81a2016a04ec23b05460a9c13781df065e016e0708021010d004e02d8013073502260dc839680b7016c2268088812f057c18f847b012309dc1424083832a0d8a02ec1f902fd016e1cc805d0372016a035c06b06a5016e02d839880d70c7c23d821c80b70e5c02d804280d303dc07f838280bb0e4c030815f06460d1c23e405b80c20cec0af826705a1010e0fd8392805300ac05d402383c208fc153401b88d2005415282a703c60a440c282c8802b0a4c02e401380260e6400b8275050a0da4192815f00b6057400a835d06fa0d7c234828f06e20aec15a81d903c202a411a832c8027005c13a828506be11441b48477064a0d741be831900260804058809d0036008c14d84ed033605740af82b5008600540548083012e1352011c4950821006e00b8275050a0da4192809d01220574058801306ba0df4042815f002a016c100809f00d202bc1af84510632119400d8083007a00a400f80230166025c1fb814b00d5025e06d8097095501a60a5848707a60a6c034409f84ea0a141ae837d06be114423284110296020c00f803d00d6129c200409d802e09d403180128123005c13a828506d20c9400981a301220a7401d80a702bd024600b8275050a0da423b80130162027c048849507de0f741e38073057d024604f801704ea0a141af801301620274021802b0122074c09b409f802e09d404f80128087010c1f7403f81620e5401f80bd87320a3c2498016807f125401f408782760b0a021c087079d010626681aa807f005c13a82b302b2000400983aa802f0e5c0de8016803b007c2294017872e06d400e8159007e03a413e80430372005a01fc255003b007406181b5078500760da80bd01a600ec0ac80c101d604641c58041037211fc09180ef02560a6c006804304d6009c1f68061067e00fc18d832306320d1c09681d50039010608c8159037204ac0588043008210e2060c0bd056603e4113848108ce04d40a4838b02e2010c1fe80c107b103e606980bd093a03e40988431085e02fc111819500c2094c162413181620e52095c3eb004e005a08cc3e90846009c02140f9884602c421340178566005c1f540ed829603b2075c27b00860acc0ac83eb00c6005a074c2b302b203a401381b9002d03a61f183eb021a02c423183ee817b0e5c07482b3017a010c27740e9836a06e40698391051e0cec1c940878492021a069c2b302b209ec1c0800103960e5a060c0d50349020e04180c0818709ec02140b184f6010c0588396818309d415b4083851e020a05dc0270661015e0a68056809304e402440b9804e0c9a019c033070d009601280b581a60382059c1ad01e502c61298215050612341ae4083852e0a64136808281270a3c184407980f2024a00dc05b003502ae0668354814f01640f780f8813f04d424f408783de125a031c1ef0941017e006808a80bb076415240438372004a018c0790705006e02f82da80270e4c15981590346010c0ee828f056605640d18031002e018c0438001013e006c08c82a506de0dec1ba8379037a0df4192833d068e0ea415a801302ba0d04054825700f203ac0a9404380c60e6200dc001073a018c00b8031010e000400b83b303ba010c02e801b0745010e1d9814709ce010c1cf405d89360172043c00107e60a3c19d83a0806300040318031010e027e147833a810f0c1c22240838306131a031c0630296050a038c347040901ae07f80e880d30c540604063802e0e1a02ec10301d1005e00b838c80ab03440d040178722005c1c9404983d6012200bc05500c200ac0af80c3063609bc00b405580020e02029c2d9026100c61d8815b076500160028333003200c2000c001073500de03f8086806305740af8327002a029c0344001872606dc0188001006e07042194037826610d200dc1dd09ce0de41a3816306ea0cf4147836f06fa0ad41bd832508ca057400980a900360b6c13881ad0992001c0d34031838200041cc815b072d00060e08000803703c401880f2802f) (ReplayFast.packedGroup 6 0xe3c006800502de0e440158009001e0e62004c003037a0e3c1c88009072600040ee801b00da01cc00c838480370dac02982fa80330e44004839303ba001400181bd02de0e3c10680b1046e0e540bf819503fa137c150400f800606f41c7800101c601b403980410419000e0018396800b0014004c00301110016002818b031a000c1cb8009071e08ac0bc400980060e5c0048005001e0e4c0ca8015000a000c1cb80010496093c1cc838503ba0d641c382550706087c05b80c106ae01fc181805e801f09141ca400580060e5c0028383001e0e340038381045a005e001839702420a32005c00300160e5a007c003072e00141c1800b823a1032002c0050015001e0098016800b00540018397000a06f41c740058002001c002825900320e2c06a846b000201fc0028395062e0b4c02f80ad016e0e140a0800e8033054415e400782fa000c1cb81b903fd00160028213000e0e0c10f8019071d0016002801780220e42002c00300360e6c00b838d04b6007c1c380050056005600a8380800b00141c1800100fe000c1cb801d04c5007e001839700360e6c00b838d022a11fa00dc003072e002c00d811f08fd006e0fd800b00360e3c00383830002000c1cb807f070206d41c8847f022a0e1c066802b003a05dc03684e10051007600080cd015a031c1c2807309c5006e0018397046200660cc816d02f1002e1c68003072e002c00ac00300f9004600181b5072d002e04f8380801306d41c8400780060e5c002838d014e0e04090847e800b000c1cb8233023a0252001c003000a02441ae837d0312000c1c5806302660e62002c1fb0735000e005839100060014010839300220e640ee800104f20a141af845101ba11a41b48477019a00241b084d7002a0a9c06f8023052206140368385065e023c0378382800b000413c8393050a0d7c228835d08ca00441cc800b07220774001803b000a0074079801f0032001c00d401f872600441cc800104f2002c1c8828503ba135a00dc0af073100661cc81dd015e0e6401d8019005e006c173401d800209c406b80d90352069c00380a2800b000413c838d050a0da423b832506ba119400240118006000413c828506d211dc008801f08a600ca008c00104f200741c6828506d20c94258800101de0a040018045002200940768124804b000c022800104f20e4c1c6828506d211dc192835d08ca045c1c38005819a02ec00280de8023000c022800104f20a041428369060611dc0368011022e115c1c34011871a00040778383024a052c0128191002202340284025829601b40008487006e0e5200ec003000209e4010828506ba007408d838308ca1394000401d8006000413c8021050a0da423b8065003a0112010c065070e00cc0898044801706dc001c001000603541c58025073609e41c0828506d211dc1c9802103660e44009800b071a04bc0a8807504de000413c817f0132015c1b083988043000400180d5071603341c3827907020a141b4830305020e3c01081cc804b0004001826f04f20c22010c02705c1000e000827907020a141b4847700060e440108355070d00861c9800104f20a140018391004a0d9c1a3802108da0e62010c3930702000413c828500060e44009838d004a0d9c1a3820503a60322005c013071a000409e80ab070d000e012800104f20e041428367068e0d7c234836905ae11dc1c981b3071e00c41c3800b006a000c05d80df005a0e6401e8039053e016c1c28141004100b60008145004302cc1c6400383660e3c012800104f20a141b383470726000c010820704860e52010c00104f20a141b38347072600b41584003806a00941c081b3071e000413c828506d20b5c01883870016068c1b3834706be11a423b835d07260e640108077007200f40ef81d7053e016c001834500aa0cba01ec00104f20a1403883668007000413c828506d211dc01081a306ba0d2c0ef81d7053e05ec11a827304360b1c1088081000500e6010846105460a9c103809d0522077c1ca8385065e01bc1c180c5009d00d60008279050a0da4018838708ee12ba018c031071a009404b4031827a11d4000827907020a140d9838f06d20c0c013c02700da00040148030805b074c1024029801a0dfa013c225006100961c0839305020164030838d004a0e1c09e8027039a00d4014802d03d202942608010805b0a0402c8381072601841c681cd02fe00a601a81f30169009e0128387070200041c98061071a09e4142835d08ca009c1c1846b0001009e088822f00f100961c08027007a0092013c00104f2113c1424025859e0006000802d007e0e1c0128389005200e41cb80f7020a0e0c0a281f5004e0a141b48477096e12141c24039805a05941c44029800200b401f8387019e0e241c880f7020e04241c08029072d00b60008129071200e4159802c80730e2401c80f6808309341c2403980820e4c012839b00720172020c041004a0e34000838900860e4400983810202042c1c38383004e0a141b48477096e0c741c2404380820e341c48043070601a4085838701520e02021c085036e010414080250906049a020c02507360e341c483970082043c086838100860e4c1c0801307220e0c02381c7072a0e3c05f80828087004c0244041872e0e240218393008201260e1839080870e3402183970712103c1c140438086)) (q (ReplayFast.packedGroup 2 0x1fc10f8009070e038c0398385028200ac00080cd001a004c1c6800f015a022c17c84650171003e0b38059097a0bbc07840098706000c00281bd071e003410f800100fe11fc1ca839100260e340738385019602dc0458301097604f40b3805908e212f2002c0030722004c1c68115070e0e0c1458003037a) (ReplayFast.packedGroup 1 0x8003045a00040058001071a005c00383808003004400a83910706000c0008013071a00140de838f04fe))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1184660 : (runProg 5 (evenMask 217) (s1184660,get4 s1184660 0) p1184660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h31 h43 h44 h50 h58 h64 h66 h73 h107 h113 h114 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u3 := (R u67 Z88 67)
  have u68 := (R u71 (R u67 (R u65 Z115 65) 67) 71)
  have u75 := (R u71 (R u67 (R u65 Z125 65) 67) 71)
  have u83 := (R u71 (R u67 (R u65 Z126 65) 67) 71)
  have u99 := (R u71 (R u67 (R u65 Z127 65) 67) 71)
  have u72 := (R u71 (R u67 Z319 67) 71)
  have u79 := (R u71 (R u67 Z327 67) 71)
  have u87 := (R u71 (R u67 Z328 67) 71)
  have u108 := (R (R u107 (R (R (R Z2220 u75 75) u99 99) u105 105) 107) u123 123)
  have u111 := (R (R u107 (R (R (R Z2222 u75 75) u99 99) u105 105) 107) u123 123)
  have u47 := (R u111 Z2382 111)
  have u78 := (R u67 (R Z3898 u14 14) 67)
  have u33 := (R u67 Z3913 67)
  have u39 := (R u67 Z3919 67)
  have u103 := (R u67 Z3920 67)
  have u51 := (R (R u67 Z3930 67) u115 115)
  have good : Claims4 f s1184660 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2435,Z4046,(R u1 Z5 1)⟩,⟨(R u51 Z932 51),Z3052,(R u51 Z932 51),(R u51 Z932 51)⟩,⟨Z1423,Z3514,Z1423,Z1423⟩,⟨(R u37 Z1906 37),(R u67 Z3896 67),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z443,Z2665,Z4077,Z443⟩,⟨Z1124,(R (R Z3179 u58 58) u64 64),Z1124,Z1124⟩,⟨Z1440,Z3617,Z1440,Z1440⟩,⟨(R (R Z2086 u33 33) u43 43),Z3942,(R (R Z2086 u33 33) u43 43),(R (R Z2086 u33 33) u43 43)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z2776 u50 50),Z4162,(R (R Z572 u28 28) u44 44)⟩,⟨Z1205,Z3319,Z1205,Z1205⟩,⟨(R u78 Z1540 78),Z3746,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u108 (R u107 Z2259 107) 108),Z3987,(R u108 (R u107 Z2259 107) 108),(R u108 (R u107 Z2259 107) 108)⟩⟩,⟨⟨Z777,(R Z2885 u64 64),Z777,Z777⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3390,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z3860,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2346,Z4016,Z2346,Z2346⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z2461 u44 44) u64 64),Z4050,(R u1 Z45 1)⟩,⟨(R Z994 u28 28),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1427,Z3564,Z1427,Z1427⟩,⟨(R u101 Z1932 101),(R u67 Z3906 67),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z455,(R u114 Z2686 114),Z4111,Z455⟩,⟨(R u7 Z1139 7),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1447,Z3654,Z1447,Z1447⟩,⟨(R (R Z2140 u44 44) u58 58),Z3948,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩,⟨⟨(R u78 Z635 78),Z2794,Z4167,(R u78 Z635 78)⟩,⟨Z1226,Z3324,Z1226,Z1226⟩,⟨Z1544,Z3763,Z1544,Z1544⟩,⟨(R u108 Z2266 108),Z3996,(R u108 Z2266 108),(R u108 Z2266 108)⟩⟩,⟨⟨(R u1 Z814 1),(R u57 Z2921 57),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1337 u89 89) u122 122),Z3424,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z1712,Z3864,Z1712,Z1712⟩,⟨(R u78 Z2362 78),Z4022,(R u78 Z2362 78),(R u78 Z2362 78)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R u51 (R Z2616 u49 49) 51),Z4061,(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R (R Z1019 u68 68) u83 83),(R u57 Z3110 57),(R (R Z1019 u68 68) u83 83),(R (R Z1019 u68 68) u83 83)⟩,⟨Z1431,Z3570,Z1431,Z1431⟩,⟨(R u101 Z1939 101),(R u67 Z3922 67),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R Z462 u14 14),Z2690,Z4136,(R Z462 u14 14)⟩,⟨Z1187,(R (R Z3209 u122 122) u125 125),Z1187,Z1187⟩,⟨(R (R Z1496 u89 89) u125 125),Z3666,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u108 (R u107 Z2250 107) 108),Z3957,(R u108 (R u107 Z2250 107) 108),(R u108 (R u107 Z2250 107) 108)⟩⟩,⟨⟨(R u78 Z704 78),Z2799,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u57 Z1244 57),Z3333,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1583,Z3826,Z1583,Z1583⟩,⟨(R u111 (R u101 Z2317 101) 111),Z4000,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩⟩,⟨⟨Z869,(R u57 Z2928 57),Z869,Z869⟩,⟨(R (R Z1363 u28 28) u31 31),Z3434,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z1842 u44 44),Z3874,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2372,Z4031,Z2372,Z2372⟩⟩⟩,⟨⟨⟨(R u1 Z389 1),(R u51 Z2654 51),Z4070,(R u1 Z389 1)⟩,⟨(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117),(R u57 Z3117 57),(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117),(R (R (R (R Z1072 u69 69) u81 81) u87 87) u117 117)⟩,⟨Z1435,Z3589,Z1435,Z1435⟩,⟨Z2049,(R u67 Z3936 67),Z2049,Z2049⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z2755,Z4149,(R (R Z519 u3 3) u43 43)⟩,⟨Z1196,(R (R (R Z3235 u31 31) u47 47) u64 64),Z1196,Z1196⟩,⟨(R u78 Z1536 78),Z3703,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u108 (R u107 Z2255 107) 108),Z3981,(R u108 (R u107 Z2255 107) 108),(R u108 (R u107 Z2255 107) 108)⟩⟩,⟨⟨Z758,(R (R (R (R Z2855 u87 87) u103 103) u115 115) u117 117),Z758,Z758⟩,⟨(R u57 Z1251 57),Z3382,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1606,Z3833,Z1606,Z1606⟩,⟨Z2335,Z4008,Z2335,Z2335⟩⟩,⟨⟨(R u114 Z905 114),(R u57 Z3003 57),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R (R (R Z1392 u75 75) u83 83) u123 123),Z3508,(R (R (R Z1392 u75 75) u83 83) u123 123),(R (R (R Z1392 u75 75) u83 83) u123 123)⟩,⟨(R (R Z1867 u68 68) u99 99),Z3878,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u111 Z2411 111),Z4035,(R u111 Z2411 111),(R u111 Z2411 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R Z2456 u44 44) u47 47) u64 64),Z4047,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u51 Z935 51),(R (R (R Z3074 u28 28) u58 58) u64 64),(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z1424,Z3515,Z1424,Z1424⟩,⟨(R u37 Z1910 37),(R u67 Z3900 67),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z444,Z2666,Z4105,Z444⟩,⟨Z1126,(R (R (R Z3180 u30 30) u58 58) u64 64),Z1126,Z1126⟩,⟨Z1441,Z3618,Z1441,Z1441⟩,⟨Z2117,Z3943,Z2117,Z2117⟩⟩,⟨⟨(R u108 Z588 108),(R u114 Z2790 114),Z4163,(R u108 Z588 108)⟩,⟨Z1219,Z3321,Z1219,Z1219⟩,⟨Z1541,Z3756,Z1541,Z1541⟩,⟨(R u108 Z2261 108),Z3990,(R u108 Z2261 108),(R u108 Z2261 108)⟩⟩,⟨⟨Z778,(R Z2907 u128 128),Z778,Z778⟩,⟨(R (R Z1312 u28 28) u58 58),Z3412,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3861,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2353 u14 14),Z4017,(R Z2353 u14 14),(R Z2353 u14 14)⟩⟩⟩,⟨⟨⟨Z156,(R u114 (R u113 Z2568 113) 114),Z4053,Z156⟩,⟨(R Z995 u28 28),(R u108 Z3098 108),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1428,Z3566,Z1428,Z1428⟩,⟨(R u101 Z1934 101),(R u67 Z3908 67),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z456,(R u114 Z2687 114),Z4112,Z456⟩,⟨(R u7 Z1148 7),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1469 u30 30) u31 31),Z3658,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R (R Z2141 u44 44) u58 58),Z3951,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u114 Z2796 114),(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨(R (R Z1231 u72 72) u87 87),Z3327,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R u78 Z1545 78),Z3784,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u108 Z2268 108),Z3997,(R u108 Z2268 108),(R u108 Z2268 108)⟩⟩,⟨⟨(R u1 Z817 1),(R u57 Z2922 57),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1338 u89 89) u122 122),Z3425,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z1723,Z3866,Z1723,Z1723⟩,⟨(R u78 Z2365 78),Z4025,(R u78 Z2365 78),(R u78 Z2365 78)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2647,Z4063,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R Z1020 u68 68) u83 83),(R u57 Z3111 57),(R (R Z1020 u68 68) u83 83),(R (R Z1020 u68 68) u83 83)⟩,⟨Z1432,Z3572,Z1432,Z1432⟩,⟨Z2011,(R u67 Z3926 67),Z2011,Z2011⟩⟩,⟨⟨(R u78 Z478 78),Z2691,Z4137,(R u78 Z478 78)⟩,⟨Z1189,Z3211,Z1189,Z1189⟩,⟨(R u78 Z1532 78),Z3668,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u108 (R u107 Z2251 107) 108),Z3958,(R u108 (R u107 Z2251 107) 108),(R u108 (R u107 Z2251 107) 108)⟩⟩,⟨⟨(R u7 Z707 7),(R u51 Z2811 51),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u57 Z1245 57),Z3335,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1586,Z3829,Z1586,Z1586⟩,⟨Z2329,Z4001,Z2329,Z2329⟩⟩,⟨⟨Z875,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z875,Z875⟩,⟨(R (R Z1364 u28 28) u31 31),Z3437,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z1843 u44 44),Z3875,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u78 Z2373 78),Z4032,(R u78 Z2373 78),(R u78 Z2373 78)⟩⟩⟩,⟨⟨⟨(R u1 Z392 1),(R u51 Z2655 51),Z4072,(R u1 Z392 1)⟩,⟨(R (R (R (R Z1075 u69 69) u81 81) u87 87) u117 117),(R u57 Z3118 57),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u117 117),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u117 117)⟩,⟨Z1437,Z3614,Z1437,Z1437⟩,⟨(R (R Z2059 u72 72) u103 103),(R u67 Z3938 67),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩⟩,⟨⟨Z546,Z2762,Z4150,Z546⟩,⟨Z1197,(R (R (R Z3236 u31 31) u47 47) u64 64),Z1197,Z1197⟩,⟨Z1537,Z3708,Z1537,Z1537⟩,⟨(R u108 (R u107 Z2256 107) 108),Z3982,(R u108 (R u107 Z2256 107) 108),(R u108 (R u107 Z2256 107) 108)⟩⟩,⟨⟨Z764,(R (R (R (R Z2858 u87 87) u103 103) u115 115) u117 117),Z764,Z764⟩,⟨(R u57 Z1253 57),Z3384,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z3854,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨Z2340,Z4010,Z2340,Z2340⟩⟩,⟨⟨(R u114 Z908 114),(R u57 (R u51 Z3010 51) 57),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R (R (R Z1393 u75 75) u83 83) u89 89) u123 123),Z3509,(R (R (R (R Z1393 u75 75) u83 83) u89 89) u123 123),(R (R (R (R Z1393 u75 75) u83 83) u89 89) u123 123)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3879,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,⟨(R u111 (R u107 Z2414 107) 111),Z4038,(R u111 (R u107 Z2414 107) 111),(R u111 (R u107 Z2414 107) 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z2458 u44 44) u47 47) u64 64),Z4048,(R u1 Z43 1)⟩,⟨Z970,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z970,Z970⟩,⟨Z1425,Z3545,Z1425,Z1425⟩,⟨(R u37 Z1911 37),(R u67 Z3902 67),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z450,Z2667,Z4107,Z450⟩,⟨(R u7 Z1132 7),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1442,Z3619,Z1442,Z1442⟩,⟨Z2135,Z3944,Z2135,Z2135⟩⟩,⟨⟨(R (R Z593 u68 68) u75 75),(R u114 Z2791 114),Z4165,(R (R Z593 u68 68) u75 75)⟩,⟨Z1221,Z3322,Z1221,Z1221⟩,⟨(R u78 Z1542 78),Z3759,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u108 Z2262 108),Z3992,(R u108 Z2262 108),(R u108 Z2262 108)⟩⟩,⟨⟨(R u78 Z796 78),(R Z2911 u128 128),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3413,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z1657 u128 128),Z3862,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2358,Z4018,Z2358,Z2358⟩⟩⟩,⟨⟨⟨Z161,(R (R u114 Z2593 114) u122 122),Z4056,Z161⟩,⟨(R Z996 u28 28),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1429,Z3568,Z1429,Z1429⟩,⟨(R u101 Z1937 101),(R u67 Z3910 67),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z460,(R u114 Z2688 114),Z4113,Z460⟩,⟨Z1182,(R (R (R Z3207 u122 122) u125 125) u128 128),Z1182,Z1182⟩,⟨(R (R Z1470 u30 30) u31 31),Z3663,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R (R Z2143 u44 44) u58 58),Z3953,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩,⟨⟨(R u78 Z701 78),(R u114 Z2797 114),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u57 Z1239 57),Z3328,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u78 Z1546 78),Z3816,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u108 Z2275 108),Z3998,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z864,(R u57 Z2924 57),Z864,Z864⟩,⟨(R (R Z1339 u89 89) u122 122),Z3427,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u114 Z1750 114),Z3868,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2369,Z4027,Z2369,Z2369⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),(R u51 Z2652 51),Z4064,(R u7 Z342 7)⟩,⟨(R (R Z1021 u68 68) u83 83),(R u57 Z3112 57),(R (R Z1021 u68 68) u83 83),(R (R Z1021 u68 68) u83 83)⟩,⟨Z1433,Z3575,Z1433,Z1433⟩,⟨Z2028,(R u67 Z3932 67),Z2028,Z2028⟩⟩,⟨⟨(R u78 Z485 78),(R u37 Z2703 37),Z4138,(R u78 Z485 78)⟩,⟨Z1193,(R (R Z3233 u31 31) u64 64),Z1193,Z1193⟩,⟨Z1533,Z3670,Z1533,Z1533⟩,⟨(R u108 (R u107 Z2252 107) 108),Z3959,(R u108 (R u107 Z2252 107) 108),(R u108 (R u107 Z2252 107) 108)⟩⟩,⟨⟨(R u7 Z710 7),(R u51 Z2813 51),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u57 Z1248 57),Z3337,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1592,Z3830,Z1592,Z1592⟩,⟨Z2330,Z4002,Z2330,Z2330⟩⟩,⟨⟨Z878,(R u57 Z3000 57),Z878,Z878⟩,⟨(R (R (R Z1389 u83 83) u89 89) u123 123),Z3439,(R (R (R Z1389 u83 83) u89 89) u123 123),(R (R (R Z1389 u83 83) u89 89) u123 123)⟩,⟨(R Z1844 u44 44),Z3876,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u78 Z2374 78),Z4033,(R u78 Z2374 78),(R u78 Z2374 78)⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),(R u51 Z2656 51),Z4075,(R u1 Z398 1)⟩,⟨Z1076,Z3158,Z1076,Z1076⟩,⟨Z1438,Z3615,Z1438,Z1438⟩,⟨(R u57 Z2070 57),Z3940,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨Z547,Z2768,Z4151,Z547⟩,⟨Z1199,(R (R (R Z3259 u123 123) u125 125) u128 128),Z1199,Z1199⟩,⟨(R u78 Z1538 78),Z3710,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u108 (R u107 Z2257 107) 108),Z3983,(R u108 (R u107 Z2257 107) 108),(R u108 (R u107 Z2257 107) 108)⟩⟩,⟨⟨Z768,Z2859,Z768,Z768⟩,⟨Z1288,Z3385,Z1288,Z1288⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3858,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2341,Z4013,Z2341,Z2341⟩⟩,⟨⟨(R (R Z911 u66 66) u81 81),(R u57 Z3012 57),(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨Z1421,Z3510,Z1421,Z1421⟩,⟨(R u101 Z1891 101),Z3880,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u111 (R u107 Z2420 107) 111),Z4041,(R u111 (R u107 Z2420 107) 111),(R u111 (R u107 Z2420 107) 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z2460 u44 44) u47 47) u64 64),Z4049,(R u1 Z44 1)⟩,⟨(R Z992 u28 28),(R (R (R Z3076 u28 28) u44 44) u58 58),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1426,Z3563,Z1426,Z1426⟩,⟨(R u37 Z1913 37),(R u67 Z3904 67),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z454,(R u114 Z2684 114),Z4110,Z454⟩,⟨(R u7 Z1135 7),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1446,Z3620,Z1446,Z1446⟩,⟨(R (R Z2138 u44 44) u58 58),Z3945,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R u114 Z2792 114),Z4166,(R (R Z621 u5 5) u14 14)⟩,⟨Z1223,Z3323,Z1223,Z1223⟩,⟨(R u78 Z1543 78),Z3762,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u108 Z2263 108),Z3995,(R u108 Z2263 108),(R u108 Z2263 108)⟩⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R u57 Z2919 57),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨(R (R Z1336 u89 89) u122 122),Z3417,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R Z1658 u128 128),Z3863,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2361,Z4019,Z2361,Z2361⟩⟩⟩,⟨⟨⟨(R u78 Z293 78),(R u51 Z2614 51),Z4058,(R u78 Z293 78)⟩,⟨(R (R Z1017 u68 68) u83 83),(R u57 Z3106 57),(R (R Z1017 u68 68) u83 83),(R (R Z1017 u68 68) u83 83)⟩,⟨Z1430,Z3569,Z1430,Z1430⟩,⟨(R u101 Z1938 101),(R u67 Z3916 67),(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R Z461 u14 14),(R u114 Z2689 114),Z4133,(R Z461 u14 14)⟩,⟨Z1184,(R (R Z3208 u125 125) u128 128),Z1184,Z1184⟩,⟨(R (R Z1495 u89 89) u125 125),Z3665,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R (R Z2168 u105 105) u122 122),Z3956,(R (R Z2168 u105 105) u122 122),(R (R Z2168 u105 105) u122 122)⟩⟩,⟨⟨(R u78 Z702 78),(R u114 Z2798 114),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u57 Z1242 57),Z3331,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1580,Z3823,Z1580,Z1580⟩,⟨(R u111 (R u101 Z2304 101) 111),Z3999,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩⟩,⟨⟨Z866,(R u57 Z2925 57),Z866,Z866⟩,⟨Z1341,Z3432,Z1341,Z1341⟩,⟨(R (R Z1760 u66 66) u97 97),Z3873,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u78 Z2371 78),Z4030,(R u78 Z2371 78),(R u78 Z2371 78)⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),(R u51 Z2653 51),Z4067,(R u7 Z344 7)⟩,⟨Z1028,(R u57 Z3116 57),Z1028,Z1028⟩,⟨Z1434,Z3577,Z1434,Z1434⟩,⟨Z2029,(R u67 Z3934 67),Z2029,Z2029⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z2753,Z4139,(R (R Z515 u3 3) u43 43)⟩,⟨Z1195,(R (R (R Z3234 u31 31) u47 47) u64 64),Z1195,Z1195⟩,⟨Z1535,Z3701,Z1535,Z1535⟩,⟨(R u108 (R u107 Z2253 107) 108),Z3980,(R u108 (R u107 Z2253 107) 108),(R u108 (R u107 Z2253 107) 108)⟩⟩,⟨⟨(R u7 Z716 7),(R u51 Z2817 51),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u57 Z1250 57),Z3339,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z1603 u79 79) u87 87),Z3832,(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨Z2332,Z4005,Z2332,Z2332⟩⟩,⟨⟨Z881,(R u57 (R u51 Z3001 51) 57),Z881,Z881⟩,⟨(R (R (R (R Z1391 u75 75) u83 83) u89 89) u123 123),Z3443,(R (R (R (R Z1391 u75 75) u83 83) u89 89) u123 123),(R (R (R (R Z1391 u75 75) u83 83) u89 89) u123 123)⟩,⟨(R u108 Z1855 108),Z3877,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u78 Z2375 78),Z4034,(R u78 Z2375 78),(R u78 Z2375 78)⟩⟩⟩,⟨⟨⟨Z440,(R u51 Z2657 51),Z4076,Z440⟩,⟨Z1077,Z3166,Z1077,Z1077⟩,⟨Z1439,Z3616,Z1439,Z1439⟩,⟨(R u57 Z2074 57),Z3941,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z2773,Z4152,(R (R Z571 u28 28) u44 44)⟩,⟨Z1200,Z3317,Z1200,Z1200⟩,⟨Z1539,Z3713,Z1539,Z1539⟩,⟨(R u108 (R u107 Z2258 107) 108),Z3984,(R u108 (R u107 Z2258 107) 108),(R u108 (R u107 Z2258 107) 108)⟩⟩,⟨⟨Z775,(R Z2884 u64 64),Z775,Z775⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3386,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3859,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2343,Z4014,Z2343,Z2343⟩⟩,⟨⟨(R u51 Z926 51),(R u57 (R u51 Z3014 51) 57),(R u51 Z926 51),(R u51 Z926 51)⟩,⟨Z1422,Z3512,Z1422,Z1422⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3881,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117)⟩,⟨(R u111 (R (R Z2432 u79 79) u103 103) 111),Z4043,(R u111 (R (R Z2432 u79 79) u103 103) 111),(R u111 (R (R Z2432 u79 79) u103 103) 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1184660 ok1184660)
