import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362402902) (lf 155653) (lf 155653)) (lf 128105521225897) (lf 5436448781) (lf 17249018089)) (node (node (lf 1302673) (lf 136350717116456) (lf 1302673) (lf 1302673)) (lf 35737416622121) (lf 136903762043081) (lf 3244301)) (node (node (lf 153933775577110) (lf 1597519) (lf 153933775577110) (lf 153933775577110)) (lf 12752216234) (lf 53332690051105) (lf 3326269)) (node (node (lf 6644080675) (lf 136354877866086) (lf 6644080675) (lf 6644080675)) (lf 680003) (lf 59930565189677) (lf 3424613))) (node (node (node (lf 4630585349) (lf 100065759117336) (lf 4630585349) (lf 4630585349)) (lf 129205167038635) (lf 647239) (lf 14020088513050138345532)) (node (node (lf 5436088337) (lf 136350985551916) (lf 5436088337) (lf 5436088337)) (lf 106114751783081) (lf 122060556427418) (lf 3375385)) (node (node (lf 10805813403) (lf 2080835) (lf 10805813403) (lf 10805813403)) (lf 35738356211759) (lf 7181459491) (lf 3293509)) (node (lf 10773096719422698307588) (lf 125908377182341) (lf 130307497500845) (lf 3441009))) (node (node (node (lf 1368199) (lf 11275567144) (lf 1368199) (lf 1368199)) (lf 130304007577771) (lf 114912724066449) (lf 141304358772929)) (node (node (lf 10109185075051814371347) (lf 138550679928886) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 30239992635415) (lf 121510733455517) (lf 3195173)) (node (node (lf 12819112095) (lf 15301640271) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 56631493189671) (lf 3244369)) (node (lf 15369281669) (lf 1477224663142154248) (lf 7449976881) (lf 3375485))) (node (node (node (lf 1207006482650996740) (lf 16912711804) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 4228243495) (lf 1531274456545771588) (lf 3285391)) (node (node (lf 30238247673875) (lf 12885450816) (lf 30238247673875) (lf 30238247673875)) (lf 16711688377) (lf 53332690001951) (lf 3391789)) (node (node (lf 106113677910173) (lf 17047388244) (lf 106113677910173) (lf 106113677910173)) (lf 1441187619047604256) (lf 7315742819) (lf 3490139)) (node (lf 100617059377319) (lf 876635) (lf 2089209) (lf 12214919222)))) (node (node (node (node (lf 1106053) (lf 15301927012) (lf 1106053) (lf 1106053)) (lf 32438613270563) (lf 7315628109) (lf 8389615707)) (node (node (lf 1433735) (lf 102266124582956) (lf 1433735) (lf 1433735)) (lf 26941055115281) (lf 9150593986187843240088) (lf 3244303)) (node (node (lf 7969822190145161576584) (lf 14362001475) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738222026797) (lf 1585320401457250336) (lf 3326271)) (node (node (lf 11208532131) (lf 17047683192) (lf 11208532131) (lf 11208532131)) (lf 1613893) (lf 7315693613) (lf 3359079))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 1053937981860438178) (lf 1695943) (lf 17181941996)) (node (node (lf 11879456909) (lf 105565330604086) (lf 11879456909) (lf 11879456909)) (lf 106114751733905) (lf 68725718605909) (lf 3490073)) (node (node (lf 14832345229) (lf 117661166649416) (lf 14832345229) (lf 14832345229)) (lf 11732417495893935505438) (lf 55531981545509) (lf 3342663)) (node (lf 11342749859) (lf 56630687899719) (lf 1067481769849749676) (lf 3391859))) (node (node (node (lf 40133852209157) (lf 12886179904) (lf 40133852209157) (lf 40133852209157)) (lf 1062946280693907620) (lf 5839167571) (lf 141303956119745)) (node (node (lf 1253523) (lf 13087752250) (lf 1253523) (lf 1253523)) (lf 1396146124410372118) (lf 123709890928797) (lf 3227943)) (node (node (lf 14966579355) (lf 16643981391) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 1612345298024710182) (lf 3342675)) (node (lf 56627600613411) (lf 128107668906181) (lf 202317522370608) (lf 3473789))) (node (node (node (lf 95118293049477) (lf 102265856147496) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 1761367) (lf 3416479)) (node (node (lf 47832447000599) (lf 13893107776) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 12913148743045081579550) (lf 3408183)) (node (node (lf 106113677893785) (lf 136353804124246) (lf 106113677893785) (lf 106113677893785)) (lf 141300197744825) (lf 7449960491) (lf 3162463)) (node (lf 8486285992611741450374) (lf 1794253) (lf 2089191) (lf 12886007872)))) (node (node (node (node (lf 1335431) (lf 16644104312) (lf 1335431) (lf 1335431)) (lf 10994520702001000833058) (lf 14832771277) (lf 2072701)) (node (node (lf 927837191354318982) (lf 109962706092076) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288702993) (lf 6241869907) (lf 3490065)) (node (node (lf 1270064574955216914) (lf 15301640259) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1423172670715281452) (lf 9445746397716005126304) (lf 3440961)) (node (lf 1351717) (lf 55531042086981) (lf 68726792429645) (lf 3391851))) (node (node (node (lf 1613957) (lf 116558433779736) (lf 1613957) (lf 1613957)) (lf 59926403964965) (lf 53331750395977) (lf 17249067199)) (node (node (lf 14027071633) (lf 12214460470) (lf 14027071633) (lf 14027071633)) (lf 3691405347) (lf 68725718556749) (lf 3326235)) (node (node (lf 2214846487) (lf 138551887888456) (lf 2214846487) (lf 2214846487)) (lf 106115691405487) (lf 1603336999258325028) (lf 3162443)) (node (lf 11611218085) (lf 8486430125394151096454) (lf 7449960551) (lf 3408249))) (node (node (node (lf 40134926016521) (lf 1278031) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 5839151123) (lf 1157563659344150720)) (node (node (lf 1253509) (lf 116560715481146) (lf 1253509) (lf 1253509)) (lf 855785096552431766) (lf 139103053717709) (lf 3408169)) (node (node (lf 53330676293663) (lf 2080847) (lf 53330676293663) (lf 53330676293663)) (lf 9371806279240076607646) (lf 128108608659657) (lf 3473749)) (node (lf 30239724199971) (lf 8560262138234951729288) (lf 202317387923504) (lf 10201653272))) (node (node (node (lf 253969) (lf 109962437656616) (lf 253969) (lf 253969)) (lf 12819226795) (lf 1540278906820018198) (lf 3514795)) (node (node (lf 84023517546408279781031942) (lf 125357211287616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33539064487979) (lf 140202833862815) (lf 3522871)) (node (node (lf 106113677861009) (lf 126458870415456) (lf 106113677861009) (lf 106113677861009)) (lf 1153027620231119024) (lf 15906726059) (lf 3318163)) (node (lf 22542605918217) (lf 1794243) (lf 1892535) (lf 13422362631)))) (node (node (node (node (lf 873787397950718084) (lf 2080903) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218878664867) (lf 15906611405) (lf 68726792364093)) (node (node (lf 2214731785) (lf 117659287601196) (lf 2214731785) (lf 2214731785)) (lf 4362477585) (lf 104576584825608357357961242) (lf 3211543)) (node (node (lf 120409073885339) (lf 16643981379) (lf 120409073885339) (lf 120409073885339)) (lf 1564735) (lf 7181475939) (lf 3547567)) (node (lf 24741763391493) (lf 125907840344261) (lf 130307900350637) (lf 3285391))) (node (node (node (lf 319495) (lf 126454038577176) (lf 319495) (lf 319495)) (lf 90673421238059478307651620) (lf 53331750363153) (lf 141304359002337)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 1515685) (lf 123709890978005) (lf 3326241)) (node (node (lf 4228112407) (lf 14362001487) (lf 4228112407) (lf 4228112407)) (lf 106115691372703) (lf 129757741613220) (lf 3293515)) (node (lf 15369314469) (lf 44535120453641) (lf 140203773485287) (lf 3506553))) (node (node (node (lf 110512261177481) (lf 15033663584) (lf 110512261177481) (lf 110512261177481)) (lf 7449485359) (lf 51132995625029) (lf 3219847)) (node (node (lf 1745029) (lf 126456320278586) (lf 1745029) (lf 1745029)) (lf 16711622839) (lf 8265136760400524181660) (lf 3195179)) (node (node (lf 53330676293649) (lf 125358553464916) (lf 53330676293649) (lf 53330676293649)) (lf 35738356162593) (lf 1117020816129425608) (lf 3408215)) (node (lf 88859811084653856798556166) (lf 876621) (lf 811091) (lf 11275395112))) (node (node (node (lf 647199) (lf 117659019165736) (lf 647199) (lf 647199)) (lf 1450033) (lf 119311441764553) (lf 3227913)) (node (node (lf 7895918115861830975622) (lf 17047224384) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 94905178124558541550600218) (lf 8265145767599913156766) (lf 3195197)) (node (node (lf 8265006124671490523280) (lf 126459138850916) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1153027619828400288) (lf 7315742821) (lf 3514795)) (node (lf 1333088032240467976) (lf 1679437) (lf 3080313) (lf 1695879))))) (node (node (node (node (node (lf 286725) (lf 15033171975) (lf 286725) (lf 286725)) (lf 6789194545579406164104) (lf 6241755205) (lf 16712016057)) (node (node (lf 1433745) (lf 138549740404776) (lf 1433745) (lf 1433745)) (lf 3288719401) (lf 123709622493385) (lf 3326221)) (node (node (lf 153933305790472) (lf 1695939) (lf 153933305790472) (lf 153933305790472)) (lf 12752216218) (lf 53332555735073) (lf 3211583)) (node (node (lf 2886000675) (lf 138553901154406) (lf 2886000675) (lf 2886000675)) (lf 811075) (lf 68726792478765) (lf 3457381))) (node (node (node (lf 2483134469) (lf 102264782405656) (lf 2483134469) (lf 2483134469)) (lf 102816082649251) (lf 778319) (lf 1711436585126035516)) (node (node (lf 5436219409) (lf 138550008840236) (lf 5436219409) (lf 5436219409)) (lf 106114751766697) (lf 1810525) (lf 3408153)) (node (node (lf 10537361549) (lf 2080963) (lf 10537361549) (lf 10537361549)) (lf 35738356211743) (lf 106993846205060452603936802) (lf 3211591)) (node (lf 10773348923201055662114) (lf 7822338331541218279556) (lf 139104127393965) (lf 3457393))) (node (node (node (lf 1630343) (lf 11544002604) (lf 1630343) (lf 1630343)) (lf 130304007577765) (lf 123709085524113) (lf 141304224751841)) (node (node (lf 1237139) (lf 17047142454) (lf 1237139) (lf 1237139)) (lf 34638307581975) (lf 139103053766813) (lf 3227941)) (node (node (lf 14966595743) (lf 15302516836) (lf 14966595743) (lf 14966595743)) (lf 105015911309471) (lf 61029808136231) (lf 3260753)) (node (lf 1368103) (lf 1477224663142137864) (lf 7449747505) (lf 3391869))) (node (node (node (lf 1207006484530069517) (lf 2080924) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 7449468967) (lf 186923151433796) (lf 3293443)) (node (node (lf 47830433718291) (lf 13087801408) (lf 47830433718291) (lf 47830433718291)) (lf 12416524441) (lf 105784551419033653416149022) (lf 3522861)) (node (node (lf 123705863954589) (lf 123159664394326) (lf 123705863954589) (lf 123705863954589)) (lf 1441187618913386528) (lf 7315742763) (lf 3178845)) (node (lf 100617059360931) (lf 12175328519692063703106) (lf 2040039) (lf 12482723847)))) (node (node (node (node (lf 1335429) (lf 15435874311) (lf 1335429) (lf 1335429)) (lf 58827831877675) (lf 6241755149) (lf 8389615675)) (node (node (lf 1433759) (lf 105564659515436) (lf 1433759) (lf 1433759)) (lf 3288703017) (lf 9150562459341049888920) (lf 3260687)) (node (node (lf 1269787) (lf 14362894422) (lf 1269787) (lf 1269787)) (lf 68723839311931) (lf 1585320401323032608) (lf 3350935)) (node (node (lf 11476967587) (lf 17047715964) (lf 11476967587) (lf 11476967587)) (lf 46734412161093) (lf 8389501005) (lf 3408231))) (node (node (node (lf 1155205) (lf 109961363914776) (lf 1155205) (lf 1155205)) (lf 1053944579064422562) (lf 1827023) (lf 17181941980)) (node (node (lf 10805715081) (lf 12214362166) (lf 10805715081) (lf 10805715081)) (lf 797232803100295312) (lf 53332555767885) (lf 3522841)) (node (node (lf 990879889489084556) (lf 123158724870216) (lf 990879889489084556) (lf 990879889489084556)) (lf 11732417495893667069982) (lf 59930162274341) (lf 3424585)) (node (lf 11611185315) (lf 98530627489893313900199942) (lf 1135037413930401964) (lf 3539315))) (node (node (node (lf 40134925950981) (lf 1278019) (lf 40134925950981) (lf 40134925950981)) (lf 1062946280693907596) (lf 6107603027) (lf 1157564759124410592)) (node (node (lf 1286291) (lf 109963645616186) (lf 1286291) (lf 1286291)) (lf 1396149973036613654) (lf 139103322218701) (lf 3309863)) (node (node (lf 1318945) (lf 16644694136) (lf 1318945) (lf 1318945)) (lf 9371810785588751548590) (lf 1612349146650951718) (lf 3375445)) (node (lf 30239724216359) (lf 128107668971721) (lf 1657385143260282928) (lf 3539325))) (node (node (node (lf 112711552966797) (lf 105564391079976) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 52232641372183) (lf 3449251)) (node (node (lf 47832446984211) (lf 116561118134336) (lf 47832446984211) (lf 47832446984211)) (lf 34638710399027) (lf 123710025195735) (lf 3424567)) (node (node (lf 106113677893777) (lf 138552827412566) (lf 106113677893777) (lf 106113677893777)) (lf 141300197695665) (lf 7181459499) (lf 3211615)) (node (lf 8486322024707362447494) (lf 1925325) (lf 2089175) (lf 1597447)))) (node (node (node (node (lf 1335443) (lf 16912449543) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 14832738501) (lf 68727732019293)) (node (node (lf 1187857) (lf 11543371820) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 8255152219) (lf 3358995)) (node (node (lf 102815008792731) (lf 15302418532) (lf 102815008792731) (lf 102815008792731)) (lf 1423205656265465914) (lf 9445746397715736690848) (lf 3473729)) (node (lf 24741763391523) (lf 55531042021381) (lf 68726792429613) (lf 3457387))) (node (node (node (lf 1105927) (lf 117657945423896) (lf 1105927) (lf 1105927)) (lf 59927477755949) (lf 5436448841) (lf 141304358756543)) (node (node (lf 14027202705) (lf 13893025846) (lf 14027202705) (lf 14027202705)) (lf 3691405331) (lf 12839366271999406669900) (lf 3178785)) (node (node (lf 4228128799) (lf 17047289928) (lf 4228128799) (lf 4228128799)) (lf 106115691405471) (lf 1603340847750348836) (lf 3195211)) (node (lf 95119098552453) (lf 8486466157489704943750) (lf 7449960495) (lf 3424633))) (node (node (node (lf 40134926082057) (lf 1695900) (lf 40134926082057) (lf 40134926082057)) (lf 3288719403) (lf 6107586579) (lf 3162371)) (node (node (lf 1745049) (lf 117660227125306) (lf 1745049) (lf 1745049)) (lf 12953526455) (lf 121510330736797) (lf 3457321)) (node (node (lf 35736342700049) (lf 2080975) (lf 35736342700049) (lf 35736342700049)) (lf 1581121) (lf 128108608659625) (lf 3490133)) (node (lf 56628540137507) (lf 8560262142083443769480) (lf 1007715) (lf 1277959))) (node (node (node (lf 385041) (lf 11274936360) (lf 385041) (lf 385041)) (lf 16040452267) (lf 1540282755446259734) (lf 3547567)) (node (node (lf 100615582834835) (lf 126456722931776) (lf 100615582834835) (lf 100615582834835)) (lf 94902964506261946789871642) (lf 140202699612375) (lf 3359035)) (node (node (lf 123708011454617) (lf 136354475212896) (lf 123708011454617) (lf 123708011454617)) (lf 1153027620231119008) (lf 16040943787) (lf 3342687)) (node (lf 26940786663433) (lf 1925315) (lf 1761463) (lf 13422878792)))) (node (node (node (node (lf 1089541) (lf 10470227992) (lf 1089541) (lf 1089541)) (lf 102816082665643) (lf 15906480269) (lf 1711436586065690716)) (node (node (lf 3288473609) (lf 123156845821996) (lf 3288473609) (lf 3288473609)) (lf 91880723694654925561987088) (lf 14967087323) (lf 3227927)) (node (node (lf 120409073868947) (lf 16644595832) (lf 120409073868947) (lf 120409073868947)) (lf 35738356244535) (lf 6778806307) (lf 3178821)) (node (lf 55528357437477) (lf 125908377215173) (lf 139104127639725) (lf 3309935))) (node (node (node (lf 581639) (lf 136349643374616) (lf 581639) (lf 581639)) (lf 90673421238059478307651596) (lf 5436416017) (lf 141304359002305)) (node (node (lf 3422740499) (lf 125356540198966) (lf 3422740499) (lf 3422740499)) (lf 1507492) (lf 139103322218715) (lf 3359011)) (node (node (lf 6375596055) (lf 14362992726) (lf 6375596055) (lf 6375596055)) (lf 140200686117047) (lf 1062977070777794724) (lf 3342667)) (node (lf 11611185285) (lf 44535120437257) (lf 140203773452463) (lf 3539321))) (node (node (node (lf 110512261243017) (lf 15302099044) (lf 110512261243017) (lf 110512261243017)) (lf 3154468903) (lf 1531274456545771588) (lf 3227907)) (node (node (lf 954848893111255172) (lf 136351925076026) (lf 954848893111255172) (lf 954848893111255172)) (lf 106115288719529) (lf 1826911) (lf 3244331)) (node (node (lf 10625612834976808763408) (lf 126458065109076) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 35738221944865) (lf 1117020816129425576) (lf 3473751)) (node (lf 88859811120685952352403462) (lf 745551) (lf 811059) (lf 11543085063))) (node (node (node (lf 647215) (lf 123156577386536) (lf 647215) (lf 647215)) (lf 26941189365801) (lf 123709622509769) (lf 3326217)) (node (node (lf 1253401) (lf 13422362691) (lf 1253401) (lf 1253401)) (lf 94905178115550791936065562) (lf 9371950412022486253726) (lf 3244349)) (node (node (lf 1335331) (lf 136354743648356) (lf 1335331) (lf 1335331)) (lf 1597507) (lf 8389501035) (lf 3228003)) (node (lf 1333091880732508168) (lf 5436448837) (lf 3080313) (lf 14227767303))))) (node (node (node (node (node (lf 286739) (lf 15033491552) (lf 286739) (lf 286739)) (lf 8560081976655523119240) (lf 7315497029) (lf 16711884985)) (node (node (lf 1695889) (lf 17047027752) (lf 1695889) (lf 1695889)) (lf 4362477615) (lf 136904298930377) (lf 3162383)) (node (node (lf 1261025489527685128) (lf 14227767363) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 104466155389082) (lf 1585320401457348688) (lf 3277119)) (node (node (lf 3422904355) (lf 17047535718) (lf 3422904355) (lf 3422904355)) (lf 1614019) (lf 8389501029) (lf 3506533))) (node (node (node (lf 4630814725) (lf 105563317338136) (lf 4630814725) (lf 4630814725)) (lf 129205167055019) (lf 909391) (lf 141304224653533)) (node (node (lf 82209907429036952849055752) (lf 17047060524) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318390276241) (lf 53332555817045) (lf 3424537)) (node (node (lf 14832345243) (lf 13893173320) (lf 14832345243) (lf 14832345243)) (lf 34638576148527) (lf 1876069) (lf 3227975)) (node (lf 10773348923200854310916) (lf 8412670172895966150788) (lf 1135037413930598604) (lf 3482023))) (node (node (node (lf 1122313) (lf 12215091254) (lf 1122313) (lf 1122313)) (lf 130303739076749) (lf 941365585509941392) (lf 141304224751809)) (node (node (lf 1269907) (lf 105565599039546) (lf 1269907) (lf 1269907)) (lf 1396149973036711974) (lf 123709890928845) (lf 3309861)) (node (node (lf 10671579287) (lf 15435874383) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 1612349146651181126) (lf 3342673)) (node (lf 25841275035683) (lf 119311039013061) (lf 7315529777) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 94569274638376) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 14832804037) (lf 3326211)) (node (node (lf 30238650343447) (lf 109964048269376) (lf 30238650343447) (lf 30238650343447)) (lf 16711622825) (lf 12913153249393756454942) (lf 3178801)) (node (node (lf 106113677910169) (lf 125358687682646) (lf 106113677910169) (lf 106113677910169)) (lf 106115691389105) (lf 7449960547) (lf 3244381)) (node (lf 127005338427555) (lf 1695949) (lf 2040023) (lf 12483354682)))) (node (node (node (node (lf 1597573) (lf 15436144742) (lf 1597573) (lf 1597573)) (lf 32438747488291) (lf 7315496973) (lf 8255266875)) (node (node (lf 1695903) (lf 11543273516) (lf 1695903) (lf 1695903)) (lf 35737416605713) (lf 1794139) (lf 3293455)) (node (node (lf 50031738707987) (lf 15033172035) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860077) (lf 8302034753247350751392) (lf 3375425)) (node (lf 11476983971) (lf 55531042054213) (lf 8389500973) (lf 3457383))) (node (node (node (lf 13221601413) (lf 10201194520) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 1958095) (lf 16980476124)) (node (node (lf 14026940553) (lf 13087719478) (lf 14026940553) (lf 14026940553)) (lf 864788446912512144) (lf 68725987057749) (lf 3195163)) (node (node (lf 1302559) (lf 126457259802696) (lf 1302559) (lf 1302559)) (lf 11732412989545260630046) (lf 1603340847750594628) (lf 3457353)) (node (lf 125905692565667) (lf 98531217785703672605851654) (lf 1135037413527748780) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 1597596) (lf 22541666230281) (lf 22541666230281)) (lf 1062944631225090188) (lf 5704933395) (lf 1157564759124410560)) (node (node (lf 1745043) (lf 12482895930) (lf 1745043) (lf 1745043)) (lf 12819308727) (lf 123709890863261) (lf 3326247)) (node (node (lf 35736342749209) (lf 16912449615) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588751548574) (lf 1071984270166769830) (lf 3391829)) (node (lf 56628003282983) (lf 8560262142083443769540) (lf 1657385143260282928) (lf 3383707))) (node (node (node (lf 918820095555379332) (lf 11274838056) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040468655) (lf 1540282755446358086) (lf 3482023)) (node (node (lf 47832447049751) (lf 117660629778496) (lf 47832447049751) (lf 47832447049751)) (lf 34638710399003) (lf 140202833862875) (lf 3473719)) (node (node (lf 123705863938193) (lf 17047404630) (lf 123705863938193) (lf 123705863938193)) (lf 141300197695649) (lf 109412288176133265261609002) (lf 3244383)) (node (lf 1384489) (lf 1794255) (lf 2089143) (lf 1105987)))) (node (node (node (node (lf 1597587) (lf 16912539772) (lf 1597587) (lf 1597587)) (lf 10994736881380318609451) (lf 15906480325) (lf 68727732019261)) (node (node (lf 1140957193) (lf 13892943916) (lf 1140957193) (lf 1140957193)) (lf 4362477609) (lf 6241869851) (lf 3391763)) (node (node (lf 120407194837147) (lf 15435874371) (lf 120407194837147) (lf 120407194837147)) (lf 1423205656064114732) (lf 9445746396616225063072) (lf 3506497)) (node (lf 55528088969251) (lf 97926090784102505085681668) (lf 68726792233005) (lf 3211631))) (node (node (node (lf 73735) (lf 123155503644696) (lf 73735) (lf 73735)) (lf 59927477723173) (lf 6510223437) (lf 1153061708313116862)) (node (node (lf 7674638256168252833928) (lf 116560447045686) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959840803) (lf 12839492374438441861196) (lf 3211553)) (node (node (lf 6375612447) (lf 14227767375) (lf 6375612447) (lf 6375612447)) (lf 140200686117051) (lf 129757943210148) (lf 3244363)) (node (lf 125905692598437) (lf 1646665) (lf 7449927727) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 14228357204) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 102157552558725185994768402) (lf 3187075)) (node (node (lf 1286277) (lf 123157785346106) (lf 1286277) (lf 1286277)) (lf 12416639145) (lf 139103053717661) (lf 3506473)) (node (node (lf 53328528744465) (lf 117661971955796) (lf 53328528744465) (lf 53328528744465)) (lf 35738356260913) (lf 136904835899593) (lf 3539285)) (node (lf 56628540203047) (lf 647245) (lf 1007699) (lf 1278087))) (node (node (node (lf 647185) (lf 13892911144) (lf 647185) (lf 647185)) (lf 12819226791) (lf 999917878962077846) (lf 3178761)) (node (node (lf 100615985504407) (lf 136352327729216) (lf 100615985504407) (lf 100615985504407)) (lf 94905178124558541550665770) (lf 140202699612319) (lf 3391803)) (node (node (lf 123708011454609) (lf 138553498501216) (lf 123708011454609) (lf 123708011454609)) (lf 1153027620231053472) (lf 130857723322538) (lf 3440993)) (node (lf 26940786647049) (lf 1925339) (lf 2039929) (lf 1695751)))) (node (node (node (node (lf 872488965) (lf 92369177608216) (lf 872488965) (lf 872488965)) (lf 102815948431523) (lf 1695823) (lf 1711436586065690684)) (node (node (lf 5435957257) (lf 125355869110316) (lf 5435957257) (lf 5435957257)) (lf 97318524526761) (lf 14832853147) (lf 3277079)) (node (node (lf 981871590655615122) (lf 16912449603) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356244527) (lf 7181492323) (lf 3195205)) (node (lf 55528088969221) (lf 125907571875973) (lf 139104127590605) (lf 3342703))) (node (node (node (lf 1122439) (lf 138548666662936) (lf 1122439) (lf 1122439)) (lf 90673421238059478307602444) (lf 6510223377) (lf 141304358969569)) (node (node (lf 5570224147) (lf 126456051843126) (lf 5570224147) (lf 5570224147)) (lf 1499191) (lf 123709890977949) (lf 3391779)) (node (node (lf 6375858207) (lf 15033172047) (lf 6375858207) (lf 6375858207)) (lf 140200686117039) (lf 1892455) (lf 3178833)) (node (lf 15369347237) (lf 1477224663142154308) (lf 1076488969238724782) (lf 3187075))) (node (node (node (lf 6198790635083801870468) (lf 15436316774) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243499) (lf 186923151433810) (lf 3252619)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 12953526441) (lf 53332690034775) (lf 3309867)) (node (node (lf 10625756950164884619280) (lf 136353669906516) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1441187619047702576) (lf 1117020816129196200) (lf 3490135)) (node (lf 100616656707747) (lf 876623) (lf 679987) (lf 11543830572))) (node (node (node (lf 9961593105864873607174) (lf 125355600674856) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622125) (lf 136904298930391) (lf 3178765)) (node (node (lf 18143619768329) (lf 13423370312) (lf 18143619768329) (lf 18143619768329)) (lf 94905178124557991190806554) (lf 1843297) (lf 3277117)) (node (node (lf 2617548835) (lf 138553766936676) (lf 2617548835) (lf 2617548835)) (lf 565315) (lf 7315742765) (lf 3309923)) (node (lf 1333091880732491784) (lf 6241787981) (lf 3080313) (lf 14228185172))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640199) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 5167947789) (lf 8389615723)) (node (node (lf 1302663) (lf 100067101294636) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 123709622395033) (lf 3211535)) (node (node (lf 153933775577096) (lf 14228676692) (lf 153933775577096) (lf 153933775577096)) (lf 12550750362) (lf 1585320401457348640) (lf 3309887)) (node (node (lf 87650737709102135901454371) (lf 138555109113976) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1630403) (lf 7315693645) (lf 3539301))) (node (node (node (lf 9592613182895642705925) (lf 10201096216) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 129205167022243) (lf 1712335) (lf 140754468831452)) (node (node (lf 10805715085) (lf 102266795671606) (lf 10805715085) (lf 10805715085)) (lf 106114751766673) (lf 68725987057755) (lf 3473689)) (node (node (lf 10805813389) (lf 116561655005256) (lf 10805813389) (lf 10805813389)) (lf 34638576148511) (lf 59930162520133) (lf 3260743)) (node (lf 95119098552483) (lf 1630279) (lf 1135037413930598572) (lf 3359091))) (node (node (node (lf 22541666164741) (lf 12483526714) (lf 22541666164741) (lf 22541666164741)) (lf 792728653582860428) (lf 1008921229322190992) (lf 141304224555201)) (node (node (lf 10403111059) (lf 12482797626) (lf 10403111059) (lf 10403111059)) (lf 1396149973036711958) (lf 139103322218709) (lf 3326245)) (node (node (lf 12819095707) (lf 15436734566) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 1612349146651181094) (lf 3227987)) (node (lf 30239321546787) (lf 128107132035269) (lf 202317522370640) (lf 3441021))) (node (node (node (lf 112710479126669) (lf 100066832859176) (lf 112710479126669) (lf 112710479126669)) (lf 11879702699) (lf 120960776315076) (lf 3350935)) (node (node (lf 47830836387863) (lf 12885549120) (lf 47830836387863) (lf 47830836387863)) (lf 9150449853405433495704) (lf 12913153249393488019486) (lf 3359031)) (node (node (lf 123708011454623) (lf 126458199326806) (lf 123708011454623) (lf 123708011454623)) (lf 106115691389089) (lf 8255299691) (lf 3277149)) (node (lf 127005875298467) (lf 1679555) (lf 2039991) (lf 12885426183)))) (node (node (node (node (lf 1204359) (lf 16643981319) (lf 1204359) (lf 1204359)) (lf 58827831861283) (lf 14027432133) (lf 8255135803)) (node (node (lf 1695919) (lf 13087637548) (lf 1695919) (lf 1695919)) (lf 4362477613) (lf 6376104027) (lf 3326223)) (node (node (lf 1270046982769172498) (lf 15033983072) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 68723839311917) (lf 9445746397716005191840) (lf 3408193)) (node (lf 93469629776035) (lf 46734143692805) (lf 7315497005) (lf 3359083))) (node (node (node (lf 1351813) (lf 13892780056) (lf 1351813) (lf 1351813)) (lf 59926672416811) (lf 1712209) (lf 140754468831452)) (node (node (lf 11879587985) (lf 109963377180726) (lf 11879587985) (lf 11879587985)) (lf 3959873587) (lf 68725987057741) (lf 3277083)) (node (node (lf 2214846491) (lf 136352864600136) (lf 2214846491) (lf 2214846491)) (lf 106115691405495) (lf 1603340847750594596) (lf 3490121)) (node (lf 15369281699) (lf 98531217821735768159698950) (lf 1957999) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 13423050824) (lf 40133852274697) (lf 40133852274697)) (lf 1062946280693858444) (lf 6107619411) (lf 1157564758855778496)) (node (node (lf 1286297) (lf 13893058618) (lf 1286297) (lf 1286297)) (lf 12416639143) (lf 139103322218653) (lf 3375401)) (node (node (lf 53328528793625) (lf 16913129596) (lf 53328528793625) (lf 53328528793625)) (lf 9371810785588483047582) (lf 136904835916005) (lf 3424597)) (node (lf 56628540153895) (lf 8560226109437932765320) (lf 202317522141232) (lf 10200743943))) (node (node (node (lf 918828891648401540) (lf 13087604776) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745452199) (lf 1540282755446358038) (lf 3490053)) (node (node (lf 84023517438318590189256710) (lf 123158187999296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 67624193466427) (lf 140202833862871) (lf 3506487)) (node (node (lf 123708011454621) (lf 125359358771296) (lf 123708011454621) (lf 123708011454621)) (lf 869299194036617376) (lf 16040960235) (lf 3277151)) (node (lf 26940786663461) (lf 1925327) (lf 1892567) (lf 1597575)))) (node (node (node (node (lf 1597603) (lf 2080775) (lf 1597603) (lf 1597603)) (lf 10994736881380318601250) (lf 13758931085) (lf 68727731888189)) (node (node (lf 2214731789) (lf 116559775957036) (lf 2214731789) (lf 2214731789)) (lf 3288670225) (lf 6376087635) (lf 3490067)) (node (node (lf 102814874558611) (lf 15436636262) (lf 102814874558611) (lf 102814874558611)) (lf 1423205656265465900) (lf 6913040483) (lf 3522881)) (node (lf 55528357404707) (lf 97926681079912863791333380) (lf 139104127639781) (lf 3244399))) (node (node (node (lf 188423) (lf 125354526933016) (lf 188423) (lf 188423)) (lf 90671650296583557193433100) (lf 6510223433) (lf 141304359002361)) (node (node (lf 1204243) (lf 117659958689846) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 12839492372788973043788) (lf 3277089)) (node (node (lf 2080595991) (lf 14228774996) (lf 2080595991) (lf 2080595991)) (lf 106115691372719) (lf 127558718357668) (lf 3260747)) (node (lf 11342749829) (lf 40136939708425) (lf 13503516619794991923246) (lf 3473785))) (node (node (node (lf 79791760605864921497911300) (lf 14362574934) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228259887) (lf 1744981) (lf 3195139)) (node (node (lf 1745053) (lf 125356808634426) (lf 1745053) (lf 1745053)) (lf 12416639129) (lf 139103053652125) (lf 3522857)) (node (node (lf 53330676293657) (lf 123159530176596) (lf 53330676293657) (lf 53330676293657)) (lf 35738356260897) (lf 128108474212521) (lf 3359063)) (node (lf 88858040197222780681601030) (lf 745549) (lf 1007667) (lf 11274616839))) (node (node (node (lf 385055) (lf 116559507521576) (lf 385055) (lf 385055)) (lf 16040583343) (lf 123709622509781) (lf 3211529)) (node (node (lf 6715326495144419672198) (lf 138551351017536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 94905178124558541550665754) (lf 140202699579551) (lf 3178813)) (node (node (lf 8265006124671624773784) (lf 17047486560) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 9445602264933327044768) (lf 1941613) (lf 3490145)) (node (lf 1333091880732508196) (lf 1053962173398220994) (lf 3080313) (lf 1105999)))) (node (node (node (node (lf 2483101701) (lf 94568200896536) (lf 2483101701) (lf 2483101701)) (lf 129204227498147) (lf 663631) (lf 1711436586065559612)) (node (node (lf 3288604689) (lf 126455380754476) (lf 3288604689) (lf 3288604689)) (lf 106114751783085) (lf 14967070875) (lf 3326231)) (node (node (lf 981886983952621714) (lf 16913031292) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356244511) (lf 6913024035) (lf 3227973)) (node (lf 55528357404677) (lf 125908377247941) (lf 139104127590573) (lf 3408241))) (node (node (node (lf 1237127) (lf 17046896664) (lf 1237127) (lf 1237127)) (lf 97318390292621) (lf 101553310987325458780586000) (lf 141304358969537)) (node (node (lf 5570256915) (lf 136351656640566) (lf 5570256915) (lf 5570256915)) (lf 34638307680279) (lf 139103053766869) (lf 3178789)) (node (node (lf 10805829787) (lf 15034081376) (lf 10805829787) (lf 10805829787)) (lf 140200686117023) (lf 61029808365607) (lf 3211601)) (node (lf 125905692565637) (lf 1477220814650114056) (lf 7449976913) (lf 3219847))) (node (node (node (lf 1155085) (lf 16644276344) (lf 1155085) (lf 1155085)) (lf 7449468971) (lf 186922681647172) (lf 3260675)) (node (node (lf 17044108140563) (lf 17047175226) (lf 17044108140563) (lf 17044108140563)) (lf 12953526425) (lf 53332690034719) (lf 3326251)) (node (node (lf 10625756967207516225552) (lf 138552693194836) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1441187619047702560) (lf 1925227) (lf 3539287)) (node (lf 127004935774371) (lf 876611) (lf 1666398938913718322) (lf 12214255623))) (node (node (node (lf 1187975) (lf 126455112319016) (lf 1187975) (lf 1187975)) (lf 3288719405) (lf 123709622509721) (lf 3195149)) (node (node (lf 1261025489527685128) (lf 1695811) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105015911211163) (lf 53332690051153) (lf 3309885)) (node (node (lf 2885984291) (lf 17047519332) (lf 2885984291) (lf 2885984291)) (lf 581699) (lf 68726792478821) (lf 3391845)) (node (lf 101716705222823) (lf 7315529805) (lf 3080313) (lf 14362001415))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c4e08882fa96230874180434d843e063a1a5c34d01160d2a587c5ed10312b3e567861e961b088418049a38bf2268c30d4b0b961601f20adc07d02b62c2e34287bd0d650d46041808106a12c2621785af0b9d1b063df86c0960f0a0c14b870586521c1403e468b8f321a2a582c49d06050e961c283a49607052c1ba4b01946a024414f837493fb11244fe85fa95ff112422e4411882610441e6433786720cdc0484afd87120f3257dc31914ed284e1548a1295f31d5c3d74af7934a188a57ac5d508b52bce224847095e310dc2e84aef934a187a576c57304512bae0d3821d048d2ba610e818e8f6b113c26e846c8ca71ef432980068e3f1eb438f47b38f661ed43d04ae781c2040a33cc7ad0cf127f64fe845a8e771cec1f14ae5820a29f41b14ae38a2e29bc552852e95c315dc316443988720f0256fc30b13512b7621b8a078bfe281c3d94adb8a3a147c4d74ad9895a11724e0c9c1143d2b5e2ea845c95ab0394070865c93930c2c4e44a9f871a2a7a569c43707852b463108acf8e9e1172566c7810a59287e07482c68dcb0a9c14f809085370a6c372807c8f0714b450f87829597161430e46a58f6a1a92355c7bb020e19ce33986aa95930a3c51246878d0e01f2563c5170a892b16062811e95872584560c0d710c52afe1558374957b052408f46eb8e221bac53b4a2780d60932369ca270da519b633686d2957701f439e87bd0d092ae64e385fc956f1ebc2fe4ab58bee268452b4ab3820e04040268658956307dc514ca290da52abe0dc8aad85ba0aea555c4170a7126e632189768eff0b9415d472b852a10dc0ab83c306c226e4395474d886e142a334c669071a1d3239ac73507c51d363a6877f152d2aa641f8aa7819e218a4efc9df0e992a9650786d09547112422d4aa183220aea54fc5170a5914062808100953b0e342994a9b82ae040254cc5170b1214ba54bc531152b176422f4a93871a118a548c38908c52a3e0298106951b0934085820705f52a2e0cc81fc95130c241ae47378ece19861f186610e6d2a1e035824e8cb30abc07080e5000e195c32c868700fa072c19282c4950b09bc0c6822a950703544314a7f80a617fc53f8102950317fc0808a7f8f721aa63bc86a894fb26e43524a7b8442093253cc437078129de0e782c494eb0a3c2c689c98c160c6c30e89c906b929ce01b8039059129c629785d30c3929be0e781f694db073c0fc47578f9a1d5a535c32f060529a6062849d0239195605081f703fa098403e86850caa1acc39e815d00a610fa533c07d065a1c1634587990e0929962c289a694c7050c057809094c30e7c2334a5f81a6206a52ec39b0aa214da52dc0d310a92966057826d01211cc632a873107c5295e28b852e94ab1efc32b4a538532294621e85d082f309cc180417782ee02040bc4a4f813602641b04a4d889211ba525c5170a8d1d3e3e383438f6a1d3a1a0c3410122044c1a183028683086c1a04461889612a42304a498c7618a2523c831148b035c40d47338e660f8a1a0c3410601290e31b862a94830c2446e4a3f92ea0c3c44d4a3d8ad60bf251dc34706920242517c21d060d0cce1988332827f04fc1818307028228ba51cc29d012128de42080cf103908de11b823d0ac6085a4d9c85910c2218c4218639136528d619e833f012128ce256850a946308741244a2f84e20242516c1ab0575189e2bb84a30c4d28ae3d0866b8cd61ecc2fb47278f321c9a514c5f9144f19b43db4a258e2e0d8a511c5d50c3d28862f185e50765287e3d287c8943b0e6c29b4a1b8a2e14c250cc385070e0f42199c3330121285e13581410121285619b82d0934326843bf4a1385420242508c5d10a661e7c507c7c50efd28364fe85fa941706a415d4a09866a0c0a207c3d307a2103c1d24a078a1619ac3ba4a058892117a4e9c5f913760d8238bc71713a617e2356c7bf0d591b863e286e084070a8c0d882dd0405280e06988ea9403167c31446d98f7e1b624ffc45f13fb26c43d84907920e00624fdc7fd126e02423c0c7b50f01232646487e5003127e631c88ee93ef0b7c171886a93eb052408e46e78dce1f3435049f38b6a16c44f8c07d07c61a1c3df8732936718a4315859b136527be26a862a93db27241b147778ef21dda378c6730de127ae3da87b293d31e243d749e7828a031c07b46eb8f6a1baa4f2c5770c51278e0e7854693c3055c1b049df8f8a1a8a3d3c7a70bbd277603e80570d0a1ef433a49db81d204024ecc5470bb60b224ebc1b113ab0194127468f8e52199e03e86670d1d274e33987ba8ea70e2422f46718ce21d4a4e8c0450169273e127824b031608aa4e5c157139527364e4835e93970d7c30f89c98e1e1f0e3e287c2938f26fc3d749c585ba0dc24e1c0e902051e263e6878893831c344dfc7cd0dcd26f62fe835f13771ecc4dcc7b50e211976003807d0cae1efc343465b800e197432d49b78f4a1e0a4dac6730e2d26ce25f84d107ed26c63e2874c935f001c1f1865b0f5a1cd24d6c4490bfa1ec4334874d08b926ae3d885fa9353182c30e4665800e199c33249a78c3a26962fc89a38f8626863e287b08dcb1a143de86e4933f06c415d499d85fe092a4cdc16d02c602424ccc18b04520fce1f98018932f073c2a389958bb60b124c9c1d50b6a151a4c8c0ed09c20c8c4c7c46f0bba0b1a4c6c39b08cd) (q (ReplayFast.packedGroup 6 0x17844c54ad5801a2b5223ec47d164e2cfa5a2c63b0c552cfe59f862a923f003448f4b4380fa1a2c36e86af1683084c08882fc967f23d431d8988967b01340aa81069677014c0fe4b29820e04040268a74964f11f43954b07808e07e2060c44d01c2030248dc00d1651238e226845c915b005c00a800d0f211cae31586450c6e23e223ec47d11b620ec4c3872b11420c6c54487110d4a1c344a489190c56262431c897302ae0c6c54d891b020d1cae23e82bd06a60b9c42f8a2d0c870354065879889032c7c469447d8c86237423e88a311c620f223ec95f06360abc41e88ad160e287c53b896b1306120423e893112ea2c9c029872a964f0e241c6897d0a9e06f429b4b07907a1bbc3548b0712ea11f4242896b126203a40298102960f1bbc354883d02ae2c1c0748a9a960f1aa44b58481167522b6593831b055e20f4456831b107a1bbc4df87470e1a262c58389750a1e136c2778b1f12d52cee5478930964f0c6c157883d164e2cb650f8a7712d617bc4c14b27863620f44df870d131618f458389748c872cb43218b2696730e3c1e146438c8618aa59bc04d020d2cd65168b3381961e3a321c6370c862ccc18d89bf0e1a2c1c4bb4b3386360abc4564b31886a27c2471c31b055e238c5444b2f8256032c08f4b2d8c5618dc46f4b2b82ae2a3a594c015002e1d82593c62b0c6e20fa592c96d0bde2612583c157154b0a541b04a9d80a60a5454e8aa503f92a261438a8895b7245c1624ad5802e005446449b3802e00543bd492380a629e23dec0170f79245e0e58916909b0c94426491f802e00543cc491b809a011c15789bf058a213448bc1c714e9244e1c78462921f0a2c2e8490b838e064c0fc490788421a3c1d7490383362a62480c28f0ba123f64218309108d238e38689bf115b287c53b85e30bca259a20ac5370a6a105402e488f81020aaa437c19b03f92136157882983960b123fbc87310da19723f7c2850af627c23f6c6670ee51fae2dc85748fbb0dec385865c8fb3169412747d585a217c4180821d03d10ec623a85ef07611f361a28300860b0a7c15383048f8b14643d347bf8a361e9a182c3330122044c182411b82360fc23dec0150f1d1eb610d821d0eba02423d5c02d00d9195609986548cb300dc32c47a990a626ca09fc087027d006640280188f4b20543d247a38fa21e8a3ccc8110f311e4e3f087928f231fa43c8478f8ffa241a3c6c8010f1d1df6406878c8ef71f543be477990121dea3b8c8190ef11da63ec87708ec31f743b447498fe61d821fbc7f907ed1c2e3fb8748806700cc385437b8fda0dea1c3c429070d0ece21483b2876310a41d8475d8ff21d721d7c421075d0eb621083ac875710841d543af86fe0eba1d6c37f07590eae1bf83aa87ef1fbc1fb4017802e0fda006c00d07ed005600a83f68033243c00c47a5923e00623d1c82900311e6648d80188f2722b400c479191c600623c7c90b00311e3648b80188efb213400c477b922600623bcc92300311dc643780188ed3223c00c476191fa00623aec90300311d2648080188e171fac00c43f187e200621bdc37b00310f9e1f38018870b0e1400c47098e161c22380c70b0e011b7e38586de8d9b1c2c36646c78e161b1a35cc70b0d711ac638586b08d3f1c2c34f46838e161a0a33dc70b0cf50f8e3b883e280fb1dc403e40078ee2001a390c7710e41197e3cc865e8e871e643a146938f5a1a4a22ac7ad08a91b263d686c88d871eb4361469b8f5a1a6a392c7ad0e491cce3df87328caf1efc32b471d8f7e1c7237cc7bf0df119fe3df867e8cdf1ef433747198f7a1da236bc7190dad1b8e38c86e28d771f1435d46958f8a1a52346c7c50d191a163e286848deb1f1437a44998ef21262344c7790d1102963bc80a4804f1de401347478ef21d72397c7790e5d1a5e3d286968e731e943d1472d8f4a1e3235ec7a50e5915b63e6856c830f1f340c340c18f9a03022efc7ab0bbd1aee3d485de8adb1e3c2b646978f2615b234ac7910ad9148e3be85228d271dec29144998ec2126222ac74708a91a463a4845487c71ce41f141878d76061a346c6bd030d030634980c08d131a5c06046858d2a0302052c691014901f6346807c8cdf1a1403e46638d1201f2013c66f004d001e33180068cbf197c0034655883e195253dc295160d29d601b8ad4936721344d94a6387062b6a50cc30f14e904fe046813e881f286420749dd806a277252cc59b14f5076e01c81da83af00e40eb41d98072076222ac38108a9148e1c18522872f0df41cb45b7884a16da274c42309d1138e21184e289cb108c272439586fa0e5202bc03500ad015601a8054875f00ec1d743ad80760eb21d5c03b075510fe20f843e89cf108c27340f1806e03c2077c03701dd28862168a58874710ac5314387870e288202ec385074500f601e805c888b109c2224447884e111a07cc03f01f103de01f80f683d701040f541e9808207a22dec42d0b7913ee21584fa89f310ac27c43b3870e0eca1d8c38707612bb61398aec94d3049453449e7807e279a584ca350c8213c431a8b090a212c8e56b861e96431904277850e963f1124074846e963b1a74345c68b00f929560038a550d312c6e01281f88caf195c0034b19843e092258bc4ad13452c563db89b70a651bce3e686f2942f02bc50b4a8d951a04aa3d3c7cd0f4d) (ReplayFast.packedGroup 6 0x1a1c35f86cb154a014c1c68b3b03f605f432b81db034a0adc3d382fb0a7e08c42e44b87852a2dcc5c34ba98f3616da5b9c4b50ece1a2c2d98660963717fc3dd867316be1edc39c8295151e0bcc18e866f154b18b439e8577087e17420c1ca0d03050be63dc85f885e70a544e9420b8cd61dd2104c2830b9e1744131852b03ed060e5b585fb0f761ee44da86730eee2d7c58d8079029e2a3c0808107027204ec06f8137008e142428384ab154a17ec3db87390f62283c3dd86d70f5e1bcc5ca82090bae174c2ea860d08be1cec39887010cca1c6c1cb81950a5e17142c481f7062e060c17942098de62e5417c85dd05fa0bdc104873b0416083c18b80070dfd0826380866504120c5a17cc6f3172a117c3df8a3d056a196c32986fb0e360e5c5b6857903360c5c17c81f50ad2172251ec6f3147a1e9a3dfc73b0e62199438d82b50f7e0e5a58dc5fb0f7626d458d815716e60a045d0c31d06c12e6620f84230a112b6e2ee8449089a03c418d8ada96e717ec3dd867302ae041c0238a8f16be1edc39c87b1141e26d43d78b95052a28941b0831b05de18b42bb85c90ba2109421a866f0d0e2dcc38d8b89072e281258dc5fb0f6e1ce45b58b9516361bdc1418ba1041a1ccc349c43509561744294c40508c508362fd8ba705061eec3398b5f0f6e1ce436b87b116d62e5439185290bae174c2ea845f173a2e7c39d87310e360e5c3498b990b921994295820d038a1a325d3c2830f6e1ce43dd86d700a610dc0fd8ba584c6173a5cccb6b172a2e74398871b0e761c042fd87bb0dae0a0c22f8b9f08ba1edc39c86730f5e1bcc1cb86930b9e1724281852b0b1204040fb83170172096c13082f28d272dac5ca8b9d0e621c6c22f85fb0f761b5c1418b9f072e1cec380845d0f6e1ce433987af0eae1bcc4df82650b6a097c13182c5075a07dc295819b0ba20c5c27f850305e611b45cc81008a531dac34c82830bf61eec3398b5f0f721ddc36b87af0de62dac2938449089a13a43498ba3008e14a25d0c5b3170f2b842e4452996d62e54294873a8d2719cc36b810303f6072c07845298e021ac45b58b950cca07140fb8111170d149e14187bb0ce62d7c3db87390dae1ebc5b58b9508be2e742948b9f0a4e1e9c15a865b0ca61cd438d85b30b9e172421b8579072d149e14187b70e721eec36b86930a4d2e7e023802503f91a4e0e28561830207da294c2830f6e1ce43d7800500020adc3d385278a4e15942b085c88a4f0a0c3db87390f761b5c39887350e3614a42e785c9086e149c1cb4529850616d413186930a5207da58dc9510c76239a37bc5fb0f7619cc5af8b6b172a1a1c37b85d50c1a2e7439946f78bf61eec3398b5f0d161a743b786870d5a01f438386cb0cde1bdc3db87390f62283c36b87af0de62dac5ca8b89173e2c6c2ee82af056a117422f8b9d0656195c01281110e66011c0fc81fd020e076c14585030b620c5c2e3856305f12c6e2fd87af0f7619cc5ca86ad0f6e1ce43dc87770dae1bcc5b58ba10bb211242748ba30e662e940238103020e03c40888ba70416158c2b483170b8e0bdc28182c31636118a5d3c7bb0dae1ebc37982fb05fa0c5c161828b03f52e9635687bb0ce62d7c5b58b950cae083c3d786f30f6204445c382fd0d1a071c1954ba3886a12ac2824ba18d5a1bcc5b58b950f4e2e7408887330aca15ac2b082fb0b920a2c18b4b9f800a000415b838a973b1174201845e973719843b384b489c72e2c337868b0ec61dbc2718449140a117420184b497332dac05c80f10d321ab40884b978d0e2e54002844d170a117c3d383910a321cca5cac38106fa117a5c9c14d063e0d7a5c0c281063a0d721c5c5fb0f6226c45b587af16fe1eec3398b5f0f721cbc3438663170a195c392805314fe10dc1e183c1089a038c1c583af17021e9a5c8c8a90c8e22e25c7c29302a60d825c6c14d027604025c5c44b091e11725c4cb6b16ed02960aa80a4970f0ad40c9817f062e0bea52ac449089a29540784b858cde1a1c38d8657089a117422f8403072d2e0e585815e970314743994b7f87020e0c3d340a5809a0a5c21e80a496e704040838b6b167a011c343868b0e3a2ddc34e8b7301e12dde5bb85dd056a0adc5bec45f0726195a5bbcb7b16da2ddc54b4b7b832a067432b844d0f4e14a422f4b7996da14cc5bbc3910e652dce226845d08be12ac1cb447d88fa220c4408b730c552d5643a8b548dcf1b9c54d4b7581aa1da25b9c637110914ee0de853a96ab003400b80150ed111f623e8b55130e179c4604b7184f20de25b7c29503ed2d5623e8b5516c92db62bc85190a5d2dae22584a508b92d965b288be96d3022c04082ac96cf165c3164b658bda26225b1c64310bd2d862cf862c8f7b00343de433986f20dcc19c86e49533221c45d8a99117922b647488ac936700344d94b538bc22d4a5afc037006a040a5aacb550c552d760cd852e96b715bc2de4b5982ae21625abc8b3002e003400a87928d431d5c3504b5588fa18dc5a9c5e71185153e2a7853485b30b6415d4b51837a0aea5a5c739169528461458589086e28425a7c26d0b792d3625284ab0e752d2e2d785c8964f10bc288447d88fa1c6659389868d6703a422486e90dde26c4354874708ba040c0808b1f091e013409a815f09ca1c643594b498cc61c941d64b47839e2cfe28b8548964f))) (q (q (ReplayFast.packedGroup 6 0x1eec3398bbb170e1a1c331838b0f6e1ce43d88a0f13621b5c4da87af18022dec5f3438b8bfe1eec3398bbb052a2e1c3db87390f62283c4d889b50f5e1a4c0ab8bc717422dac179810715b60bac333868705de011c3d3873b16ee14841c54be181aa1e925d1c1fd02fa07ea5d0c15717412dee3d889b10f5e06545f08b7a839311f40c1883d12be23740e488a3174623dc5fb8bf08cb30abc331865903960b225f8c98b0bfe1ec44d887b70e720a2c2c7891d129a23dc320897517da2dac106857d17d716cc2e44b89851616240cd85c9167607dc0fe852f0a66098c02685d307221a1c5c48ba4974717fc3dd89b50bea0d4c544864d163b0c6c5f5458f8b1e2c720e4c47d030620f44af81c911ee23745fb8ba312fa06f44c588f70bfe1edc39c87b11362253448e864112ea2dac5f682830d26149c2af820c8a4f25f447b85ff0f6e1ce43d889b1129a24745f68ba712621a4c10685b30a4e17245ef8577073214e2106c7330419149e2ff886104a21edc39c87b1136220544a7894d0c1a16cc29385c9089215dc4b584f30942045437289d501212fb63dd8673167a2fd25d1c8dd11ee2fdc4a6881317da157c5f88283052e1a2c343876f13162fdc2ff87b11362253448e864112ea2dac3dc87770f6226c43998ba3072212ac55184e897ef262c3208bff12e92fc647b898b0bfe1ec44d8864112ea2dac3b14bed91ee23745f68bf717e1300e16988c098032ddc3434bf78bea13f43258bff129a2fda5ffc14f17f62a025fec327058d2fee0738bf98bd625aa5fbcbf70bfd2de65b68b790b0e1cca5fbc283052e2fd63d889b10ded2fb647b88dd17ea2fc41f485ff0f6226c446e85f509fa192c5b58bed0ec6106c0968b2f10c12fd629288f717be16942468bed17e325d4320898a97db17fc3d789bf0bea13f4325876300ee053c5f98bf117da21825f8c5ff0f6e1ce43d88a0f0f761b5c4a6891d10262db40fb81fd008e2fc42c3873b0cca071c5f54bf381be2a025f8cb6d0b92295c5bc8bef8f2a16da5f6c94f102a04b4372807100ee253448e8191033a06541278065146a0dbc16988c1055e0c9c53a82c68ec717fc3db87390f62283c3dd86d7129a24744098bed16da07dc0fe804d0ec6161c399868703962faa5f6c5ff0f6e1ce43d889b1129a2474409819d032a2f8c2e8843d0bfe1edc39c87b113621eec33987af137e253448e88130b92174421a8bb5089a11742818ab317d717b44604be9837a2f4a5b9cb7317cf112c0e24be58c1e0f5c029804d087e1d0439e865b0cde0adc086831d04be0bf25f1c5870af214ac39d8bdd8cca113422f41c9830621841a98bdc838b183c1f083d7052a2cec0fb81fd008e01340e485cf087e1d0439e866f063a07141b0865b01fa0adc08686848393098c03e86630f3616dc29f81c90f4e2f8615b865a974b17242e8826315772aec21f4b738ec6161c399873f0d0e10fc5d247638b922de41318686896b2dcc2c385790a561cc4231876309692dce2e485d116362dcc4718bb497bf253c00b800d002a1e925eec47d0bea193406a80cb0f4a2f6e0d58bd3857617b4173418388fa060c418862b17a623425ecc1bb05722cd25ebc7bd126e01ac09580cb01aa047c3c7808b01020ab45d94bd397a625825eacbc111691ef649b87bc97a718ec31c88eb12ae055c1798bd186362f3e2f688b48307060c3154bcd851207f25e5c27906e92f262768510978f0a545e2c15714492e5e14582951115060e23e8183172e231431d88de978706542974bc185a60aea464c0cb01aa23225dfc14f177b04e45404bbb809a054c0834b9791be18e446a88230bfe1edc39c829502ae289417988cd118e1f8c316857714a6172413285ff0f7619cc36b8a81020e04e40238a670d0e2ca448b86f903ee064c18a418388fa060c5cb4bb383562a1c00b4b9b973a2e6a5cbc83f0c7618e441a8825052a206c5d985ff0f6e1ce43d889b10f761b5c3d786f3105a1f3c4138b6b172e18b42bb8bb914a617442e48435176a007c13186870cc61ab439986c9022218342d8856903b60abc18d82fc803f07dc00f81fa977305ec5dbc0cb01aa1e8a5dac6570cb61a1c2d98734972f20b43e78ae1172d2ece18f815105e52e5e2ff87b70e720a542e8843714a61ec44d88b6b0f5e000415b844d08ba140c1798a25063a0bbc18f8b96976315a417e4b7f96fe0abc4554baf894a141a552c51f0a911aae01b80350209060e23e8183009a2a945d689f90bfe054c3554aa5967a0be635482f88307060c2ff87b1175a26c455289f8975b18ec323897693f327e447c4aa5852a17fc3db8739170e2a945d5c41f084a173a5c3c31f029a0bca552c5ff0f6e1ce414a8aa50c5a15dc58ec5d116370ff41fd846295b717fc3dd867316be1ebc4df8101020e0bcc023831d163a2b6a552c5ff0f7619cc5af87b70e721b5c4da87af0de60a545ca8b1b175617742ea844b089a2e1c2318aa5063a18b42bb85c90b66097c39d82fd0d620442552c2950bfe1eec36b8b9f0ce62d7c3db87390f5e26fc337868b154a1a7456d8a7e97571bcc14a8b9508ba117c5cf8b8707c2183c24a8bab151218b42bb85c9175a097c13182fd03f60ad415b80530ca62a925d6cb9f0cde01f435f8aa50f36014c1c68b3b0b6e07ec0e481a497570a545cf86f306360c741ab866f00fa) (ReplayFast.packedGroup 6 0x15ec30c8be517e92fee3dd86d70f5e1bcc32d86530cae1b6c35f81a516760a0c14b868704262e825facbc308ba2f5c225871b0e622fce49e864112a12f9630c857b0b1619cc2928b9917612f0e1c0837d08b52ec65ca8b6b17c92c762ff87b10f8626c4305861b095a12a42588b950bfe1edc39c8b870a4a061a34bc6411185061e2ff87bb0ce6041c0268047151e1edc39c87b113621ebc3c4818707c61ccc398879b0e461cfc38d843f072e171c2e8845f140a0a0c0f985d9075615242db41878bfe1eec3398107009a2a0454786ab0f6e1ce43d786f3163a0ad4290820f0d2e16cc5d0866f0e7a10fc2e881f503e6061a5d0c139026e0bf258ec5ff0f7619cc083804d008e2a0454786ab0f6e1ce43d889b10f5e1bcc58e8283170a2fcc09c81370ca61c6c39e8397087e117c2e385dd176111f62ff87b10f8626c45e18bf51742162c2bd861917da17fc5c4891112821cc438d87b113621eec36b814f02aa11f41418ba708c62fde5cf839697eb17fc3db87390f621f0c30585850c3612b425484b1170e2f9a5f8ca730fbd2f9e2ff87b1141e2dcc4d887bb0ce61ee43d78b5f172a1a141418297170604c40978a7f0206011c0fa852f16da14cc2ed85d90d121efa5e1c5ff0f6226c43dd8673165a2f0c2c5857b0c322f9c5f6c44b08b92f9e488894117cb1cc438d8bd7951e041c2318047072d2f0e59685ff0f621f0c5d0c60b0c3612b45c4c96f0c8225fa596c5ff0f6e1ce43d887c30c16161430d84ad095212c45968b87883e10942e34b2d8bfe1ec45078b730f7619cc35589b1172a2cb25b9c51b17851a4e18685f50c22222c328864d09fa2fa434946858bfe1edc39c87bb0ce61ec42e885c901422ce4098812f14fe040c21f80470d092dc62bb86190fd32a4429c4693861a222c2ff87b10f86182c30888f10b0a186c25484b111e221243f488e90fce238447385f5019603543c8817b03560aec1738b2d16e209e414182970d262e0c096809103c608640c74b718bfe1edc39c87bb0dae1ec452a85d10b92028459c8131025e29fc21f86858e82196c15b844d0d092ce60af8b830d6a16cc3994b2d8bfe1edc39c87b1141e1eec33987af151e2a040838047009a2c7414181f50a5e2db429985d913e22fcc3df4b1d8ba2172421f87410e7e1cf432d873301be16cc3374b098bea18441a9865109fa07122a8c5510a69071654589350ffa24143fd830b052a0d4c30585ff14ca2e1c51287af0f761ec43db895910aa054c4da86d70f861ce45c0861d0c3e198c34385770b1a162c2bd86c30e66225c2468491038a06f45eb80cb01aa0fcc0bd821f034a063c0e1801e95170c2c14a860b0bfe2e1c51287bb0f621edc0a989b50ce626c43e187391702187430f858b0af612a45d5887396be2e544f847f791261f6c44689f08ea71d4c29c447d9282244440389f0839311f40c181c910d10e2e2fd89bb06b9083623d850e839307243158882839321dc44181c910d618ec44241c9903a220c442863910f6055c545820d039217ac43c420d8bfe1eec4da820d0ce6055c0838a9b0f6226c45b587b90eee1ebc3c489bf10da1f5c43986870d16199c3b78b7b0716012421b8add0a1212ac27487330892038c3fb82b50a421e9a1c5c6630d921c943438b6b13ba0e2c0018021055e0c6c074845f08c60b141d585d9095607643998b018b621512545c5ff0f6e1ce45708a528717198c4ee869b0002008450280f0841b0a145d041c981ce2a020c1c1c908fa060c46e838b041920a63b1865b0fb3011c54547638326071c0fb46f7858a245c163458f8d7e0692106c83d11ee262c10685ff0f5e26fc5fd8adb15022304099857d855e0b1a106c83d12be083414b828304f223dc4c585ff0f721cbc3d889b10f5e26fc4a6891d16e21bdc169837512ea230418c82af058a287c16381f312d6245c59084ef08f61444498842f167108364af883d131617fc3db87390f62283c4d887bb0ce61b5c3d7820d12ea23dc41e895f0ec625d447b89bf107a253448e881312be1f644518adb11820abc580857d0b1e20a2580c815129e024c0268b09146a040c048837501d209b44b584ef0c692b6e19d8ada8b1f0c641928c0306e515f633186870cde1c7c39e8b830b1e2a3c083843f008e17441cb857d08be112c39947d9902a253c29382a706ea0c6419d88c1055e2cb23b1c9bf102a253c4a6891d10262e24451852701260a9c1ba83190676230415782c7058a295448b46938102019459782b907d20fd43ec452796122c02106c5ff0f6226c45b587b70e721a4c4c5894d123a1d8c5f6897d041a157c2d985c90afa228c0de852695b70b4c1b94a8982a6198a1c5c47d03060e2c4af440d881a018225ac4f109da02440328b2e871720f446e8353129a247440985f513160e2c4be84b517d2228a25ac5ff0f7626d458e8a8887170e2c14a85ff0f761b5c56d84b514ab011c0ce81fc896b0a545c385ff0f6226c43dd86d7096a014c53f8b3b071a07ec0ca845f0396295225ac5ff0f7619cc5dd8295170e1edc39c87b1141e26c436b89b50f5e1bcc25a8b6d16e607da25ac295032a12d41eb844b08be082429585c9174a2f940fd4adb871617fc3dd867317762e1c3db87390f62283c4d886d7136a1ebc3338b7b18022b6c225819d03892dee2ea860d0c1e2e7439d4adb8bfe)) (q (ReplayFast.packedGroup 6 0x26c4339887296271cd428d865a952f1f4c42589f0951717742268b1291cf2a2c2c6888b0b0a23c40de85f517a623e2342c1c9000a1a1234bc06b165d1a162ff87b10f86182c30e830b0c3612c425484ad11de21243f388e111ce1edc39c87af0eae061c60580cb01aa1e440bd868505062e0c098813511f229fc52688e511da0836277820c800b001441188d103921a5c54b85ff0f621f0c4d88b8916452a5e5f485ff0c3215ec2c2858b0d262a5a5f4c5ff0f621f0c4d88b89179f2b5c30d4b89895a2a5e46a864111bd1a5e34b80050392161454b88d696130a1c559c15706c52a5e2fa86110c9a16345f488888d132314187868911111a5e00288d10392231441185ff0f6e1ce43d887c30f7626d446688c70fc60a542e486970e0f029430e862306c60d7430386090962053413289f08d2f17fc3d889b10d2e185e2ea861708b91a5e462830f111218442fa865109fa193441185ff0f621f0c46688c70fc6186c60884a90bda229c173869716a2235a34bc5ff0f6e1ce414a85c90ba21ec45078b730bfe1eec36b829514aa1ec450786730f5e26fc5dd86970e761ccc332873f01c229fc21f469797762db42d98a751652040c1ab81f1059500160e4800510621a5c38385fe8e6f283c4d88393033a2a5a383c7b10f86182c39b87070c3d29e60bd821305e91cde3d889b1061a207c39b87e98aee18642c28837037a1fa239bc60b0f621f0c30d8707895a20d4320883e8d2f17fc412830b0f7626d42fa8611052a19341ae831b0bda2082348c2af14ed1a260de8b70892f205c49089f08303200c48689f0814b0a4c02fc15306c500160e48b09000a23ac0c0860b0bfe1ec43e1861d0b1a225c2c28959037a15ec2c585770c3e1eec33986d70f5e1bcc4df87b9126a24143fd8855180a22d41578a8d00be1a5c15780a5094e1ae460b814f020d08260a780e50209060618688eb0c1618441048959180a22d42fc87af0f761ee436b86730d22162c2bd86190d2e1ddc4df82af126a24143fd85f509fa2cf432580f1029e1ae434481c7059203f45d181f90b8a060428284970f4d1a2659e8935120a1fec08681030aa303a42f5895488a71fec0e781cb12b6241c2a88a79124d0436157804701fa1964229810d0d111ae61578c1713e20a0c0e581fa81e326fc1578935120a1fec283850b020e03c42e28c17038e125c0fb81810f4d1a46475830d180a22d42fc87b70e721ec43e187bb0ce61ebc49a89050ff6182c308861b0d221a5c195c5f90f621f0c305861b0f6e1ce43dd86730f5e26fc1578b3d095e129c60b832b020d1a4634b83e1137e0abc49a87fb0bea13f459e864b0a42053c28185c70ba216cc2b286670f4e1a7c07080e90d211a7e08181f3059114861f089bf055e24d448287fb1502041c07880e101d2039402385210dee1e9c19286670d21082647582090d2f255c320896088fb1cdc25942098b0a24d448287fb0c1617d430884fd0c9617fc3dd87b10f6e19cc50787c30e722cf45b9861b095e129c10480f10657053c28189f105061742078c5ff0f7619cc083804701e108262ff87b1141e2dcc3dd8673167a1edc39c86d70f5e1bcc49a89050ff62db428c819d0a5a03c40a785030b8e17441048569176a07d403e82b702061c1c07080b906560bf2078c5ff0f7619cc3d789bf126a24143fd8ab3179d001630586110bfe1ec43e18c1108fa299430e861f0b1a15ec25684a90bea2ce45c48c1b17e617fc3d889b1172a1cc438d873b0d621a7c59c87bb0ce61b5c3d786f3180a1a5c60680050002011c5cf801f0206117c50281310bba03c408882c305ed001636386b90bfe1ec44d88b950f7619cc5af80050cc930360bd8c148d2f0a5c34b40058bfe1ec44d887bb0dae001422681a508be30341cb82971675306e2ff87bb0ce62d7c3d889b10f5e1bcc4df8a8f1502041c5f98c19808e2e5439d87310d3e1c6c1cb845f140a17742268c1701e204e409bc13705ed305e02680470dee0c9c19289f0982b2ec43208c1390c62fd60658be581aa1dc25d8c859174f032c06a80189713222c5f4864c96732e244784b2d809a040a0c3c5ff0f621f0c305861b09521edc39c8b8713622e546088b2d030d2c762c2857b0d25196615786f7064e196c32c46938f721ddc5f287b113621eec3398b3d1762053c5d3447d861a182c2ff87b10f863044349847d0a4a2c745fa8c05167130462588c0f8b16186a59cc5ff0f6226c45ca860b17e60c3459c857b0c32118c22e85dd089611342ff87bb0ce62d7c36b873b0e621ae438d8c0d17f7013414b810317462fdc5cf8bfa981b17fc3dd86d70d2e057c5fb813114fd2ce62ff87b113622e543dd867316be1edc39c87c30dae182c30d8b870952302c34b8b390ba21a143998ba30e7e014c21f4c0b852e302605085d0967317fc3db8739170e1a5c15ac5ff0f6e1ce45c387bb0ce62d7c3d786f30b921a1459c8569056a301e099812f05f91a5e3dd867316be1ebc4df8283170604cc098810303e60b2c34b88b8980b0b4c601c2bb180307040de81af17ff1d84065884297eb14942ff87b10f86182c256814f02aa186c2c5857b174f1ee43bb8be50f6226c45e187bb0ce62d7c2318b6b174d2f9620f84230a092e9e3dd86d713e21cc41418ba70e362fda58ec5250bfe1ee43bb87b113621eec3398b1d0b16) (ReplayFast.packedGroup 6 0x1afc14a8a65144a0d740a689f1119209840bd801f01e1061e01688d10bfe1ec44d880050392061c30b882311a20cac2298888890314645ae44538bfe1edc39c87b10f861ebc3ab858d0516186c2e884ad085e235428888df07bf136c56d84ef0902229a195c8d110460d4c46787e50d0a229c2ff87b10f86304411689b1119a231c18886fd0dfe0cac30c857b17da1982195c743065617fc3d887c318221edc39c87bb0ce61ebc4df88cd118e1f8c30d84a907c60ad451e868b07be039421f8103150217440f9813305950f6615987a6865717fc3d887c3182212b458e8b16830f00b40e488c5061e222442388d10bfe1ec44d881870c2e00b446885ff0f6e1ce446282950ba210bc3d887c30f7626d43d78757119a231c00281c91822186c25684a911aa144428a832b0e661c0c39f84db11aa208c46888cf0fca17d446f84ef096a234c2458251163e29341da80e7087e0cb45c7432b919e157c46f84f109da1a5c56a41878b0a1a2446b412f86e60de41538a3481e306940fb402d8392001401680f11062061c417882d104e1f4430589a70b1615ec2c6881f0d0a208415785f90f5e1ec43db89bf0de61f0c39c884d0c3e206c25684a9106a0f8c5db812f0dba29e20c3c18710610836098813b0a0d061e186881f0bf21ec44d887e90c1620bc3e8830d103e1a1441085f90f621f0c60887af137e21343db8739141e26c437982af103620b4413861b17722c5c2548835025e0b1c16281c3041a1cec35886df04260bf45d08186841b20bc3e88685104204bc37982af0656083404982970a4e20fa195c2af174203b42b4883f1066171c2778b26841b1bcc40d882d0f9e209c34586870d5e2ddc41b81bd176e063c10382fd030f02e4088412f905e1f4418c8375107e09e4153852681e320c4412830b0c1617fc3d887c30c3e12c4254861d13621eec36b89b50f5e1bcc078410d863e04bc1af40f18aee20941858b81105a1f3c413860b052a29942bd858d06c60d7441b873b103e0c7c0de86b10dbe199c04c87531746084c545402d800a07240168187041a24dc3fe858d112e1a1445a858512b206f42c5857b0bfe1eec33986d70f5e26fc305832b01e204340268297020607ec07481cf12aa17bc4ad410d91ce0abc1a98935120a1fec1ec810d17062f9c0e5801e821b040407489550bd62582078c5ff0f5e26fc47382af0aee1ee439787bb0ce61b5c49a89050ff62cf435c80f1021a09e434f837501d203f418c84530589043659e88e7055e1cbc49a89050ff61584086810303f603a422945619746071c07e82c881e317fc3d787bb0dae19cc3dc877701e22582195c58d112e162c2bd85ff0f6e1ce43dd86730dae1ebc37989bf0f6224d43fe8937120a1fec30c832b12ae158404982970a4e25822b0c32b11ce0abc1a9860b0d72124424a83d90d760bdc2b0832517050cae47384a7167a1ae2106c5ff0f5e26fc49b87fd0f621f0c305861d061a225c34288b511ce0abc42a861b0f6e1ce43dd86730dae0d4c49a89050ff60cac4ab8a3d041a0f642e8842f07fa144423e84910d7615845c18251096a25822b0c1070202011c0708659122e15821ecc35304f22a341ba81070632011c37b420d947a0f841ec82b5096608343b34a3d809a302c083420d8d1608340728521808e040a195c9370ffa17fc3d887c30c16187418688970d0a22d4157861b0f6e1ce43dd86730f5e26fc49a89050ff6129c59e832b056a148413c869f06ea039407080e90632198c34584550d5e044451e45218bfe1eec3398b3d0f6e1ce43d785d10a0614844b04a8d85061a7c0728b828d0b0b4c19c4187805a07240c388ea838b0354599418786162f1c0e2402d83920014342802d030d250615b844d0d751a4e131825903ed0e5e0d281f8805b162c2c685850af615dc1a985ff0f6226c43dd86730dae1ebc379860b16be2e54016869308ba118c2ee844b089a0e244a08731072e1c6c5fd4941912625040de8538872f118c39983e30e621ad436e871b17ae057c03b83df180e0e5c0018212805b17fc3d889b1172a162c2c685850af615dc1a987b70e721eec33986d70f5e1d5c37989bf0c16186425684a9005a0f8c3308be90dba1b14357807300e2013414b8ba303fa084c0d28a8b173e117a016c423127a21445d58893128225446068b1f04f206f429c8535055e24e45468a87005a01741e48b2097d32e545af873317d22ff435a845f02be1774099812f825e0bda60ac5b70b9d2ff65ca87330d6a2d7c5f48bfd008e057c0988102981b250460288b097fb2e545af87330e622fa435a871b02be0f7c1cb4be7855e01ec5f34bf38a3214b25f3c3250ded239e15780e517f90f7e53f8131151d08361ef83dd055e239a0c3c353041a17fc3db8739170e1ec43e1860b0c3612c425484ad13621eec33987af0f121d5c5ca81870e661cc45f38c0b0e461ad439f87950e36057c03b81350262293453f8103075610fc02385c70ba20e5c2db81f308be2fae2ec85488b1f194c2c748e7864e1bda15ac28317d508361ef85ff0f6e1ce45c387b10f86182c30d84b1095212b41a987bb0ce61ebc3ab89bf16be061c60582b504f20a0c1ba837917060c641698135026229fc0818a4d03e60b2c46188b9116e083445746858392239c3424be9820e04045478c1897a7032c06a870a9713)))) (q (q (ReplayFast.packedGroup 6 0x254440b8921070e0b24165832106461804353866d03f2121602684848c03040c5dd8485808e30c21c3c5e116a6178c4c285e512da32843028c95126632744b080e910320e1c37486ef13621aa43a38a0515fe04040818a9b163e0e24251814b008a25dc26d84850a1e18041e846058bc2180e44285e11926218a207ca1f0de2177a01ec5e1007a22140c8877e807b178443185e116a6178c4c285e512da328464a8933007a25fc0c886030a6e0e741c481cf193a2584074844912a2205c49082bb01960b843b888f902f61a7c22f840f008e1d2c3aa81a5137e19cc35f8c510ca5103e0c981990d3e117c026874b0eaa26fc3398c510596195c3f2403d832200f430282ba807b17842f18985193a25845a985e512da328464a893303da180c074844910320e1c541852501f6103c022803d0d3e02b457e46038322180c15d4ca18bc22aa264fc221060d327606b8c9b8bc2218a64cc59b0c510ef621b83bc992f29f40804c95839e160200ac953002e00543b841458b8a0512649c2e51923032c5058be4991f0cc4183818b04512f9e3ab878917ce11c2646c5f3018d09fe2c4827f0b91322e2cb86289913161430d4c87806214da642c38d0a4d309e6268c26990700c402e4c7190b603546384c8181b21dea63fca0b019603543ae4c7d81ae214a63dc37906e20cf46214c7587d631d2630c6210f8e0d0c3c0868897d7033406c87a28d73161435c8c60879f2fac23840f9808a0f3a063c0c701f131b65058c6c98f306a40db877098ef071442a4c7587ea13623a1c74310a931ce1c48a0498d700846354c718ef2032c42d4c6f908a032c15d81a90cb131b65db881a98d702744ee4c6991d60a3c44b4c6788ce03341c24c658f22032c4244c638b0a20da630c58514ad317e3c78c5d819621521d2c28f1085051659885c30ad903e60a280f8805300a41d249b390a626ca62dc5fb0f621f0c4d884ad15b22f3c2ea8b7101e109d61388275031d31662cf8a489557106c5554c57835e0aea62aca77143e20e2629c5eb0f19314607082b3189f07c41644c4d8c0e15fc30e4c4b8bb6311662285fc962714645894c498bae1872623c6530e360e52622c9a10a5d08160e18204988705ac0b080909883026c04e85d09847308c30e4c3f813a02642844c3d97d611b208ac115094130ee4f4854a9873181c2c1861c94471f0c4d884ad14462b623f7c2990b161fba61bc3a908e530d63b584e48cbb072c0e3865c83e307c40814c3385c20aea2c0c0e9075230cc23885dd0bb20b242c0854898671d7c3ad86f10e5a0b242ed8548986323243434c2f8bba11c2616c0e907522bca615c43b13e103fe02680fe9853129c304861e984f187c30e8409094e1cd2612c4e109ba27c2611c5d30a5930361d48470866f05ac0b083371819308629685d30c3530762bd8c1c983f0a143f789f1183b181c30e4c1b87520f0260cc29506c5268e2e989a291b717f43e8c7d111b5305e187835c981b1b941b84c0b8cde19f40304c07886e14225fec9b5051e0d825fdc44908d92fde0fd804502111be634386f906292fa606e8474966310f45984be78bb215125eec0e9143e17742374bd98f1215125ebc1f5020d2f1e2ee86f6977310dc2e74ba18b1217225cfc4bf0c552e0620c862a96ef128c3154b3382d62c9e1548378964311bc3508100963b264c53a4afb914e182c4604a8d864605441af475386161d4a545c2e5133d29e6224844d0a9228f632b8723075527ce13789f29467045c18149f3831a08a24f6c5bf07791a3e01780da839b151c2a281cd0d1e0eaa2c0c72d0dd912062c08480889f113c22889ae93bf089c0c749d581ce038c32e49cb83360a2c2c48ae291930ac41598656905b0e5438e86768ffb03a455c82ca8fd327b431147e586460c8434347d18bc2237a3bac1cf03f51d9e35287748ea70c3c4448847057606ac464474397b20b62383c6b10b261ae64db87c90c391ac62c98b5c8d3f117c4ef81028d2f0e34344c52d0bb2116a2b1c2f701720bd417b856302221ac439d468583821d82016c85d01aa00b232cc84501aa1e4a1efc4ad07be186a309c43d02aa28ca2b2c5650f4d15862e885c9087a10d44f94527952a14b225ac4ad1395114e19383250cc50f7e3e3834308c5061e065885c830324f40c040f1895a2bba016c85d01961df2002c02d104600140e4818701e2234422988890bfe1ebc4df87570f621f0c3db87390b1a0f7a229c8d10bfe1ebc4df87570f621f0c3db873907be26c422985d50969114e46885ff0f621f0c30f84ad11aa211c46787e50f5e26fc3ab87b70e720f7c2bb8a6511ae06f422988df146a2f2c2934453854e27521efc8cd118e187431185d70c0e182446f84ad09622b6c46a83e3114e0f7c3cd8511085e171c2e885af050618d457d85b681e3072407885d5005a23442ff87b11362114c25ac61308b9114e01681c91046061c46885ff0f7626d446287b70e721ec43e188cd118e1f8c195c2950e0e1722078c02d11a2072441185ff0f621f0c0c3861f096212a430e87bb136a231405289b10dae233446387e301e2222414385830b2628941ae87d90e621cec0a6871b13e209840fd81f700a6064c5fb8bdc81e300b40e488d1104617fc3d887c3030e187c42384b1095218743dd89b5118a029436b88cd118e1f8c116857b0e62) (q (ReplayFast.packedGroup 6 0x20bc17f83ed07de0f944d9832b060200f44a58a2f03da1fe4047808d010a28cc06b89370bfe1ec406a81210f5a2254155858d06ea2e94256893f0c82254a195c30107da0fbc1f289b3146623a465f87b70e721ec43e187bb0dc626d414a8207145e23fc3fa841d07da023408e8a39112a16341878c3904761744311861d15660cac200860908f928e63fc808d010a32ca17fc03d129607b4047808506320bfc51c88e9055a1c5c14a8a2f07da0fbc1f28c17112a26cc08b8cab0246091a51cc33512a528be1f683ef08560f94216894f15d623a451786011472254a663c3690575323e6478302945f00f44a5894f15d623a465188b30bfe1ebc4df82af145e29dc4a385e912a528be215842d063228bc4a9424184820c02662c4a315c1323664682d09987128c57f4cc1894626b2575caeb194622ca575caeb12a532fe01e8c9c95d700f44a582950bf21eec36b8aeb032207dc0e785e9128d2bae1f783ed07ca0af41a9803d03da0aec57582e6997b19e402a4cbb819626ca65cc38d0b0a116c3a7c74f0c3532b66568a1f127532de2fd89bb13c132d60df81ad0eb932ce06a87ac9963073c16541b3836600ac1274caf8b262ad2242c485020532b653b85ef128d32ae0d581bb0eb91a3e3478bc09953066c55a4b15871a2c542fe4ca78e761c041884c2589460fb41f7842708560f9458b8c25127d3296305830d134d328e2f6895299430b544cf428d851a27c264ec5fb1295324e18c835c98a3055c4de4c3185aa0aea23ac475127530964d9816f0a212e1606680d90eb92e0615980e105912bae06789b294d3135c261801694730cd4517c63b0c69193616e8a0a89f70c3c25687e8860b0b945054245827204020efc26903d502ce10e824515d6091410e80110356091c182821d0356063c588824504ea0c1c0898a390166077c5c085e903d5077e3e688f88167091410e8307022628e458881df016606ac0c7827505b207aa059c1df145e091410e8307022628e4588824301ae2e141a98577043a0c1c0898611145e06ac123818f0cea09d405780b303d61f343268a69131217e43d88a0f184a13ec4bf4c2592c219244bb44fb8a22145427d847b12c2261454f893296a70b2c53cc0fd03f5077e2f481de83cf06741c98b5283bf29e40ef8245043a079c0d58675848e063c13482ac83cf079c53c808301020d3c58841e7843a079c0d5818e848728bc612824317921c62329c6530ce9309610e824515d5090e517821d048a2e141218c2512f9090e0088c31043a0c0451d8245069228e418c87cd06a228bc612821d11ee220c46082950bfa274c3d787bb0f6e052c4df89b50dae1ce41ae8c5115d62474409821d045a0ba40bd82431926067418a86fb0cb60acc637cc6f0589324e0fb8c6f8386063a628c24b048e15dc0c885d103fa10bc4e84c31835630c2623c6570e7e10fa618ca2f043a09141268bc9131530965e48aeb8356093253cc011043a091418281ab048d09161228b1083bf077c53c4a3980222bac1528a38970b06b413b824c86830a5443d42778b322e12122c21d002228bc0358065002e0ccc51d8307028e0d041a7827504ee09142ba4bc98b46166c00b4b858b42005a5c0c21d002209d41238305069d2d4e2c28532965f2e043144b0180a210e257cc4bf09a22d5a517c119145d2a662ab805c8fd70db400247078bfe1b4c59d40a981522c02324c4ad0b4f17dc5d287b08153032c15d8659031602a44618351866a0c02054c0cb0cb2315c45d8c6f10ce0aec06a8b53110e02a40b788b90e0e230a135caf90bed02a606582bb032231bc43380d516a6221c32c8c5711761924453858903160de41b9826b0556020405980a906a21c1c45c8b9111822bec2d3830d165e128c5c286210fd61f1c3c08a98965f2f245974b91899e18aa383c649114e1c1c4608b770bc222fc4d68ad18bd622da383c30d0b12182c3834649914e16243248c25117e19144608afb061a1c1e25687070bb22b42324c8a706a622e45c8864911822bec45f830d14c930964538c25061a230431d88c2984b1624461863b118212b44d18afb0e0d307e0938246978f089c1834bb7819619625dac11902550cc6256846281ff055407f4225866208941804ba593621f0c5e74b85897a13345ab4b53819606ac3c94b3182320c0a58cc6350bd613e2585c57106012c0606b88b495fb1644257862295d32c2c0ae4a838196282c5f04a79834e2ba2508c119094116b601c8a8287030e0453c454d83362842021c041008615322d3c5a707d616b23dfc37d0f7d2b5614c8c1e952f2e545c24145883e0512541cbab1749138e21184e28ac32eac2b04a798bb229e24fcc4251769121601a848493ab107c598491f8846309232ec0390cb9246e1c08bc6920f00dc4ea47dd80661f723f2c37d188d113e1c0844e892f254424b47ab90a22a5a0c1c1ed0305030615980c0802b166400a46ef8076241a09fc081027d071606b81c48d3f033c5db4605975a27e2301c895123518064678ad4882f252c48f43b3882e1eaa1c3c043076500560d68b18801b254c006801483d3112c2268665070d06360c681e8870f1ca439d83ab160100f62f086030bc200f447c8b530bc6261417082bb005e218c0658771035e06ac4bf89cb114900f62f08b53194217944b680e9007a178c4c28605039e) (ReplayFast.packedGroup 6 0x6ac0dd801894770a1c1b14a39819203443bd44278a0e109c2528732946b10845a44a2f806e00ec57987fe942f033c42f4a13819203443cc49b981ae25722b1c19103fa0a1c45281ab03761dc209bc1370ac513462688953817e005c4a949b7837e14e20b8c17102ca02424cdc93b10bd0e661cc853692a732ec3d1494f86420a141ae4779817e32ec00b877890a721044298864929705441b049478b0a216a260c62b165e18a443184c11149250e2af89f0927f130c26b8b569277130c26b8416926f165c29c43ef88ae0ecc1f74925817e32ec00b878c874332ec05f801700310e7e1d0839f07ee32ec00b838491ff32ec00b80bf0ef923a631d89ee8e930a545124475802e1d22020c4ad08e900fe01f804105a1233e4b78a9f12e122ce4ab84cf10a922564bb84cf10c521d6315859b09861ef2429c4c30b362d52417c139020906d60da85368c7b18f44dc898a8c7b18dc31e89748ff30a3c55947f584b627c23f7c50b091e13a2015c02b14d102ce01580b28fd700ac50947ad80562f2213bc02b04ed1dfe0158c7a848700ac121433780560cda3aec02b188504be015812e8e9f00ac5d9433980560ce2372c02b0dc9005e01580168dbf00ac50b45a5805628ea291c02b14690cce0158332812300ac04844d38056266a260c4c30b360032018c03108cd11e64db852c88eb1d3c56c442d88f226321e8c38907a110ae44b8b6112b110a64b2859f113107ce0f98104884f141c1fe850887df257c43084d309822f7a1d9c4d5097e13444d9402b805632fa046ccc50a1501b6251862c805702341d9842900da253c316802b0c550f9601089dc805700ac1f282e3105e01b44a788e911661eec33989530c7224fc0ab810101d217ac49d43e580560fbc1f2899f084d10a6036894f00560fbc1f282d5133e18b4213c2bb037216a220ec31b06b90ece1d9893709461ec44d88aff127617ac4a943b380da253c26a885285f7055c5644241813a173a0d9c15905320d8a047c6650e5101b603688e9011b214c01582dd18fd02162c28b1680db01b401e894a800f001c36281a080db021465188b300da250c2c288ff0fea10742fb89a70f761ec43db85d70ba6181c30489b5141e1f0c39c852d0766188c201832106462b544f88c0906c5021603683ef07ca18442d2830b061e233c44a8853005606c43fc808d010a032c06a87ad060e048c126406d86a600ac3fc808f011a0214213842b00da0c2c18782fb119e2254429894b133e06e463e80cb01aa0b5449b87ad18b60c1c180893f024a04841a786310a2101b6308802b11fe1fd420e83ef07ca328c45981b90852252c03688950b56163414785350bf6154c2ab87af0f761ec43db89a7128e24943c489b50f861ce42e986070c12305c1b186230ba2264c09983fd185501b6214894b036610b429187b10f861eec4da87af0eae00ac171882f194622cc0dc824100da15dc30e84750baa254c1c485e90bd614dc4a3893b0aae03a46068924848309e4100835d0a6a0c6412045238852327223ac7af0f6226fc4d887c30c3a175c4a985eb1276281450f893706322c445c2442d933e00aa0d9c1b3119d10a601581b90efd0bee015830f151622520d9c30b05f501b601587f9011a02141f2824f049206cc3d680cb00d900ae015887485f7328c45985fd0f621f0c3dd89b50f5e1bcc47f87f5083a182c157831b021a269c17d861e87db1bcc4da87c305ee0d74086861f092a2b521d9c585194622cc47f87f5083a17dc3d787bb0f6226fc4da8a0f0f860b1c1ae835f1846188c0988299050a100c4f842ff875211b217dc2f706ba12543f740f78b16188a015c0f7112a00ac4748aeb05fe28bc1f683ef07ca0bec18589b31472180217dc02b11d20a5401e894b194622cc2fc87bb136a0bfc1f683ef07ca0d7418c831b0606180207bc02b11d20a54517803d1296328c45985f90f6e1ce43d887c30f7626d447f87f5083a16341878c170c4617441b18c1d0c3a0c8419183fd014218244f8402b85fe00ac5048952817f03544d9402b945e00f44a585f90f621f0c0f683ed07de0f94467860b136600ac4a185850c36128c06b8937162e32cc49f402b95d628bc46783e507da0fbc4d9860b007a252c2fc87b10f8607b401585770c36128c06a875d18ae035c16f89370fd63092015caeb145e233c015830d112a32ac1f283ed07de26cc04780d7017e002c034822b049902fe49b8aeb195600f44a58ca30bf21ec44d88429011a10ac1f2875d18ae0b7c29a853901ee0e2402e8a05079211d2015cca31166233c1578a2f0c1600f44a585f90f621f0c3d789bf15d607b4047808507de10ac216861d0c3e15dc2c2858d0946250c44a8cb5005602fc00d875d18ae0b7c29c882f195a0c644a9863506d61fac4e780d7076500ae517858d112a2bac2c28943196a15dc04783ef02f61d74115802b049902fe517860b007a252c2fc87b10f8618742c5861f183a23fc3fa841d07da0fbc1f289b301ae24dc25487350cb628bc305803d1296328c45985f90f621f0c30e858d0b0a162c60e87af137e213415786f311fe107439d83e30dbe084c17d80bf01721e9c16481cf0a4528e651c8306996705bc067800495d70fb41f783e519752b1614a835c85ff0fbc1f683e51366033c1f6808d05fe2b12200c65d05910cae2c6861c85ff))) (q (q (ReplayFast.packedGroup 6 0xcb625885950fd101c603980710659365648c85e71155364e2ca8622974f2e9c43d4d91944a363e14780a4951717ac44c40a5814a095c5128a7d807a342a052ca7d15162dd4052813902021a943888c189b1b344462689f1096216443114d8b8bd62422664c60909523322052ca7d15162dd4052829506c61c3c38889b10f861a946888bbd983a03dc4394a8b9a162a2c1828bff01aa210a53ecbbd1b1502965dd8a7d0149362e51285fb0f761ec433989b10f861aac5ca8d2b9a2203dc56a4d27902e17ac3ff40f7896203da688c6091a55342668888a2983f086460f4cdb84ea0d3a520ccdb061e29023eacd0910790476147838a82370b8c0648a0b019e349c15d40f5801e00243d1403f85ae00fc06783030faa032450580d10236351c07a811c9b1330344184bd997b21eba6c3c2c5058e07540e98a748c87220416a86429b0b150c1654d8391020b54321885e817302e40804d818ae20c1a6a8c59b1aa135ce6b988769aff215c4228c9510b90e7e246839e8f33036406687989afb257406b885e98cf319c4af4d7b8a3a1512617c0e9185d35e606b8842985f26fc3ab8c2e9aef0c3c4434d759ad6225a633c0d710c130be6178a1e806300c46334c81819a32026b9c0d7108135c606b885c9adf035c42c4d6d91a235ae42a8d69816607123d6c7ad0c5900e601d80390a9134261858d088d9b1b343ce4d6782a60f926a3c30106060b544f982bb141600fc01780c507e527ce65082d513e60b42321c8811416190a54ec19b1539321e64384149993112c24c4b138722161c3444a139102284c41d4751999223f2146c35f06ba027c6a341e9889207a201ac27d0519007601a801c851b0c3c14644279732109a04ac41f0ea1007604a801c946b0e0c589400583da0012509c2e31425214e16b82ba883310644294553807628d20dac553036935962618b609993033c16b8cc89ac7328440f47d5819e1f526b0c03500721f5c14a81fa87ff17242e783ff087d1f5618182d70602032401f82bb01a2062c1f8811d011603d43ea89989abf23241634b8b971a2e2c4394d5d82a60a641b0499f85c6033c4cf884295af175456b4d5b9a7223625e4c035179109be137883c9ab312c42c8861a9aaf14d420a85a10b3202fa6aacc7f1071348e0a68d229aa734cc41b4d4d8b3635326a8c5a90ae20c1c0628cd48c0716743014d4f9722353a23accbb017e11d26a6ccbb017e036a317c8fd0c5e18ac6a686288c5f132c2d1862e9a9b166c6a64d4f8c5218ac59785971a9b12ec4d94d3990ba34e444f4d4b819602cc6a4c0d50f19351e09a8ae8951305345444be197c22182687cd0f114535162ed86f69a870df41c1852c9a2b34544434abb806a2c6c55d4d4180a607ea567c4a908962b3a55dc04d00a62aea69fc4bd099a327a69ecd3910b934ee4bc8c57005934e6059802c942f285c41d4d37851e2e8269ac19b047134ce067885a9a6312c43994d2f86fe0e0c2a24d2d88920bfa695c4a90c3d30ee61d85f69a5303443d24d27908206dc3bd4cbf837232fa692c51716b9348e0a986869a4304945e3424384862ec268fc1af0a69340e681889a83e707cc1654d059a0a235268ec129098600ac3d6821f0499346e2fd87bb1a3319cc54d4d17910e211468ac0cb01661962689c30f06163432541ca8310c1342e68588a09a232184687c0b317c3032c5f04bfd8bf62ff43dd4d0b9a16217a686c85f11421f44685c0b30c85342640d8823061e207c059869e974f0c145d34cfb89ae33ea64bcc9706c12e6e16a8a0b17612b5e5cd8ad69a0f054c2714d0590b2340e0598bb096eb210443280b301962dd2680c8c90ded007600e8c0a8f0b18ac64c893a8ce314cc3c2867108c50be640782f90d5528462618a1099ff282c34f4cfd8b4622b267dc59d0c5933e633d874499ef135c26188ac99eb10d44fc428d98720a32679c047020d296622687a6900b112c226811089b318ac59784d880d302cc40283a1193e296403483f2976b130c5da44d9960a1362678c39108c533be25584350a1533b626b86538b4618b206fc9dd00ae037c3294ceb8cae19dc02b4cc5880633122aac5550a6933a606480d10ee130563ca8c1499cf26f442f4ce5819e210a480c589086e2402671c0cf0ef533860ac83610146142a63ec2e3141631f266fc2e314162baa509ca0b142528e61718a3899bb28b45d84c3d875230f250dca1b11e533561808cd5060d336e451830b11113366159865c99af112422680ee99ab051c08e4c9f822e327c65d41bf96c2130c26b8069037e296405f4be9839e152c4ec83a717d1292e0e78a4a946306ac5184cd3810201ba298c19d0a6107060d781c10f31334600f8054999f06bc0e0877c999b098c1624ccb806e00e41654cc981920344516877a811f023c1d64cc5881214ca3a8c0a115d111e63a885d308f132b604f8cac8a630e4c298406d80da141a65fc1c1035e1da265ac3bf0d7b1af43db49e993d217da659c5170d6132b60518508995706a40db8018994703240688018993b06a40db878e98ff033c42e4c7d819203443c74a39941628e263dc26b1499310e0678848985707040d78018984b033c42c4c0d819e2152604c0cf14b509be0678860831b09bc0c64bc981322ba25d9c4d700192e161d4884e969300dc01d847295d70324068879094d3) (ReplayFast.packedGroup 6 0xd543ff830306ae17fc3dd86730f721ddc53387b70e722eac3558321064621643ef86f894cf17fc3db873906aa2eac1ab87bb0ce61aac3dc87770f6226c436b87af02162114425885906420c8c06087df0cc620a435586670ee6115c07d80c514ce006c06d47ff88ae1f4426c863710bd1e7e3cf85ed0ffd2a263d08d368fff0c6400e83dd0d420d542f585e10bd21ffc484896311a622dc4b4896706060c8c2fd87b10f6e26c439c812516d62b842b04a67820e2dac4ee84e9180d1f7e21e808d14a502963ef88b10fc20c64181811306021964092822315c2024404985ff177e299c05287b694570d4c07d81ed19e60b9c15d8191172a2eec32e8ab08d4318e42f58b9110ad0f7651586a0803b0f7400e8a888ae70a3c213c8431942210200ec5ed003905e648f8426803b007423481790c7217ec1ea87af0f761ec43ab89b50ce626c45178b89156615cc5c484690bf61ebc3ab8a2f0f7619cc3d883d500c20c840748b1f15362a2a559c5fb0f7619cc5ac893f93b621122b9c8b11172055c55982570d0e15cc0718a9a8ae7032c45580d50f2605ec0838a050042195a0bcc01d063215cc2f4893f063603a4572862b165e18a42618c7b09b618d42b785bd02f21802572c45709b2211a49fc8b902ae17ec5bb87b90eee141c42284db127e18d249dc0e918f515ce00e8319172217a42fd87af0eae211418d8b1f09b6211c31a830104e715cc13985bc803b17b418c8bbd17ca18dc31c88bf12e60c6c19083230fa20c04103885f166200741138b62803b217c0ab89491276105c31683f919da15dc45087f9051e1c3c57286e1003a08ea5f2c3190bc222fc18d87d106022cbc3158629160a15c420b4bbd81d2178445f493f8c5618a42b7893e95130f74515ca2b0bda2a225c4c15305322892545c9b109c52a2603088c101d20c8c1908813151213f42fd87bb0f6231ec33989b11a0e0402544c061118203a468d89749457018438c43dd87ba1e7e18d879e942318e45c849f5952224da3fbc19b03ed1a860308bf88b9b21842668974884b13cc50843dd87ba107e2f588d2842301f436e868b0ede198c33c810716d605142748211180e000c02b43dd8bda0f7418c85eb12c622dc19083230602081c20f85e112d1107e0ab89390ffe1d2451285fb05321ebc3dd87b10f7219cc4d88777028b1a2c3b78b6b020e2e542748509180e2774010845f0baa17640a243dd80c20c642f5896b0c722cbc314862b060215c41ee407980f2252217cc80302ae0be21eec4bb12490f6e2348a2f0d422d7a122c13304890f5609c813d18f5017e304860700bd01ee0a5874880c3018403d83db11be0c7418f85fb11be0c2c4908951102e0f521edc5ed00f617ac2fd87af0eae28bc1ed830b0c160c7418f831b16fe22c41ea43db80f617ac2fd87af0eae28bc3dd867300c2233446388a711a60c8419180e907aa0d5c08043d58f761ec44da87c31a22307407b805f93e22b5402f407b80f6082e01e898880f701843e8831b007a01d62f688be80c3018403a803d129101d6030831900e901e649e815704162e6203ac3dd07b60f5403d807900ea109420f85cd0fee21445888bd28b9b0a3c2c68a2b0b991fa61358bfa8f93127c4fa43e1914a218c196c0b317e901c606a8aff0f190186030830f06320f8418c8061065a1c24519830f00e10cb618c806106ae0cb4074830f150229f2196c30f0659179658885eb1a91018618c85e507c20c642f280610e1228cc038c0710bda221a384c5ed108901c658885ed0cb101860308071064219f62fd87b10f8634444d887bb0ce6054c0a68bbc8bcb0184038835902ae054c0a682e90bca11a42fd87af0f621d5c3e18a2f1a2230e427d87e914ce09742fd87b10f8613ec61c8d110f761b8c0a98709124219f2384c1530bda17ec3d887c309f630e468887bb0dc622ac33e45e580c201c41ac815306320c0410385e512421c222f2c5e50f3f17ac2f688b68e1317ec3dd87b10dc61f0c6888c3909f619f639d86830b1a008a2f2c06100e2054c0a683210bf61ec43e18d11187213ec24b85eb12121ffc4f844fb8962364a030c06114f9101e01e88a0865b0cb41f0c8a510c62c445198be4865b2a2c58885eb10ae28cc6a4406180e20d640a9814d05d20cb42c683e114ce101c6888c3901ee365412e8060880f16343e480a58e7202921f0c03d101d0186398867d00461b843cf80a4804708ec11c802300c10cb6038835902ae054c0a6831906420cb41f08d11187203dc3f4875f17121d621f0c4690642055c0a9814d0f821d5c58f8a2f0d161dbc27283d707c20c840a987c10f961f1c3ab867306862e2c58f432d82a605346938a891a46349c2c6870906060c040858207065a101c6888c3901ee1cca203c0030b1a1f2c3e386e3068608ec60584b1080e118a196c32d1a2230e46988622865b1f043e580c10dc6196c11d80230471029613285c880e302946c88d8f06c61c3438787570dc21f0c6888c39065a163427d85e50fd20ba418c8301040e365411d82390e76008c03847e986462c7c07484e515e61dac1bf87328e13362c49045e586c61c3c37083190602081c11d823900460ba43f485e50e7601c6341870900e201822f2c9190bca24223f4c3630e1e1b8418c87110d4a0c8419187e89b2f17ac4b447e98602081c11d801d020d)) (q (ReplayFast.packedGroup 6 0x22841af828f0e1a1c4c38a89bf0eae1ce43bb85070bd617a44b48981132213742b044e5804618e45c884e50ad700f442f44e5804618e45c8801d0bf61eec4da84e500c215cc1ae44e5804618e45c887d30c22211408e84e38bd6215a25ac38d190a189c2314495809e01246c34023807a008a207c589153910260748a1f13220b2c07f8cd887f31b9c50f43dd8e1a2b121eac28f0b1a0d74386870f137e1f0c6248a1e8717273430e42f7803a0182177cb9b10f50bae0a582f280c30a541c540238bda008c0308813130e047446042538c1a183c56b411d81d200742fd8c7b0f5e1eec3d889bf136a26c4165835f06ba09540a6815302ae138a030c02308d2007403085fb0f5e1eec3d88757136a1f0c517835f06ba34440a6815302ae047445588b11a5504762348757145e26fc0748c2f163e0b2c21084e504aa1fb2030c023089200744a48919101e22fc030860b055e287c20786e9137e1bd43e1870d05ea344430f835f06ba2e4c129856b0962054c4f84061901e24644a4801d0fa2018458f82ef023a175c50f86e9137e1f0c38682ea823b047430e42ef8b1a343208ec2ef003a1f2c08e89b51ab90bbe00e8157096a0d7c2eb89c0823b03a400e87c10f9626fc4da82cb06be0d740a682550cce1dcc56784e480f701ec1804061901e24644a4801d0ebe1d644da87c306be0d740a680611a1501ee31a85e904e5008e011807b1026253448e898711820446157801d0bf61ebc3dd87b1137e1bcc4da89b1058e0b14473835f06ba038412a81531a46199c3568b7b05ee0444402849508b903de10082e680f7008c305801d0bd624e44848969116e17ec15787af0f6226fc37987c3058e344430e861f081204da011c01d05de01ec08e8577004621844c385fb0f7626d41ae828f1a1d008e00e8023117e03dc4224023804600742fd87af0f761ec43db89bf136a19cc4d887c30e720d7c1ae8d110c4618740a681530962175c30382c504aa2e1c43942ef803a23743e888c70fc623342fd87bb0f6226d43e182eb86be0d740a68d2a823b0bac03d40f7823a3452011c01d1022252448c880f0b4a024c685828f0b1a0d74386870f137e1b843e18d1101ee307430e873b0bae1a0c16382c5004603943fa42eb95a2365c00e85fb0f5e1eec3d889bf136a1f0c665835f06ba053417588611096214469542eb803a365c2fd87bb136a0d7413c82eb102a169414782951146275c5ba42eb803a365c2fd87bb136a0d741af8157029a1ebc4df8ccb0f621f0c1758079121a018468142eb803a1eec4da835d04f20d7c0a6814b0f5e26fc66587b10f8617ac49c890910021694030889901660354032878d133a34fc095407b80f60074430885f10a217ec67387bb136a0d74142867c80f72b4451985e5003a01ec1af835d029a0bac2fd87af0f6226fc3e18ccb051e228c44688931a550bae14788a080f71c444f585fb1b2d018627d8d110069007601e801d10c626241ee807b0bf61ebc224806113160fe42d188df05de0c2417587a7114a0f542cf897f0a2e17c44c245a390c61ffc442831916621a842bb8b0b0be200344c28cfb0b4625fc65488a48d43218c3ef862c87f301ec1ab835500c200744c5893f0d4e18b203dc03d00f50f56660862c80f70f7400e898908d201844c5831908ae03ec43186a10bf61eec37183d50c4a0fe43fc87ff110a01ec0e447ff85aa32423fcc57706060c045858b31018e081c00689f319f6168c442897f114a0a5469a43d587ba007443185fb0f721ddc1ea8061131624844a888170f3e18b40ab84a309ae130c51289fd0a0e142c006825709ba028c1fd89428d43018400e898b172218ac597862912ee130c2fd800d0f76166c4da87f911490f7601e801d10c61ffc1ab835507ba24fc00e86a0927f00744c4857700c2262c4a8831911860c6c19083230bf6237c3d787bb0f621edc1818b31161619cc4d88a0f0e72042c00680c119f628ac4bf85d109b2041c63585268fff00f400e806113160f744b685f307f3218c4c4857712a2205c18c88c306360c8419185fb11be1eec59886e306022c2c103800d07f233ec2d1897f114a0a3c5c482390476067c60543dd807a0f723efc3190fbd1a9e00e831911860c6c46f86a706051f7e092830287bb0f741a9801d0fbe13f432747df803a01844c5879f912a18b2353c12510c50f7600e83dd0d4317cc4b6462f8612130226cc5fd134232121eec01d11860c6c46f806113160c6422b862f0606136408c8b2f07ba18a2317c01d00c2262c5c8886287bb2c2c00640a591aa0c6c45c401d8d42007401e80a506ae217c2fd87bb0ce617b449f41798c7218ba052c01d07ba1a84224846906ae1a9c1ea85fb0f5e1ee43db87570eee1ce4517879f173233bc2f685e9014a0bbc175831d06362dfc3d388bd0a3a1f7c0bc8686814b17b400e86a10d4e17ec1ab87bb0ce602944ed88a6814b17b400e83570d4e1a842fd83dd06321e7c3dd867306aa28cc4ed80a48f3f17ec3dd867306ae28442f689db11711a9e01e86a70fa20c6c03a46f9887a142a353c319003a0f7401e880f123228444b986a108920d5c1aa83030bda17a445f8981064603a40928b2115362b8426e86a70e721582350c5ed0d4108d62e4823503ed1a863cf86a106362112350c79f108e1e7c422801d07ba0c6403086a10f3e) (ReplayFast.packedGroup 6 0x26ec46d40718bda01c2063c3030be6031c6a34071800601d4011801d00e2043c0a6815302ae0d6c5ac88450c72353c42d87d3109618a42bb8124821f01d400e89d300ea0ba4038810f003a2ff40a2884500f30a64142801d05e617d417c80790bf61ebc3dd87b10f7219cc4d88777020203940748210828b01c442c810f800601c403a801d08ae03ec31c862b0c522cbc25d8d4d074a274a038c00300ea008c00e8071029a054c0ab835b142222e408784c3166218c4315410f8bf61ec44d8810f09462bfc08ec5eb12c5043e401890d15c204944b78cfb16ce0e82038c00300462844174861100ea0074038822d0166035418a86fd01962f4c5db8243006617ec3dd89b50ce635741b08a9b050a0394345407180062844174861100ea00744e98023051e0a1414c889b0fb6224c18a88870dfa17ec34587bb01ca3462031c2011a3d000e011807100062184013c30b108d000e03888610bda01d401185fb0f721ddc3dd89b50f620c3c421801d004e000c5ac811d10b1009e42285fb0f761b5c33989b50f5e26fc3d88851109617d4011801d06a603ec173884116a22e3c42d873707b60acc1588027029a0d6c32e8b52804f2e3c1b0828114ea07ca001c023108a05140a9814d00ea17ec3d887c313621eec33987af137e21443e9884b05d2007400182cb058e040c2eb85db0bba0acc1588c1108ba117c2548619004226bc6af89f91a46096c2b6400380460d6c1878843036207b427e80750bf61edc39c87b113621ebc4df80e101d203f442b83e700060fe42e485b5041d000e011835b02a605342fd87b70e721ec44d887b910a21f4c425830f003a348c345866f0cfe1ab4360876f0e7a043c2738cc9000615ec2c587aa8007000c2e88125163610fc0d18063071e009a1f3c0e100460d6c0a9814d061e210c0d889b10fa6212c00e83e707e20fe65b8894687e326c42e485d1174a098c58d84a9058a0ac44fc43e781d2215c0a988510fa6212c00e8d231192361c107c5ef10b9051603a85fb0f7619cc08080e909c501c62f6807080d317ec3dc877719de0abc3d789bf058a0954473807d0d96198c50f87b113621eec3398b6b028a27c4107856900d10f962fe89c7143d094e3d789bf11ce01f43658663055e0b1c07082c50f6226c437981d900d2094c2d8853f0f4e112c5a1407180ea01c40118a4107ca230446e82af003a17ec3d789bf143e2fe2034c7250f5e26fc16380e1058a287c3d889b10f7619cc3c4865b03b2041c034802107562a542a243e580ea17d4011835301f60f94173875287cb07b403a80230616229c2fd87b113621eec33987af0eae26fc466822d003a17ac2f488d31ab60f9c0748a05185a05340a982cb020607541f241258bf61edc39c85d10f62283c4d887af137e13642938b1b02490f9e011830b00ea229c54080e9083d0f6e00e85fb0f5e1eec4df89b5171e1bda08ec11d06c10bde2ee82c4824b16b41c9843f058a232439f411d895a142c2e28ba480e301d408e8125016617ac2fd87b11362035406580190f4a12b4038412580ea008c51f85eb0bda17ec20481250f7603a468c41259aee230208ec075003a0f6c092822d016603540658b7506f61c2c3d282f707e20f9c1f985eb0bda17a44928b570bf634e4074811d0f5d0bde03a8023045a2dd42fa801d06a603ec2f682e709ca2d4415d85fb101206443d787bb0f6226fc33989b10e6e2eec48d86f708ba1864625412580ea17d4011845706a603ec1fc85eb0bda102417384e501960aec06a893b05ee136c0c58301060e18c4092849487b7008c2f585ed0bd2139426983db099a12f406a80cb024a0bdc5e3801689a707b403a801d045a02cc6a58d3917a603a449d85fb0f5e1eec3d889bf0eae19cc4d882cb185a04040818b8d140a07546b343db804617b427281ed004617ac20480e907f201d42fa801d08ae03ec06a80cb07b624ec17b84db02f6125431885fb06060c043d787bb0f62042c0898223185e030433989b101220dfc0818a05012600841db8cea892b17ac2de83470b4a134c24a45bd8bd20c0431a8227044616f217bc2f717c1183e159800689cb345c18788c0881325ac187889887f3003c0048011102a0bde187876080eb00f442f83f9110224644a482f7003a28444b98157052a0d843868711137e1d5c3528cf30bd625a4204807487f300f442f82f703da0074508864312e622fc0ab85eb12d203a42728d0b0fa20abc1fc44e581d200741478c9685ef1c64011803d1a2504462518ba48047008c088888505ee139225ac5fd0f6226c450784b48223008c08887ff10c5044601184e51242254440b801d118617ec3dd89b510c604441ae88df051e15aa2b9c8df0ad70cb445244e58046082a24ac5110a1e110c24542ef946a1cd40718725075a2bca08ec9bf196101a62fe87af0f7626fc3398495020d01862558cf080471394011801d16b226f42b5402389ca00742b9802300c231441774023803a314400e802300c21844486893d100622e443d811d022217ec4b188d50f7610944da835d051e226c67681b100d115ce2f685728bcb17245b985b50bc9168e6a28b5c8ae713942b980230c6e168c4b945e58cb626bc26f86628b470074011863702ae0d7c38886a51b2e276c45f4573804600f431485770c56128c00e89731232203c3c288bf02ae))))) (q (q (q (ReplayFast.packedGroup 6 0x33c002408590ba0d4c4a28915101a12b4042860b11b20c0c08987eb0b0a134c43f40c78c762612061c16f10b900be2bf818711b20cbc4068a6b060200bc06181e105a60aec65081b7018a2662061c02f0afe061c46c8a6b065e0b4c1688c8d01e616b4429402f830e23642bf832f06020b4c0c682d10576030c0c5802f0ef900fe01f83030602031c0c68c8c830f35c42bf81870c9a00b20c3c5e71302256c63f88390ac60ba42f9896710fe17ec3dd87b10ce626c457f84a30306052c08080dd030e15fc16982bb005e2034347877d0eba062450a45df835200b22b1c563178215fa2b1c60b0bbe0c3444f885d0196158a2efc5e7130217ec3d887c30c3a18bc2ef887e8c5f15fc55781b112f2164c44f45df8bce26040c385de8c4f0c3c2c98c228c1f35c44ad45df8ac6227c2368ccf12f111b623689aa8b7b18fc4c2457f8afe23ca2d6c0d103521df22bfc85d01ae033c4ad8003107115b62b680cf107115b647980030ad3035c4ad4563837606ac3be42db945a00b20eec2db03ba3232034c5f90f6e1ce43d887c30b1a30744d386230ba2182428180688a7f09dc29c44fb8dae26d41ae81f703fa04cc1308bc888db1f0c507819b03e5023e237846d01c6023a272c517156a17e43d787b1137e283c29680250c1e361a269c9a30baa181c30485f70f6226c450787c308b61ac43118391194d125624a88f701ae1924475449591ee12542c6888a89a30be43d8449581ae23ac47b8585092a23c225fccbd0f2d12560de8c5a8097073c1d48c3d02fa1ed42a584e10bb6147c28e899505920994075804a87cf0f9c29c4431934614ba20fcc3909f6344439a440f832606644d742ef8a32145c177440b893e2af2204c283052e1a2a025cb0113e21a1c218865700960f02200c2c9058a04e407743f987b6222a1fbc28f07eb17fc3d985d087e30fdc00b80bf19760e1423343ed852e07ea1f3c5a10b3222b21d2c517039e0e921edc59b19f90f5607484490f5e1d5c2388b1f0f7619cc4df82c9143e073c0e5813d165a154a1dec2af11ce10021d2c5df0de20b221c7c7830c350d6e14b828313e10cb6303857f0c350c5638f874085f326c43e18b2285330a6431540958b9217442da8094853312fc26842818b6235ea13ec45d0bb214ba12dcc431049094e113830084872584001883e847b1704537421187d20fd42d4420f85161fda0f9c59314e1074618d86908347286c478417f8616182c2fc87af0f760fb43d8417d875215220bcc133105d054e157831b143d0536190827d182d017e2f680230006257c44b830f120a1fec49a8353116a31a450c8ac9029a17ac4aa83d50bf60c843dd87b11a4626d437187c30db2017a0a2c85519da21d4314412581d225aa08ec5990a6901d6074885680e316144ac4023807a008c42f406d86fe0df41de88fa80d30ff423e40238006008c036806880bf30e42c686230c3a017c205823b047a05fc10b406d80060b9406582bb01ae3272034c0d710ed008e00189b8803b02cc6b281bf193e1dc2001c06d0bea000c011806911be0c2c4c5862f06a6193c0368003004601a446f830b1316218c00e845701f6133c03887ff110a0bac0e4407180da007403a82f300e101d600e8003118601a446f806d00460c2c4c584fd0612229443184cf16c225fc2ff87af137e239c3dd89b51aba1e7c2bb8921102e0d6c0924071800601a446f88c3055e01b4011830b131613f418488a510c6133c5b0897f0bfe1ebc4df801d058a239c3dd89b51aba1ec45078ced0f3e166c006848d1242254440b89d3050a1a1c129817d16f101a60018863000615ac00180710ffe2214036801d050e01a465b897680d3000c034898b00e21ffc442806d09fa0a1c3cf85770bfe1edc39c85d10f761b5c3d889b1003a0bcc0a9814d17ea2c6c08e897f00ea315a08ec287081e16b43fb40759316133c4bf8cfb16ce00341668b3080e3000c196800300da0074452807112ee055c5fe407180062294034898b00da17d44a8801d06a603ec27e84cf0f3e15dc2fd828f0f761ec43db89b50dae26c439c83611aba052c0a68071110a0b9c06582bb0ba217240c885630d262aea038c79f0aee230c490881701aa032c5fa812518f225fc67d8b67002e2cc45da8cd319b501a60018069004501b6001820a80d30c3c2b54003804601c4036800300ea05e45ac802311fa08b400e884710961f4c42885fb10b21eec17989b5084e0d846ae8069108904564e780650121043e27a811480db17b403640df941601e606a8bfe80db01c400180750bea008c00e835301f62844036814d02a6055c1ad88d51172243449e8803061217ec157889b0f5e1ec46768cdd137e26c450782e7058e0b140d880e100f2128c261845d08c60e8422583890abe24dc4b78b13072627c40e889ae80f3200c486862d16c215dc092896e80db01d40388003142204740a285fb0f721ddc5cc8cef003a1eec4da8361050a19cc3558d5d0f62283c4d88ced05e603540658101020e2e54036807900d21e4c0bd8b57172a3594261862d0aee22ec64285270726037a03cc01d0046043c03c88a680db2e642af859b171601b208ec00300ea01c4508801d11aa22e415785fb0f5e26fc50f811c828b0074011810f05e6221c44d87db111a224c44485fb0f7626d41b08d5d00d1043e184828f06c2) (q (ReplayFast.packedGroup 6 0xfac205c1c50ef50fae58f80e90a010f06008800f0012338a1b4cb0f0fc10d9625180f2865f27ec06b80110012003c3bd422b802e08aa16dc0c508150b4636685b68557004c3e4830284fb182c195426181320f02125c43d052e17420eec8e7167a21343778922831b12b42c28bce818f088460e8623095e1ccc5f7408586f20dcc153833280d70cbc0ee8a6a805f01a451d402d90ba15b403580c7010a0b844c082df107206344b882dd10fe17fc3db87390f761b5c33987af137e00bc45e8945122a202c016889f0b1a21741258b170ad1092e112843d05161f642c685c90bae181c37b82650495088630484a70c3500b6035818d010a0b844c089710bfe1ec43e1802d06d608842468609094e23fc30d85770b0a25e40de8a8710b90886110808505c200bc45e898105ba21fc2ff87af137e213469e88d8844308840c6808505c2260416f883912e20b7443f85ff0f6e1ce43dc8777005e22f44a2891510160984136c14f01ca2a02130c9d504c2162c399835b1829088604282e1130206344b886070af60b42016c08500d60da416f883905c226040c68971005e22f416e887f128a2454405855f130a18ec4c185fb0f5e1eec3db89bf0ce61b5c39c8221087a00b4125889f04fa2754473826c84fb202c48a8945005e22f404282df10720b7443f82e1130206344b8806b0abe261431d89830bf61ec43d789bf0f7619cc36b87b70e72088421e802d0496227c21b892d0f8626c430484a70c3615dc2c28979037a14e41c4839b08c2256a125c58d05161d8c2e487d90b6e29d43ca879d1abe0914333402d805e22f404282e1130201ac2fd87af137e0b7443f8369109a00b2110c02f117a0214170898100d6261431d89830bf61edc39c87af137e0b7443f8369044a227c1258221109a09b658688d88497021403589850c76260c1708981031a25c42fd87b90eee129c28284dd0495088604282dd10fe01ac4c2863b13060b844c0802f117a0b7c41c818d12e217ec3db8739044a227c3dc87770f5e26fc2af836b128a245440582610aee162c2c2873312f21e540de85b70492173c110835b11ce2362130c5c70ba216dc14b87950f3a1ccc33384af029e142a112c58d121d030e14587d8805b2364016830080d721740358261018623fc1368984818709f4130880d044a1d74061837484fb01ac130808506ca2cc418088ff005b089c016426180d600bc45e808505c2260416f8839031a25c413089830bf61edc39c87b10f861eec33987af0eae26fc16e887f128a2454406880b11b2182c473884d0656227c4c2827d05560dd413c86e505b6157c12580e901fe199c3ce85b71772173c2a987b513a90b6e47f8b4f09ea18d2155c02f117a021416f883905c226044c285fb0f7619cc0a585eb12ce03a4155427d805e22f404282df10720b844c088d9130a17ec3d789bf055e0c6450f824b8bd6259a035c98510ba0fa404282e11302063413089830bf61ec43e182db11b201ac305832b113d01ae0c683e910ba261416d83eb04fa0214035824b06ca0cf44e7424b84fa0fac42e806b0496261422c8634849709cc5a7824a88b31164042802f117a0b844c082dd10fe0b7c41c818d12e209844c185fb0f5e26fc1f4885d130a0b6c46c884d11ce09f43dc87770f62283c48a880d1016136c27b86e506ea2a1c0a58191037a141c2848979094e2db44ea432b861a0caa22cc085005e22f4170898105be20e42fd87af10ba26141f587bb0ce61d5c4b380e90556052c1ba8b4f0c6a136c58f856885b70d4419a8a0904e6044c58c427d84c221744c18577010a0b844c085fb0f6209f406b8ba512b509f60c6827d12e10b4658b860e84fb12b4307426d82322822130c08505be20e41708981005e22f416e887f122a202c3158629165e128c2bb85f90f761ec43db86d713621ce442e89ef0986256c47f88e30abe165c2cd8979113e0a2c10788290b92072c3cb85b682d3133c0b4418d805e22f404282df10720984074818c84c309b4042802f117a0b844c082dd10fe17e43dd86730f5e26fc16f8839128a24540c682ab04c209f450f42ab810a0b7c080883884c309b4042802f117a0b844c082dd10fe17e43dd86d70ce61ebc4df84fd05be20e41a98945122a202c13082c9055601cc141815f003e232435a426184c20aae5968b8284fb0b2c0e5848484db063401788bd010a0b7c41c82e1130217e40f0c0e50f7619cc3d78757137e04041228135131d021669d8085130217844c241b785161f642d14085836e02144c1862b010a031e0638982836f02144c180c7094602144c186290aee17dc3d889b1141e217415d84d5032209f44ad41898bb211720b4c6470c5502163078d55005e22f404285fd0f6226c450781b702d211642c2852682d312a425885fd0f6226c43d789bf03120c644a28915101605a435d82c70a36146407089af0726117a0b4c2af02d106de4d6818d92ce17ac4c241898c1605a646c80c3866a2612042cd3b0576177c04282db113d02160428169018625c20b4c87f005e22f40b48839033608b46b8895b010a16240c48371015e0aac13689850bd618d401e896709b624ec4c041899ae2256c0638983095a261431f8981030f17dc4d0843082d302140b4885c810b35c469d837306de031c4c180850b7a2602042c95b010a25c4320898481e7) (ReplayFast.packedGroup 6 0x143400944bb8a22004a25cc50f0025126628a801282eb05d4009416382c6004a0b3c1670025121e2758012890712f4009447f8976004a23dc4b9002505ce0b9801288ef11dc009444388fe004a21dc47b002510762438012881b110c00943a189e2004a1a0c4ed00250cae2778012862b13140094313899a004a178c4cb00250bb6264801282db05b4009429d899e004a135c4c7002508e631c8012836b1904009416f82de004a0c5c4830025060635e85fc814b09ac17f40139ade004a00cc30b0839004e0098d0512ee006430589570ada21ec009822d127a2434401803d12e60e1c2fc87af0f761ec43dc89bf136a1b5c4d887c3182221640c5896f0b7202944778c05019e06d445c88350c3e186c0e782af109a239c2bd82c505920bb4074818103f610241ad876f0896139c24c4181803215b443d804d001e0602052c01905d2255c2b6800306820c2c41a835d05ae02920dac01912ae12a42518013045a00f44b9818b12de15b443d85f90f621f0c42c860b18221eec33987af0f1226fc174893d1006301406788b9106a00140e782af109a239c0a582c919e6038453185470b622cdc0c0418b8032182c4ab856d10f617e43d887c31822283c3d78789127a243440185250b0a145c0f38acb036a2dcc30d89410a5a07a425487a70f7e0bc42d8869482170a9414e809081830a8c4e24077983e156a035c82903f60134331405f87f60e5418a843e80272ec400c803d12e6226c2c68c25106a004c495805f10f621642ff87b11362283c06b8957000623bc5578c8512dd017e0bd88590032226c01e8973184a20d42ff87b70e72089421d828b0b1a172402987bb0dae07ec13187070332064449e890d01ae255c00188ef178222e453a8a7e8027004c00c803d12e6226c308805f185632ac0c5896f10f611b41868a3f11aa23bc1a8897680bf0ed402f887b184a20d401e8859121a24f400c889b12e600bc47780d712ae0a2c2c685f90f6e1ce42e482250f761b5c3ec87b1136219cc3d789bf02f6200c5e088b91636003c0358b29020201cc03b80e113f101ae3ec80a1087e1d0439f88291a0223240708c4f0ca900be2fc87bb136a0a2c1878003005d017e060805f0aae25ba02fc85900321844035805e8183216461288350182017c4b78a1d12ae000c55788ee81830064308806b947e2ab4477405f803200f44b985f90f621f0c50787af03da05ec44d858d184a20d4308893d121a200c4d389770ba6182c303860911aa14b4297862301ae0094201895700be26bc4778a0900d6042c06088b8846f182c4d2832a81b7089c1f9401981b623bc4ba801912e618f42d288350006255c4f7885881b7216400c897312ea1914315801912e60b844ba8cdd11362e9c32284d709860e84314859712de036c45c89cb003201fc4b940db8032179c4b9401990b2006445c85ed12ed00662d6897509ae130c1d0855f0ada21ec00c828b0b4a20d46b78957094615fc401890d127a17f43d787bb0f6226fc37186d713621d8c3ec88e30cb61a0436d86fb01b606440cd89f512dd036e3ec8763156207f40e5804d122e0ef41898217046e103411c401990b2032c44d8a69113616942d68d6f12ea16ec00c8d1d01b516ee06a88588b4b15fc47782df0b4a226c5168ca28b4b15fc47785a512ea16b46b7822d12ee18145248b2f0b52033c63a45b998ae2ec22d2c2df0b4916b62bf88ef12ea2d144bb45a598ae328a2d1c9ff0bf915fe42c80cf0afd15b62b680fb05c633fc42c457f906a000c06b8956850b0a1419083608adb15b44778835000635bc4ab456d8c9a2ec22b4c333060510e60278438879f1d5c3c483ce810b004c10e80b319a900260048084822b002408a4031801200c20b8c00902e1158e00487ea8abb00243bf433780120cda2adc0090eb904be004812e8673002419c455980121b921c2c00907090fce00483f2876300241d8455380121b7a2a7c0090b49148e00485228a7b002451043a380120e8a199c0090665024600480908a7712b457b450183362c5227bc3ab154913d63bd87a30006035c3c744d3851617221c7c2dd06f1010e256838d0b0a010c2ea85d9071d00fe29e803e84e714f413941a38a7a068a253c53d16b5122e29e8d7e836b14f4467402d836a00b20efc53d03bd121629e8c5488f3153c016446194ba00b20f2c1e50059102e2dd802c878316e401643878bd200b21b4c5ef00590cbe2f8802c83d714f40f541698a7a0e1a07ac53d0ab5022629e8558810f14f42ae407f8bc600b2021c38d095a32e423c845a8023000c2054009801220442f08818801f12a45f6400980fe0224043832f0012003c008804318a61dc2021c011001e0024021879100061a7c3bd4043889211a422b83c106d217d40088009001e17ec3d787b70eae1ce43bd816f019e03d40748b1f08e2136c6608169102a1dc4320850f0a22122c1e583b506d21d5c58f84db0fe603a44df80110012003c3b886410a1e144421783c508c2171c2d780430c6a00b418c8d8488c30044004800f0aee16342c287610a76202204dcab1013607e222fc05314d91166110856087d72ad4012852c87830f042fd87b113620fac22c880087d70044004800f15fe102a1e0c011078203d42fd8009001e006422c83eb100111662f5881887d71eec33987af0eae0da40088009001e))) (q (q (ReplayFast.packedGroup 6 0x6da034c42100d1012e210804a88131084204441f8842107a1adc42106b50ef621083bc881f1084207417f884205fa277c4210bc913b621089ae89d710846c6428d88420a32274c421179100d6210803489cf108451a415b8842056a0f4c42103d10a6e210829a89a3108461344cf88422d32253c42115a911f6210865c826f108409b444f8842113a229c4210e09104e210890687d3108458e41cd884207321f1c42117c50f7e210845287bb10845c143db88421bda1c5c421152d0ce621089f0866f108423e42ef88422de2160c42110e50ab621083e284ef108439842698842198212ac4210e650946210873a847f1084333422b88421a2a103c4210d0d01f6210807c8403108433741df8842245a08fc4210e6904562108662821b108453d40e7884229d2071c42113b901fe045888e80ef176c160854880c7156c14f807680bb0cdc19c40418196035406783a3021a1e440d580070576108443580cb01aa1e4405988c5035605ec47080cf104a1f9c22b805d00c6038c10088f70c16044447a82d9115201fc2568041174a0f7c30d844d0dd21a8c1c487c711ce213459e853f0f021a1c47881e70cad01fe06580d50f2206ac06780b310d601740718457040223dc031811111ea0b640738129062622b410f8247031e077c03f411188ae17fc00281110f61038e03180cb01aa1e440d580e3005a0f6c08a40e3819603543c881ab01c5018e031811e840302cc68e81278c22072208fc8ed0bd623e2031c05d10d6032c06a8791016623140d580cf08ae11240318d6511ee182c020848301c6039e002810e81c7049c0b1816d0122086433a40638842033c412844910d6032c06a8791016605ec470845711e2018c07188f5092a17f42d184830f760e4c33980050296058c0b68101020e02440268251120d038e06580d50f2202cc46288f100c623dc305844910d606ac067882505b222a415780e9074a01fa016c127049e00b41264063891a017443580cb01aa1e4405981ab02f6238406788250fce115c3088d1d0392052c031872b11e9018e21084490bee26b454085a30f761ec43db840301c6039c1c9867313621ce45be89af020e0ad4026868680bb032c06a87910356115c2bb811f11da112403183e90402017447885850c5a23da02ec4570a720e2402e85550b4623d2100c4c30906045624a810f807a23d2031c577019603543c881ab00c623dc2c288f10a72079408a810f0826005a08fc577019603543c881ab019e018c47b858511e214e408f81290826093c02e810f0aaa005c47a84950905047e0d58539022a0fa402e85550be60b9a08ac0b3035607945b4810f023e04520f2c0150e9d045600b8aab144e00b4095410f869a087c134824d00ca0ab2031c0cb01aa08fc3c8402d96d202bc1034007821a033c1d180cb01aa1e4422b80070aee00b44788585047e23da016c1ab00c6347c29c83e91531001e067810d104a0e8c06580d50f220c1447a80b3118a043c47b860b000e23c465088a90bf60abc3d787b1136223e42f588ed140a04541c4802c80c7315c13b80631a3e080400a41158eae26fc22480e90f4e11c42a082c880c7315c13b80630e9d001e47b830511ea02cc462860b03da05ec47087e7000e17e408a87b0800f0c1447a88f7016623140bd84210c1607b447087e70bee1ebc3d887571362283c3e1800f0a4e32146ac839306d223b41778941000e14ba08ac5171362283c52b852712820094003410f819e04341d180cb01aa1e4418288f50356347465088a911f217ec3d88a0f13621ebc05988c5055e07b40bd88e10fce2d8447884d9070e1084293839107261e2408a410d8842033c1d180cb01aa000c41387cf0f4620fc0bd81ab0166208c0878577003220f468e8b61148620dc41d85ff0f5e1ec43c489b1141e149c6428393072204340f68d6310420abc1c381158a2e295c0f487a703421b1c5bd410d907e20f45218bda8033043c2bb80cf0006035406587a30166208c0d5830b0c16006408682d9134e20ea086c81d0c160c2c2bb81ab1042079408686e90f861872086c821055e0c6c63740198842182c18580030f9e0c1441d861d0f821f2c4df86f3136a3284410831b055e006407882c50716043404f825515d1043e067800301aa032c3d180b31046043c11f883d022a09e45168ca10402208468f8c631391045600180cf01aa032c3d1823f107a0454115423f83563474316422b8006033c22b883b103a043c13c80d501961e8c05988230616182c38b8363029613ac00242078432024208ac10f01aa032c06780030f4606ac41f82d9022a20f431b8d1d0c55045600180b31046208440e81e5022a09320f2c60b06160abc18d820707b9045611f8065031e077c0f282ac821f033c00180d501961e8c05981ab107e09241278a870432087c094822b021e04521eec2f50de60f721d1c81f0006222a0c0c43703020f0a140c4e908421db43b587250e660eac14042a185ba18ec524837106e60a841d184a70c6902a60548844899b12b4211c4d10bed108601e89490842108c2678935099a139a275c4a315dd004e20681750025139e3f48938899f035c42844cd8bd62542265c30f1611046e0f6811a84d709ac45944c989fa192a244c4fd0911131e27e8650888f13f4223417789fa05da262c4fd09f1004e2898012897b) (ReplayFast.packedGroup 6 0xac40e3868c899f0cb45b9861b0ba614b4298839109d9126620d886288fb072c14181f688f3067458342439582090a227c0c901a228b43b842eb8bee1ec439b82eb156206543d789bf17021eec36b83ed0f6e1ce44d88b6b07c6174467a85c885d717dc17587b1141e26c40fa8b6d16d60184136835a85d71eec36b83ed0f621cdc339842503f6065414182ea87db01341f641f18bfe1ec439b8a0f0f7619cc0ef844f03e22db2227c5ff0f721ddc0e581c7089e11f4332814f099e141c67784df09d9113e2ff87b113621eec339844d173a2dac13682c0884b07f40fc8283052e071c175441b89862eca1fac55714390f260018ac2878f164c31143bb9586218c553883f000623e416e8c90871f0ea428b838d0f5e1ec43dc8789141e1cbc2a289ed153d0d763d8834b9362283c3444333861e0c2c2aa41878bfa0ea45ec40718a7214d404383c9078e1262015c4f9045223ac0388c69112e2414015806912bd00ae0c3802a845300ac114895f030f2cbc0c38628845300ac1148aaf10ed08a642a8071112e0a2c27c858d06a608a401587fb120a09c42fc88b50f5e1eec3db8ca5039e26fc33986d70e7207ec00f87630b9215fc62085b51062039c16582fb848a114a175c0e702050b960b6809080d30c3c034427185a609c216cc43707e901a60348a24830f165c0c387bc84e3315c0e2426b8c3e128c002424f894612ea0ddc3330601061e0c3862a836f0c344d4418789862152015c02b09f101fe63e88308057256403f88d1030e258445a81b710ee06ec01588eb14120cd416e807b06e205242b1402b80e2225c14785fd0f7626d4015885500f60c0c59881490bd613120ddc8b5036e21dc03888970b1206ec4758c690bfa1ebc3dd87b10f6e1d5c4da8a0f0e7217442e4824f00570c642a7835d00562152127c5af00e2225c2c487fb0c6a17ac26d838712aa31f428b8ab507d616c4418852d032e03a41fd844f08dd06ee19a8140836f01c444b805f93960a2c0cd85890bfa19ac02f87bb0f621e8436b8a0f0ba217240fe8693090214cc21b8435004216dc1ca87210f35061e2f6896082cf0cfc291856302ea0de20a2c2bb0196327202fc5f90cd61eec3d887a10dae283c02f414185ba0dc41b981670ac5017e2c4819b051607f429985d1188200841dd805e80ff01fc03888970cd61f1c13e826b12bd01fe606895900e2225c418885501e623ac2fb87af0f761ec43dc89bf0dae283c3e1877704fa257c03f8961168a292459784a30b52141c285856f09b610f42f68635116a148c0b5814080ff01c444b8855106203cc47585f70f621f0c13e895f141e1eec36b87af137e05540a5895900e2258456d8b4514922cbc45a84c30b5215bc0a0838706ea18d42f582a100fe13120a0c071112e16244828319067e06dc43b8563071d03ce18482fa80e3008c2bb80710c52257a038c071028a23ac6b5818712ba050443b88d10616182c2fc87b10f86187c25187bb136a30640a580f310a905066508071916a01c4114818712ba35ac46882af0046162c0a08877039e17e44b087af137e0b2442a80cf0aa220c20a0c95d116a05040dd407180e2008a114c38712c101c60de8070830f008c2bb862912be35ac4688071030e23ac18581bd08f20b6445a82af06360aec17288770dd62b12113c16702ea1564291837080c7093c12480a700c5051602e885482830abc3fd8905063605fa031c1410ab5008e011814512bd008e011803d12ba06f46b588d10c16089c43b85f9134e1ec418587c311d6215430d80cf00c5089e30589a7061606ee55688ea80c7128c00280630389061e0de8c328047008c475818712ba0b845168c5d0f1e06ec15d4187804623ac4b0818710620b7c0978171067a0a7c1b8418790aa03ec4b0802311d635ac468805d116a17e43d787b10f6e26fc3c487c30e72239c0c3812f0aba05842ac41879ad62344305861b0946008c475805d116a25844ac87fb120a0b7443b800502de08842578387149615842d8835a804735ac468830b0c1618743e589b512b229940c388b506362b140118d88830f1d0c4ae405d85a60172093c16702ea0242041c585030d01be18c8c50801704640058b30805702040418353069e033c18c8353106235a444b830f12be16e46348cb68017002c0938897061e257c01582eb09f604aa015c31906a6052c63489d28017049c44b830911a20c1c00582270389002e093889706122344187895f060e09c4114802b001618b4067841b00de1ef4040834b068a25821a5c83106a622d41a785b9084a055c2dd42eb976a04ac26b87bc824f35a418c88d10616257c06a80cf038a2cd40d58d1d06960b5443b82eb024d0d2e3158353069618cc25087ac8b772a0407489548b7308e413545ad93d2292a2d2c1cf00a6117c6a0890b033209ec14480e68aff0b7c06480d118ae1e3a06dc0db0f7915b60b783748ab709c4048426b84d618aa2aacd6d112d11ee23d898c8a83035c4b0453f96a22292293c7270edd14566c08c8f198e0c0a289c3950a231c7c08f4057905a015a287c21f0b360922286c30f00d20d8a27ec71d072913ee69081c489f325842f0895c88e30ea421b872f0e8e306c238847300921144270865b0229108604c83dc80d71084035402f884200ba278c42109f5031e21080c689cb108427241b78842)) (q (ReplayFast.packedGroup 6 0x26fc3c48b811a5e278c2a589d90a3e00ec0c483ab01ca0a0c2c844858e522cf411f4299852a073c3d787bb0f12179c36b8d2f07da007c21c41899a82007c51e40a383da0af42fa80a3104a0b9c2ff81cf0f761b5c5508b6e8147073c040883d0b5a20dc2fe82690f5e1edc2ed89bf0f121ce453b82c90a9604e414c81891062028c41583a907fb20cc2f5883e81471f3c1da839b0c8e268c2e385c907fa028c12b843f047e1d120c4c5fd0f5e26fc2ed8a77039e0b2409c851d0a3e17643e78827090a062441544858bfa1ec44d8845d075217f43d789bf14ee073c16481390f761b5c25484b104aa09dc34c86bf080200042d183b714da07ec0d2825705120ce20c4c5fd0f5e26fc2ed82c90f761b5c3e78827076a062425484b104aa1c8c1d580eb09da0d6c00f41898bfa1ec44d881888533020441e85fd04d21ec44d885d9148a2b6441840818bfa1ebc3d889bf1362283c32a8081106e20fc31d8a49168a17ac2bb84a310663494003829915fe20c2040c5af107e148c31d8c590bd602044198319066a121415788228cab17f43db87390f5e1e245258837107e292462c857709a7134c0034167836a059a14ccc99053100fe1a2803e8ca33284003464f85162e82325c589121d148e291883e82cf059c0a0417f861605fa1ccc1b90731191e2bb858d0c8b300429c45238a46206a321c66b151119063e189b107222bd46ac463d841a0b1a31cca2d000d18ce5b0800684b3174412c85c68c63359400341ad835a001a317c003106d184e419800312a917360e7847907da16145b980e7050616d42e442f18c260bc42e6461397be0a744d9460f8b1a1722130c173036a0dda09ac1350262263a050c0a104c10d7e187835f06c60c8c01a4603848a0f0a2f1c4af181d16064db800688e312b430d4439839e26fc3c489e313b2147c07341d587521cbc21c858101d2074c0ea84708bab04442e445cb929e179c38645918e4a0452267c4ad1362283c3e188e30442133a2b2c2df02e62eb41b944cd94163202262ca4910c5127e28b838d072207a222dc62b19320eca22ac5ed10c5113632d80ed0229101e2b2825482b3142c247850882a305440ac82068747129422d42e588b6113422584ec85430a745b0416382c60b92148c29114a108a606b88eb045223ac31d89608293360c45f40798b221582003c0070746222c03c863b114901e66bc84551086101c44b85d5113a0a8425185f70f6226c403c8a93112101e61da8079070e229203cc3a31116175444e814900f2219224dc5fd0f620afe4d884d885430e8c4458b451149052620385e3110e17f43dd86d70f5e1e243ab89bf0f6222343ed8737149605242d780e9163e32c426d83190c6a229210ac7fd137e1d5c15f82c88293073c5258b4717020eac39182150cae232413281950592026c2734143893e05242624081968a022c2f582a10c6a126c04081430999022e045833d0bd6126c31a40079146001c2e5447b831611ea2b2c5670ac917c61908ccc8bdf054419189d28bd32dac19c45e78f1226fc4c981d5064226522f2c323058d17860ac86f88bbf33440fd457f872a00840834529853a18aa0bfc60b06360abc4d3858b02fd0e8e1d18842841b000c670820d022a1a6c66b845c8747035c1a98897019e0e8a291c29d0afd13362918abe8763055c52980e71501047e4f383b0822314b45f985170b6d029626d80a480e3181c304811e800f101c03886490222001c45282dd036a05042918b3310850b0e2e485e10b8d001e088800710850446203886500e217e43d88ba5095a210c672881f074605bc0888071080e17e43d88ba5095a1ebc3ab85e3110e229419a81b500f617ac26d8b1f113107be34c829703de081c20080ed059109a64f489e281bf0acc52c407188aa101c2bd8071141a003a038c0df03da22944468529055a1bfc20385770bf216143d8889d04d2222407d83a31412000c20385f510860c4408b84cd05f2177c0da816f094601c41c34269880e178c44385f90f721ddc3dd86d70ce61ebc37989bf111a09a435782ad0dba000c3ed82af0c16239c426835b0672184c02683ed07862e8c07082c31681037e07d83a310ca0b7406f4529880e283425885288bc717b445245e181460a6a2a2c47708cd075e2a2854904c6075a2efc1af0d09037e06f88428bbb2cf43b3861280f3193403c45d58c5218ac26185970c05172e6bc88968b7b07bc2e4445599ca207a05ec0bd01d211522ddc88105ba282c3cc4591995a0a6a2bfc2390c5515be2ce859719750d061a0847f0975157612a8c348ab717e43d9890080b7016c20e81088937126c2624555868a2cc224ac495109115464fb882505ba20722a3c15b0a1110ce069857e857f177415f846e8237046c63644219b12034c5224415945a3202149c2930ee90f0e080842102050e7e46180e9164a24cc02985f503da248440b81cf010e17e43d787bb0f721e2433986d70e5e117c6a083ed03220a0c14588a5020603942a8823f00360674012897f0786047421985c30a8e147429b8415073e09422a8c9210506039c0bd8c1289ef16dc2e544e781d2039408a80e70e4a13da26fcc5717e9097628b819b0b12311210ac8c91abe0b1407081c70cad06163e1832d141e133c2c882ad023e13b436e84df030a071c10a825d0589137e32d84e7032a) (ReplayFast.packedGroup 6 0xfb430582070456178c12a876f044216fc2e08a7902e106261bf83830a9104e600c81cf0296055407e81fb0b62170c2e085050946001406b812590c2088425787aa8213073c1f68509180e170c078c01f09cd00ee15787af137e29dc18c81cf0592074417480190b5e07b4028803b021220940d280e901e1042609c81090c6a0cac03a8189024a20f20c4c16f053a23a40e441399316218c5d6889502de27bc0e4403b80a20abc3d789bf14ee0c640e88139007615944c5403b8f5e26fc0e882af14ee014401d8139834a212447b81090a5100ee15787af137e29dc18c80190b5e07440e78051021218d419582c901ba04e426d87bb0dae1d5c0b9803b12d634b416f893104c2107413c8bf680771ebc4df82af007629da09cc189021318140da88f680a31ebc4df81d100a204245538c43036a0622084c051057a182c3d78b7f055e26fc0e782c90f6e1ce43d88a0f0f761b5c00c8109107e258443180e912da0af417685cd12fe10b41cf41098f5e073c15789bf059229dc18c81d10f621f0c2d7827d000e04240518824821309f400380e9014603c62f588ec80a3182c3d782af137e29dc1938319039e0b2442681d10f621f0c3dd80190b5e0144608827d000e03c4051804180822122078c0190b6226c436b81cf107e0fb40078496814706d431a832b074215642b6807580ea206a028c7b10f862a9c01b8173036a009413e8006806f1ebc4df81d11885006600c85db04d100660f785ad01e22ae405181cf059204e4028897f01a6258400c829911f100662fe87bb136a00dc0f78a2901e2028c07d81cf06a60c8418b88630032001a028c109006e07bc51480f1014603ec0e785fd0f5e1edc3c487390a96262c028860483df2ae405180370002110c19589e917d1042601b800102120cac05184430bf22ae43d7878917d106f6186860b055e073c53b86e90dda1bd43e1866d05ea1884118822f03ed042608488f9014603ec0e780f114520c8c2fc87af0f6e1e2439c80510a95069618d88f882132ae405182df006e05cc0008443039e03c4514831906ee09e40fd8045021203744f489d8821b0c6434888dc80770c642b2402585be04ba000c5f9006e00042d68a29039e06940fd828b052a0434141827903f203c418c8ab9014603ec3d787b10f1226c469789e30a9627642ed851f007603ac0f78657004a28140de8a02834b28a401b80a301f6073c11a85f90f5e1edc3c487390a9606942e783b90bbe33e41ff42358b5a000401b82950516001c11a88f711e20a844244235814600dc0b98279048203c2086c96b11da10a45d686288003043400080f1039e17e43d787890f6e1ce42a580a301f600dc3dd86d7046a09e40b9824186320b7c1b74235834a17242e7858b077210fc67c85de834b0a5c12040018146073c07d80f10bf21eec36b87af0f12152c55c89d9027200ec4f1851f0bb616b40fc81fb05160a5c2048283022a1a743618235080200040d24235839e17e43d787890a9600ec3dd86d703f60a0c0788ab913b204e414b811504f207e408689e30a3e34bc3d889b1063216b401b80a301d6196c0128a05037b10cc4bf82df04c104360e780a301f603c42fc87bb0dae1edc39c87af0f12152c55c89d90272014401d89e30a3e34bc3d889b10b5a00dc47688f1046a03ac47281bd03f207ec0c88297172e04341ef865b004a0d620dec8e50bf21edc39c87bb0dae06f42e485cf003e162c04e8c46837b17e43d889b1052e2e5c08683df0cb600840de8359940a23ac1cd847b07cd014601d8321052a173c0fd809d077201442ef4317861e0a1c51d825789d207ea11ac3a918750626069802a81e32ae44f4899680a319e408a4037839e28a42fc87af0f7226fc3c4877713b234bc4f1854b132e00dc09c851f01e20c8402880eb08d60a5400f81fb0cb630fc08a40518bf21ebc4df8789132e03c44f1851f0bb6073c4ec8139006e152c52587b70e721ee43bb8a29014603ec0c48321039e01441ac815103ee007c36081a480a3073c028822b00fa08fc3b7869d0d8a1ca40b88401075600041dc839680a301441494189850e0622028c09d00a205c429383aa82e31fbc28440f18bf2073c51487b70e7203c40b8828b046905c60b88007037a03c40b885f90f5e1e244f1851d0a3e26fc4cb81cf13b204e401b854b149634bc3db87390f621f0c3dc8a29014603ec1ee80eb08d6095c0fb801f0b1d095e3bb8257052e102437e85470b8a2754110831687bb07b42fa818904ae0a5c11f872907560ed421b80870b8e15dc29a41899772173c1d5843d0e5219ec2ef40f182e217e43d7878913c6174c3db87390f6226c405180f107ba23dc0c4862d09462bac0d785390712034c23188ea87bb17e43d7878902e226fc4cb831901460b7c0648c571a52022c14cc2df18ae33a20c4c5770b3e134a078c61101e210cc24a41718bf21ebc3c48a4b1a66028a0b2c62b165e18a45828b0b0ef1022e31d8b4505be0dcc1b8817102ca14f404540a38bfe1ebc3c481cf137e27640518d2f0b220a64514854b0f7619cc5c0803701ca278c28f89970312095c24283ab08be014c1ee8181004a10e22c8c1cf01d227a455c89d885330a6405143dd813e2a3a14cc1cf0bf21ebc3dd8299137e1e2433986d713b20fb42c8803701ca014c6a0810705060f722c8c1cf07da)))) (q (q (q (ReplayFast.packedGroup 6 0x21040e8884710c218ac3148b2f08fe0bc46458d50807700ec64d885f0c9200ec64d885f000e2124001881b10961f4c051885708aa21142fd87af0f761ec44df87570dae1f0c06f812f0c46187468884b10bae181c07682550aba293406e809910820b8c02d814b094e289204cc019039e17c410382950e9202640fd40df9936217c00388490006206c22a884510c600ec2fd87b10f862b7c423830f02ce0b8c42080df10b6300406880c90ef6087409d829881bf326c42f80190bf61ec43e18a0f13621ebc01d85170a5a0fac5b983910c2e00ec42587d30c36037c25485b109d9059e0038849061e326c42f803b1806216c5508ab48277063c1a381ea825f326c42f803b1096213c5c285f70f5e1ec43ab87c31a5a2bcc311861d1a2204ec25886070ab9028e2f588628077001c4248003103600ec187899f1082028c64d885f10961f4c2fd87af0f6226c40b3885b025e0616384886282cf30045b8412f941e26c44df86190c2a145c29880df001e061201dc03b1936108c42f403b8b1a218c3848c9b10be001c4248003103600ec4cf8840807717ec3dd86d7136a12b400181cf158a253c3a482950646095a004c3110e020942003c23d10c2326c42f8863000e17ec3d889b1095a2bfc2714007847a218464d885f10961f4c00482dd05a60b7c2fd8841108a206c3d787bb00a2006404d89bf0eae1e2433988470b5e0cd42f58007091605e465840098e1200240b388408013326c42f812f103617ec0da884b0fa600ec04d8847044e0022097cc9b10be06d411e886102e604bc2c68ca5108e0cd41b9423d8872211c11e8c9b10be1154422808108872abc4204439847a0e043158c8b165e26cc582833510c508f611e83818c76218a11ec85b1936217c11e85fb0f62283c1c089e514ad0e064208191155908f642d85171936217c3e98455108a073c2fd88630f5e1eec3d887890dae26c45078531047a06543148b450aee128c54f838108b908f600c823d14ad10ce2fd885e885333dc424441d908e212c15783da882b134457e807081db03b42f24409907a000c4af44079056000c49343af802e0eba200c21f0ae90ffe60082170a710f9e45488b5000620821eecc01036221f21dcc393093d0ebe65d80bf09e90e7e460839f1079004600880cd81a62faa008c0d9019a00421cfc96b192a24c2116c62f11e1028e1858848800f028c0034025804a001a108c22d04210e5e22d8006844f089c0034383845a14521bbcd69000d0d663298006869b10540034329889e001a18bc50f000d017602e80068047008c003406380c6001a016c02d000d021604280068217042c00340c18182001a17acc99000d0026004800685631eb400342a7869a001a08ec11d000d007600e8006854b355c00342a39a3a001a150cced000d06fe0df8006853f327c00340b38166001a00ac015000d0a665888006825f04bc003428d845a2e5a144c559000d09ee1168aec84d32c3400342038406001a032c065000d086610c800684c30a7c003421f843e001a126c22d0b5509262cd8006848f16640034241845a16a210ec21d000d08d6151800684630934003422f8b42001a10dc249000d085e2cf8006834f069c00341ab8356001a0f7c2a5000d06c60d8800683cb0a9c00341c9846206dc10b41a5861e11b20cccbad0a5102862ff87b90e5e1eec339805313862a3c1d780a0832701345e64179839e2e0416482b1034a148432b409b839e17f43d789bf17021eec36b86730f121d5c00c8179032607e404d8693008e139c65882c9119206920c9c1cf170206640c986570e4607244ca82cb0a9203a41d541c98326073c5c081990cae09940d282c901ca039c144806a834b099438187230006176c157854907562c7c09e832882f3073c029845f0b4a3504485819919620a2413d865b02f204520c4c7bb0ce61ebc3ab80e907aa2bcc15882b3075a1c8c4e180470cad056e518800682730e4c276410988ee0cac25c40fd851a04f42ae40f19402001a04fc21b000d022e1238006810317fc01bc2af0032073c15e87af0f761ee44df86d70eee07444268a7717e20c64193803b003603ec040809f006e022c07880cf10c2182c09c40f19812006a01bc037003502f62d889d481032a9c00dc1cf0f5e1e240c4803b055e26fc53b832706320af45f882c9109a1ee43bb87bb0dae0064040883f034a006c4c580fd01e203a40b8850b02b21db43b584af095a02f420340fd839e17d40a580fd03f609e42648374803700ec0e787af137e020441f82af059203a44318789031229dc19382bd17e221343dc87770f761b5c00c83ed04561dbc078817101fa07ec13c839f05160ed400384e7003611e4065897f0ee2167c6b281e481e3073c1f681890b8610dc0784081839e1ebc01d82af137e29dc19382bd17e221340e887bb0dae00640848825013e056c040883c82b71ee43bb860b148a20c409cc4ad162e16fc285409f82b6026404f81fa8213073c3d7878900760abc4df8a77064e0c6415e8bf1059221343dc87770f621f0c3dd86d705d200642d781ed03de18d426d8109029603f40fd85c30272141430884a3039217ac4f780748213073c0c486d7021107be01d81cf055e1ebc4df82c901d21e240c48a77064e0af45f8884d03a21ee43bb87b10f861eec36b80190bd623b431d896b0b62) (ReplayFast.packedGroup 6 0x21541a682df103617ec3d88a0f0b0a2dcc3e187bb0dae1ebc4df835310962e0423c83ed0cb61bec20a831105d20f7c20e405b90c6001c42a8c9b10be000442d801100b600dc420805f0e11016e31d8396806f0044003803710a9012e64d885f0bf61ebc4df801106320cd419d88470afa211201bc2dd099900060008861000e215401b83b300220e043154037800221842cb84c500210006000805b1936217c2fd8011000e21540258847180a0d3442282dd006e2102025c001002202ec43140018002326c42f85fb0f621f0c008858d036e211c43181b5066a01ec1558048800300442218c9b10be000442785fb0f721cbc3d787890eae26fc42587d300b6218c2f685eb108a012c42b400180de000400388550736191205dc33505320122000cc9b10be17ec3d887c3002215dc117824713660004251849d0175000600388551936217c077881b0bf61eec33987af137e00441a987d3085a215c02481ad07ea11846028841108a2cf403a801b0002073c0f082cb0b6a114a05dc61b10c6182c504884680df326c42f800710aa17ec3db87390f621f0c0088aaf01a6210440d858d0516089411085c905b210d442780bb00de211205dcc9b10be0a2c2fd87bb0dae1ebc4df800710aa212c3e980bb03ee2e040c8840f0b62118205dc1cf00b501be1698c570093001c6408854804f164c652401190c60044024885b0b121c244248c9b10be0044024885b00b6009c28b806f0f62283c2978197033e1edc39c87bb136a001c42a884b01a6046c40d4027804e0044024885b1092001c03787b10f8602ec2dc886081770c3c1e34027804e02ec07b84a30022326c42f804910b6016c28b8849000e215442587d300de1ebc3d88789141e1f0c692852f0a5a0fac0cb8389080603b42a2833709660ed442b8765170a061c364865b03ae159c22883d881ef004464d885f0092216c02d85171092001c425855b00de1ec450787c30a5e14b40cf80ed88060e54289871f0eca12dc1878c3881770044024858910b501be64d8432804f326c42f8ab70bd61244249805b0092216c28b8c9b10be1e9c3ab848f07ae004400387d310ae0bfc2fb846f0f6202ec50785890a5e14b40cf81970fc9004601388610092216c2c2800710aa0d3464d885f1092009c43085fb0f621f0c024885b00b6212c3e98adf108e03bc40d801102f6087443187cd0532211417383190a9e07b404984e4804f009c00388550c221ea2013cc9b1092001c42a802710c20d340698011057201bc17380df076618b403788451936217c003885501a6206c424801102f617ec3db87390f62283c3dd89b50092216c02d8517109615dc1f5811a81bf0c5c0ff82a680df001c42a8027109200441a682b9084e01bc1f782cf054d01be4248c9b10be001c42a80d3103617ec3dd867302ae041c008802710c21edc39c804910b6016c42587d3056218b42468577156a07d417982450ac1009e003885514be21240378027000e2154008821d01be1f3443140df909201bc013800710aa004410e817b1936217c0ab85fb0f7619cc083834d057203ec4da804910b6016c42587d3108a0b9c0f68299060e0c640a38a4f021613942bb821a80df012442d85851092326c42f800710aa269c305884701a6004414c806f1035012664d885f009203b410b8861000e21542bb8849180200442fd87af0f6226fc3e18adf108e300c10e8299060e063c18c82cd04ea051c0e18845069e037c16540ed80922124003885519361154076884701a60044601815b01ee347a076c8631936217c4248455108a17ec3d789bf055e0c6c16380df800e215406985eb00e9012622a88451936217c42485fb0f7619cc3d780df00b6001c42a884b01a60044076881b02f606bc420815707ea041c080884f0092013c2f380e681db326c42f80df000e2154069881b109200440d781770bf61edc39c87bb0ce626d402d8287099627845958861048a213c1cd812f0a71037e42480df01da2182097c84b0fa615dc2cb859d0b9217444d985b50b6210bc246886313aa08e41a0411b82ae0a141d840ef800e296a076c28f1936217c2fd87bb136a001c425850c81bf001c2dc8862817b1edc39c87b1141e1752051c28f00d100960da817300490266303857b162d02360cd85931629016e1c38862807f01f45d4403b8c1a1f12003c863070e001c4248003103628e402d80071092000c40d803b108a023440d82d7007e218a046c751109100ee64d885f000e212442085fb0f721cbc3dd86d7136a1ebc3c48757137e212c3e9803b052a073c00f81fb14ee232435a86990cee0acc658800306c2293c098815d00aa012c077403b9936217c00c8007109217ec3d789bf03a2211c02d803b10c2212c3e9831906aa0c84191835710c6026411c808d1936217c01d8861000e2124431805b0bf61ebc4df81d1108e0c6404c823906ae1ee43bb80dd0146215a046c7b70e721ee43bb80bd011a158206ec4dd175d026618183010c5618a4597849d0ae226ca02dc05b0132210202dcc9b10be001c42481850bf61eec4da805b151a172c3e981b3022a19e43dc872f0dae1ebc3c48757137e218c001884b039e0a542ef804b09c5026600388490006026440d405b800e2124001881b00b60266171811a80b700ec43080071092218c11c8c9b10be06142fd87af137e)) (q (ReplayFast.packedGroup 6 0x343fd802b047205140ab82d50bfe0fdc45a87bb086e10f421a85ef136a19cc142820100fa1c6c3cd857f0179004608889590b12017c321819b156a0042088cd8909f2256408f811b12be04442bb800d005608e42ff87b90eee1eec4da815711a218b4251850b0b8a2f441b04111801a00ac11c85ff0f6e1ce43dc87770f62283c3dd8673136a1ebc3c489bf02ae23443fd8a53022221dc32888b502a60c6c157828511ce274c1628201047e01f438d87290ee61b2c0b885c3086a10dc2bf83ab0a5a2b1c28d81d8822317fc3db873914a61ec450787bb0ce626d40ab829513c217442e48af1063e0c7421a8201047e1c6c3ce857f0221047e4ac811b11a2182c1858a648017002c6498b3082370ddc000410b8656003206bc3530002035c067822c81af035c4ac408b846a022a084c1610001041e24180008207130c0004101840608d4542808a81ef121c08f84a081df0c5453040ed873a1602072c40911ed038e0b1800081b3101c47240cb8c2623b205dc29d000102de1bf87e91211028624a88f48097012c435408d807a2204441808d16ea21a400080a110fa0f7406b8c5b10ed028601e88810bf61ec43e180010c1626c43eb886d01ae035406588770ed212b46ac800f08c605ec471832d02710236441803d110217ec3d887c3000226c406b8877095a16345e7407b81aa000203ac0cb0001016e31b800c80a300f4440404b800635ca023c267012100be0718102804b0bb4000401d83c608640c7401b85161634578400d806e000441f801d001a23e40018540801b003400d820b077622140128270803b0074105800d131620fc1dd8885003617d449088f905ce00bc29f401d86a6230c10583bb110a20fc000801d0bf61ec44d887bb0dae19cc490881701ae2fd44b0817b008e012c499805314fe2a3c57380e500a2244c2518075018615aa028c6650cbe1ca435b80a102bd012e10588c3077622142fd8921102e0ed402d4047841600344c5801d077622142fd8921102e014404d8572803b00344c5801b0416011c15c800101ae0072023c0470035007662d8960801b2a9c0008ac3009620fc00d820b07762214490881709be33ec16988c3001a026c040801d11bd003610588c3001a2b0c1dd8885107e17fc490881700b70da40c4896c801b2b0c22b820b00b60eec442883f00962eb42ff87b90e5e006c308805315a600041c484df19f60db415c89370836003431981830c5a04641c1405b803618ac64584988037082c1dd888512fe006c499807b00b623e4561838d011a02dc41f8053098206045d6408d92fe006c4998ac3071a016c47c807b07762214046854d175902361dd888512fe066c03d8ac3003624cc1c6862b0c52128c2bb867080f72aa403d83c911f101ee10583bb110a262c00d893312fe01244b0808d0b0a006c499820b12c225fc2fd87b1141e26c434b80010946033c03d405d81ce29fa00dc00112fe016c02e820b0776221405d82bd003502ee02d897f00ba230c05d820b0776017c44240bb87762214105805d076a02ec4c585930bf61ec45078b5d0ba6176c0cd853316e61eec36b86730f5e26fc4618921102e0e4c58b80cf107e064c23e83db01ce180a05dc20b07762214461819b11f2248440b8229033216244e5828b0bee2ac433587bb0f62072c3d086d7141e192c32781fd090214cc21e85b7004207c425f405d91f2017405b883f000215ac46f80bb118615041dd88850416248440b8199018f17fc3d787bb0f621ee43db89bf0ce61b5c4d887370eee1ce447382eb038e07c40aa804d052e10f421285d102b20f8a05dc2d30c722fd205bc2df065101764c5805d009200dc03dc96104160eec44285fb0f62248440b8585099e0f8403ac20b07762214002806f82de000202ec4a31316000410585fb0f621f0c2b588df0c16322202dc04912c2000c554404b848623e2024c0d700010096169802512fe011e62b84df009100de0678000804b262c2fd802508ae1614000898b0bf61ec43e185f500ba15ac26488df02de182c1b2861a804b1ec45078cb3065d006e1458589033619ac55a87a10b9200462ff80078b12066c3dd87b10dae283c107869309022dcc16881da8003326c42f800710aa00442fd87b10f6e1f0c39c800110b6218c02d88610b0a00dc4208455008e21140da805f004a0d3403788470c16006c30d84a300f602dc0258367021201d205bc1b50c6a16bc20585c9024e2f2a03dc037108211544228c9b10be17ec3d789bf0022218c02387d30002216c003805f00de211c42680251036239c3dd867306a60cac03a83c280df06d41a8833500f6027c1d0812705120dd2023cc9b10be000442d805b10c216142fd87b10f8608843db8739141e1eec36b86730022001c42a884b0fa61154422805f069a0b7c40d806f039e072c02380bb049602da05dc58514e2031c2de4047833a29540238b6d01063314104835a816f00443e9800110b6326c42f805b10c2001c22a884500be17ec3d88a0f0b0a2dcc431835310aa212c05d884706220d4406c86fb043a196c05b877a8177212c008800110b6326c42f805b10c2001c22a884500be21541a682df103601bc0ef81cb0b0a17ec3d887c3141e1eec33987af137e182c15788e70c3604946278b6c80df00443e9800110b6326c42f805b10c2001c22a884500be) (ReplayFast.packedGroup 6 0x23a0f5c0410311078e00281d9810a05e20ddc7c30012188a0d5c0370312043c0d4c003007a20ea0b2c07d038d05863d88a0f0f86189a0a1c30f03360a1c0a187870f9607ca0a2c2950b0a17442e48d4318420cb430d83910bae18242f882550e7e1e5421f85b718820a4a070c09f01c20242004c7c3141e308430d832d072218243058008828726d4278836281ff051413440d786f202ee0f88372808f059c144400f801e25f406b88f1008e2eb4315800f12fa011c05d405d975a071a023c0d711e2058443e805d11760b4c6388639008e0cba02ec03d12f6058443e8911100e07643dd87b10ce61b5c4d88037009231c441b895902f609b459e814300ba030c07f414382c221f40ec87af137e21340a1405d80ba0e2a07fc0d711e2003c4be813b01fd058606b88f10c9a31c20a1c00f12fa235c06b88f10276054c0b24047807a25ec06b88f1001e25f409d81310c522cbc45d82110ef202040e288d6801f354c0078319007a25ec06b88f1008e0b4c45d82dd10fa17ec3d789bf02a6235c1578081143e0da44b240b580de0dd2033c00d060209cc02f400f80ce00f44bd80d711e2011c16e887d05a622ec07d80b5001e01bc1ba8289009204fc0b388d7000a00340408107030605843bc400f81ae23c405a8067027e003c46b413f813e0384144809102d60dd205ac0d711e2011c16e887d051600f44bd82d3117617e43db87390b1a17242d780670f5e003409a84db12ca017c0e7807e8133003409a814280cf035c478804705ba21f401e897b05a622ec2fc87b70e721ec43e187bb0ce62444403836b06da04fc04c858d05163294112822111ae10bc1818301023231c412982230ef2061c03380b5008a08242b0805e8133003c46b829918e1003e01e897b01ae23c402382dd10fa0b4c45d85f90f621f0c30585e30f5e26fc42688e713621eec3398049167a256404c800f0581011e01e897b1222201c02385fb0f761ec436b8c7102f60aec0d581a910fa01244ac87c3136212b4198800f11c62f3c17c84050466160c3ec84ec830f15a40898090808f011c09fc0d7167104de07485fd138e0b22057c31908e62f9c26d8186808f07ac01e897b03c6035c4788131117617ec3d787b1137e1bcc3e1813706e20dcc057823711ae04fc02381ba826f00f44bd80d711e2244418c815311ae0c3430582af194a30a41638595026d07ae06b88f103d605640f2816b06f107ae06b88f106e20dcc084828883c7035c47881e303d207ac1bc81f183ca05620f5c0d700de23c20f4c37106e6098409341e381ae23c40eb803d12f6035c4788153046e235a0edc175164d076601e85f912f5075e0378372838f02ec31540e182ba038204fc15f013d03fe314862b165e0924081877881c3044c181404d845603fc02680e10cbe071c0ca81f883a3161456f418180a606020e6c0530bfa1b4c437409f813e0c0205ec3fb0179072e2328c8283931044014400b8006002a0e2c153161506fe15783e4836b220c00c88c0836701bc1bc415982b6056404841ad80f60fca0d3c3af115901ae4df8b8116fe21340354029879a00a41e9406580060124005400180ca00020ccc62d020605bc4568161080205e20c7c3a9077d021610e808502320c1a0c4c0490165061e2d7800c830b264c17d405980b2103403280b482f301ec632412b839e1b3c36a89bf0eae1e2435482cb02f22762000c12b000105b60b6800083070c4c000406580ca0002094c12900010486090800082d705ac000417789aa0002033c067000105be26b800082330464000412382460002089c1130001045e08b8000801b18d40064167874200320b1c1b5001905861e0800c82bf0d1c006415d869200320adc33f0019056619e800c82af13cc0064153866a00320a3c33b001905161a2800c827718ec00641398c7e003209ac5eb001904c62f6800c811f2d24047412f8bb207a2092cbc305c9047e5af83c2823b00e40e6411b80061aca088c1c9042503ce28b83ea81bf332c6af40db834e037a06ac1330269033e2588640805b0abc01640bd86fa144a02bc44b074500860108056811706c4045401d835a0072011c5770045018e2a9806280d311fc03440b3801623aa051c557073101fe074821480fb08e40064069975a18aa016c31b05890046157831b0c79002e03488b5007a2574016805f001623440408877063631f4418801112be0ccc6284011805a004403488b5007a257402f800b11a2020443b8c7d1062055c0dc85250bfe03cc3dc842b0eee128c3a68001124e155c03e400b807a00b40158353098e00f44ae87170022002c03f8000801700f44ae8011051e000467d80a300161ef2051c4fb16cd01fe05981bf0c6233ec14f878e80d300f401683530056131c03480110a4a10ac0008c0105460712034c03d12ba01a443b802d050e01fc5e28d8880ff00440068309066623444af8001068a1f342aa8a3319f6035406d406980f601a462f407d8c620a8408e87bc80d3004416a8c56805b00b401e895d001a2414015823912be028c08d402d801a00ac11c895f00020044199803d06a62574468860b0bf21ec43e1861f0946269c2bb87fb120a028c600817f116a033c3288877038a00b4002405f870e0032008c4f9022200444af828f120a01a2008c01110ee01fc000801110ee04444ac8589051e))) (q (q (ReplayFast.packedGroup 6 0x1e003804b000e28da009c629083218aa003c009001e027c00980070069004e01f81930092004c004803f013e03ec05985f5017602f40148469065e03d405684290c4a023c2af80b1032205e4094821f046102c60a78155001e145c47087e70bfe1ec450789b10f5e1e240d18669072204742da85e8815b078c31683f902ae0484250408f801e17fc3dc877719de1f9c47087b10e6e1edc39c8a0f13621eec36b86730f5e1e24251842915ba142c47185070abe239421e808f032a2f5c092852b09dd023e217800f03462ad41c485bf0b8a2b1c0fe83a701f100a60078013007e027c00480b301f617fc3d889b10bea1224476808f01ea0e3c0b488e50052128c0b781c91546111c05683d0805300240f18359005202c4223408f816617fc3d889b101f6023c0a58cc303c5023e22487e711c202f42ff87b10e6e1edc39c87b90eee283c4d887bb0ce61ebc3ab8cef01ba0314316857716e6023c141829717ae2db4334891f03e1023e22485c90ba210dc21e808f09fe138447189f8818b18940cc40bd8c5618a408183f8817717d407d82e70c7205e204fc10f032600fe007809f04b6002402c80078b1219ac3d08a5303362ad432182870bfe312c3d787b1000e26fc5078a730bde17c45b6803e813f04c401e825b006e0b9c31c808380ea051201ac10f0bfa1ec4507890300bd004e01a8193002501f6110850b065a02f461040718bfe1ec43e18221141e1eec33984310a6614bc25785190a2215fa01ac035148a034c01a40138026002201ac00f001228dc00980b3006a00dc0724035852a12b4021858500b217fc3dd87b10f721edc36b89b10f86033c3bb87391ac22f0c1968471044217842e4807104aa19e42ef826306720544283813d05e5004e01e80a0801300d402e800880030b6c00040098012004c01a816303ad002601a82dd0011004e004803502c6056c2b182dd0365002601a807d0012004c04f813102c6020c460409f813e002403e80131106003c48e84db021625ac2fe87b1141e1eec36b87af0eae066c14585890186073429785d903e1027e098800900fa004c01a816311820154041c083001a16bc0da805e81070c640a988dd055e0f9409a896a80ab23040b184db02ce042c144896b01d217f43d789bf0eae263c18c80b48027002403e801300aa020c09888668107003c01a81630106164c2fb87b10f8606dc434815300cd020e26d810b10f224ec6b9405580fa004c007819b0b262ad402f4013801201f402a8035001e004c2c280828027003c01a809f0b0a058c18c8153028e05644348867055e0f9443c80490056126c438843b0025027e0b184db02ce042c14488790bee1ebc4df8757016a0c640a38bdd10cd0156007858500fa015401a808382c602d413c828902ce17fc0068b4b0f6d015603e800901f626ac0078585141e350c01a815902ea054c0b18353009200ac00284a303750026004803702622082004c143146e003c004807d006a027c01b8049104e01bc0cd859302c620c4280837504f22b8c0cd85930bf2020c33587bb0f6212a43d086d7141e0bbc0fe848103ce015204fc035001e164c0a98037194a208a004c035001203fc0b1817305be035a004c07d006a058c1a9800f00de01240048551017606ca004c04702c600ac0378353013e00240f4409f808e058c015806f06a6056c14481b300130b7c41388230c1617e42c28a65000a1ec42518008808f058c0a9809f024e0dd4023806680fb00d403e809d8262025e05482e1117d01f603e800f007a22044e5805e80fb012403e803d16c901f601e898700b200d40b1802b00e61f44157860b026a22040078969089203a41d2805e80e7054c09f4059807a285a01ac049026a01cc01b800f016601640d486130262000c07f807d061e164c3e78827104217ec3d787bb0f6226fc3ab89b50dc61f0c067814d083e3134688835f055a1c9407e80d50dba1fa401a84eb075a025c657823b032e044203ec38d02c217da02cc073001e031401b80b30352000c07f85fb0f621f0c2c281d1057e208c20380e102da07bc02c40738262012401b800f03d6209408788a9016623843f3807300fa17ec47b87bb0f621edc33980cf0e720274254813511da03a449d81e1023e15742d9827e813b033c3e18a0f1362164c471834b08620cb430d8393032e18242764073838e003c0f58037104a22a4059807311ca23dc09a88ed0b26043c2fb8ca512761ec446284db0f86019c18c815f02ba0f9404885d702da1034127861a80e7043c03988f700fa12d2039c5fd0f6226c42c984d88083010405940558cee1e5402a8073013a13da0b2c5850b4d050e01b80fe818b00dc062804b103903160b28037001e03140a181a501fe064e001818882cb064c0b288f6832700dc0078143018a209447087e7051a06240cd866b0f42183c2c98ab50bfe312c3d787bb0f62001c4df86730dae1cdc0c981f70d260f6c0ef8602828700dc0878165028601242044143821e03140c4800f0006050a07fc523107903160078037035607ac0c484570006148c07285850bee1ec43e18adf104603840b680ff010a0004062814580f613d207fc00308ae148c07285850bee1ec43e18adf10461edc39c8a0f0f761b5c3d789bf0946041c0c183af03e60ed407f814507cd07ce415838d06ba17fa0f8cab516e6) (ReplayFast.packedGroup 6 0x12b4039858d0b4d00ce019809a80c70b740314073814601ca01cc04912ba257c01c80d511a20c342c680b081ab017c01c88d100b622d4040803f00c500e6418895f009e35cc2ff87b10f6e1f0c39c8d7518ee00e45ea87fb120a09b4145858d08b2017a05cc0b91781034e0258c730195033e17380c780e20316041817881830b9c31c808305ce01c40bc40bd80ea01ea05ac06f02c612e4000c06f02c6059c000828902b202d205dc13b0c56022c4cd40b980722d8a058cca50a762342056c37d06fe02ac47d409f8276027a055c5ff00a632d2001c0ef000502a60768002814f0ffc001401d803a000a051cc010005027e0788002813b028c001408f8c66000a046c56f0005022e645800281130fd40014085854a000a03fcc87000501f60e0800280f732fc00140799a3e000a00ac015000501ce62d800280e3315c00140639806000a030cb710005016e6028002809f2abc001404d848e000a025c537000500e60d78002806b14e4001402f8372000a016c39b0005008e2ab80028043136c03f401381520b74433400f81d61132004c05105ba00ba001c0390012012c01a800f0026000c010802306a617fc3d88585005a012409888b4805b12b401640238bfe1ec450785851a861ee439787c313621eec33987af137e012403a807b04da2d7c0c6878f010a2344040802300a6270c0ee404b806a00e4001802100260024007805f013a00f46be81cf0a2e16141a984ad005a1ba43c586d108f20fb40e78b81007a24645b18a7d02f61f441f483bc806b002400180130c2200fc01a8021001e1614324804900ea01ec31c878e807f0b7404640398012004c02c800f0b0a1924210402d941e350c0dd40238bfe1ec43e185850c16186c2f187b70e72092c1108a0f16e6133c3dd86730f5e1bcc011819d007200b414182b50b9213b412f8265056e02e417e403982aa140c12c802d8672081c27e8bf2804716142ff87b10f8608843db8739141e01c40168b6d02aa096419c4013804200240078013004600e401f8131118100fe633803d130e247440980c70077342446e4039802609ba013c1b1046a0b74060837902a6056403180a70156022c2b881008047004c441802100060b7431c8be08027000c0108009001e004c01c8027027618ac25186290aee2cbc17a813102ee01cc08180230c02005c5ab80bf19760abc2fd803306f61ebc3dd87b10f7226fc33986d71362283c39b8777109a239c471869716e601343ee83d50ede055421e8170804f0084001813b165e18ac17a802702060b7c4a94039800604ec010803d0071004e01080030276010c0094027827600ec0f28027051100e617a899b0c5500d6001805105ba010c09c802f94162d8a010c02100bd00b62ff87b1141e10c42818070804f0564084802c8043003c01f825d001200fc0078003006e00d42c480450bf232bc01387b70322065c0cf87390522008401786491ae500be16e8131015100860078009009617e43d88a0f1a86145c3d7878900721ee43bb87c30f7619cc4df802f004235ca025c649148d011644182dd150500fe0078009000600d401f8131008900fe02882dd008604e448c880f130e05242dd895d095a00fc3e881530606044c2b1812106dd00fe2c48517061a09f430582af007e1f0435c87a70f12065c1dc404385ba00ec154856302b204241b9403b86e2012c1bc40358006003c09d86290aee010c654800302762cbc314800f001200dc0218241027618a40e281310aee00ec43687d7103a219c4348ab50bee065c3db80350e720a42025c16b02b1010e0018131001e010c022c9cb012d010e001813b00a22cbc31482410077193403a81ac8043003c28b852d001217d4001835313260fa4017803b025a053c1048563004201141da83b70112081459f403b88a6037c103402180fa04142578020805f145c021802e806b17f43d88a0f01e61ebc3c48517132626c44df88e7040e195c31584a302ee238c015402d82760dca003c1770c55000e0c48003006e00d401680070012003c02f8589104a23840f685170bf21ebc3dd87b10f6e1e243398a0f0e7214bc54f8191032e067c1488c31115200be4c983e904da00ba001c037001e00d4016800900920a3c2c480b3000604c441387cf104217dc2f787b10f6e26c439c805f16d6158201ac007021e00dc0c981ed14260c14041402d805a001c01b865100920f9a016c04b032600d402580070012003c02f8037148a013c41d85f70f721ddc3d88a0f13621eec4da87af0bce1e244df87cf104e07b4059805710460c6c157802d058e074c10684a3094a12ac3168577156a0afc07981a1025e1afc01d827680af0214041404f80b62cbc314862b0492040c0d3404b8312003c0048035000e012c08786510bfe1edc39c87af0eae26fc45488e10fce07b40ec88c5055e239c0278b1f01d2287c224813709ba2bcc192803b13aa017c2a182c30b9e15dc14d862d02aa128c503404f8ca222a408785ff0f5e26fc0ec88c511ce1edc39c87b90eee1cbc3d88a0f13621e2447087e703da023c28b8993009e05e45b580610c720a0406d84290c5a15dc03c404f871a2a7c02b8ad30af2161c0278338811f0da4476404b800e337c412403583d6064c01a826e807f188c63087c70ba62b3201ac009001e016402480b3095a0592014c0e9186d)) (q (ReplayFast.packedGroup 6 0x17c001828f005e020c5b585610aee2b8403c803502de008c0e540098646252a003c05f0002012400280e5011e128c0598003001603fc2fd87af02620f9c2f387b90eee1ec44d887bb136a26fc3e780570022208a002c005000e000c024800b0c221f543e7805f0bf61edc39c87bb136a0a3c2c68ac9182e04cc04a40058002001c0018049001618443ea85f500ae208c305800915de207406080830946001400e80e280130004001800b0f9e209c02b8651104605fc1f340078002000c2fd87b10092002c30887d5144602ca001c001007a000c063813105cd000e000805f000e00f447a8825005e003447b85f90f5e1ec44df87570f86000c13e88c5009230c405988a9018a003c06c8c2d0011003e0178023013a01e4025824d07122c2c4ef85a30632070c17b400d8c0a071a003c05f000200f447a8049016620942ff87b113621f9c470800710d60284016809b026222a2003c05f000200f447a8049104a17fc3dc87e711c200bc61888a9000e03640ea8009826a032a003c001009202cc01e88f50bfe1ec401789b1004604d4069400380920104000c131006e000c04b803d00be000c0278051000220ec4978c950161000e01b8003000e230409d862b01162cbc0818b56800f001c02e805f000200240018135073d00260038163001a022c597806900122d52006c0030089002616e81630282076c0ac400780be000c0008007039e02042ff87b70e72002409d809f0c5218ac0458b2f051615dc2e88437119611d40a98b04801300042ff87bb0dae24c441e88dd1a820a2c6844007800217fc3dc872f00da002409d8017000e010c43b40098006220c01f8a828007017c2fa8001001222bc410800d03da17fc02987bb0f6e1b5c39c808700060a2c3078b3b03f6150c0c8800f0155000e02f8001001222bc410800d0bfe1ee40f685f5010e1cbc02980a3000622dc007818e8007002400088af104200342ff87b70e72004c08580028027017c00081ed0bea021c00d8014801b004c004c05f003e00642fc81cf010216bc3d787bb0ce61b5c0048163004200341fe805f02c6073c22f8d41006204d4469402182c6000441588cb02a6019c09a80208013017c00f85f90f6e1ce400085f503da021c04080090036028c00a882302a60a64066807e802b028c00781808013017c000801f0bf21edc39c87b10f861ebc4df8009003216c40e787f110562e0400a858d051608941108ab1086a103a00fc01f02c617e43d78025005208dc013881d005604d443c4029803e0d4c0148551103a00bc15d402982c617e401287af0eae00a402188688053017c0b1804f02a6019c09a84db005221e200fc611007e007a018c27902a62c0c5eb4021804224a2015c05f0eae0ea40df80e9015d0096000804f10e1000e02f80a3000207b42fa808700de345c0018085020e001200fc07500f60aea00ac001009201cc493400d80be17f41d487af079e26fc3c48077058a05f418c85d9014a0032004c0ad104d000e037800108ee00940048003097a0794222400988ee00940018031002a0fc42f980f6800300f400080c901a20b7c0388ce28003000402e80010176000409d862b0946002401585f70f6226c45e1801780be04ec0458b2f026218ac314809f0086040c5ab8b55011a254c00b80bf0065002602f80010276022c59781310c56027c0048b9f15f22d5400b8081003e1802016c08f09462a44053401f82a60c04181827b0131003e1c4804a801300bc0444001807a00dc02f8039076a0124000895d101e246405c883b0012025c0e7813512d203a409583ed003e1f44157800e803f017c0748163039e0d4c174815300ce136c58f811b0ebe1d6c1648cb10ce61cb42ed8184801f046c1644001809200b4000883d12be016c02f85fd0f5e26fc48e881303da23040da809b0b5e058c02a8047021a0032000c13100be00b402480010bf2163414587af0f761ec43db87570dae1f0c39c827d0b9216d40b1802b0076209c3e788211046073c3b1815300ce007c0fd813509b63104419800f18f500ee02f80c30076231c3f1809b114d00ee02f816300de054c033813506060c041ba84db02ce28bc08b8267016e024404d8093116e31ec209817b0cb1000601680490bf21ec43e189b100ea028c0378163008e00ac00084a30306041c0268afb007609aa026c05f003202042d78601009a00d40548401070900b6030804f005a220a030c0bd178100b6016804900261634027881d10ee3294434816302a6019c26d810b127621e2016c0a300c600b45ba887710d2182c2fe87b113621f0c00084a315de00ee030861a8003058c0378001016a12ec1e583c5009500b6016818b004a119a01cc037007200ec40780b9130e20ec0048097095a03542c6828b00d601f43e8406b80be0a2c0e7860b04fa06f43e087cb064e1b5c035407d80be002405c8097039e12b40a98301060609cc08b8119013201f415d836b06da2d8c0918ba504a6088c3688417030e07ec22089d081ab20ec1da805f14fa1f44157860b039e12b448c880f16c617740bd80d50e961d541a189bf0f121b5c3e3884d11ce0b2430d811501d2039c392801f075617042a540d5895a2bfc058c13512d100ee02f80b11026247441e803b009e220c04d88c100b70b4c0388be08077017c02d80631182220c040803a8163) (ReplayFast.packedGroup 1 0x370002016403280028003000400380490166000c005800501fe17ec3db87390f6226c43dd89b501ca04c41f387cf104e17d41478009019e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h28 h44 h52 h56 h58 h59 h63 h64 h74 h90 h94 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3924,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1014,(R u37 Z1909 37),(R u123 Z3083 123)⟩,⟨⟨(R u71 Z320 71),Z3996,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1187,Z2257,Z3375⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4083,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2439,Z3604⟩,⟨⟨(R u1 Z821 1),Z4159,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u37 (R u1 Z1677 1) 37),Z2760,Z3778⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3943,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1058,(R u37 (R u7 Z1971 7) 37),(R Z3183 u58 58)⟩,⟨⟨(R u7 Z343 7),Z4014,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1213,(R (R Z2325 u105 105) u125 125),Z3432⟩,⟨⟨(R u74 Z679 74),(R Z4101 u63 63),(R u74 Z679 74),(R u74 Z679 74)⟩,Z1558,(R u57 Z2506 57),Z3639⟩,⟨(R Z885 u26 26),Z1758,Z2798,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3960 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1106,Z2050,Z3300⟩,⟨⟨(R Z410 u10 10),Z4048,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1355,Z2362,Z3489⟩,⟨⟨(R u71 Z739 71),Z4120,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1590,Z2610,Z3691⟩,⟨(R u90 Z910 90),(R (R Z1843 u44 44) u52 52),(R u56 Z2863 56),Z3873⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z3978 u14 14),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u7 Z1146 7),(R (R Z2142 u10 10) u58 58),Z3324⟩,⟨⟨Z496,Z4065,Z496,Z496⟩,(R u90 Z1433 90),Z2389,Z3528⟩,⟨⟨Z787,(R Z4139 u63 63),Z787,Z787⟩,(R (R Z1631 u28 28) u64 64),(R u37 Z2706 37),Z3739⟩,⟨Z948,(R u37 Z1885 37),(R u123 (R u121 Z3026 121) 123),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3928,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1028,(R u37 Z1913 37),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z328 71),Z4001,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1194,Z2272,Z3385⟩,⟨⟨Z597,Z4087,Z597,Z597⟩,Z1502,(R (R Z2460 u44 44) u64 64),Z3612⟩,⟨⟨(R u65 Z840 65),(R Z4166 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1712,(R u56 Z2766 56),Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3947,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z363 71),Z4035,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1225,Z2335,Z3437⟩,⟨⟨(R u74 Z696 74),Z4106,(R u74 Z696 74),(R u74 Z696 74)⟩,(R Z1577 u63 63),Z2551,Z3651⟩,⟨(R u90 Z892 90),Z1773,(R Z2802 u120 120),Z3835⟩⟩,⟨⟨⟨Z156,(R Z3965 u14 14),Z156,Z156⟩,(R Z1124 u94 94),(R u57 Z2067 57),Z3309⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4052,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R (R Z1365 u28 28) u59 59),Z2368,Z3501⟩,⟨⟨(R u71 Z746 71),Z4126,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1595,(R (R Z2618 u52 52) u59 59),Z3706⟩,⟨Z921,Z1858,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3877⟩⟩,⟨⟨⟨Z290,Z3983,Z290,Z290⟩,(R u71 Z1161 71),Z2170,Z3331⟩,⟨⟨Z503,Z4069,Z503,Z503⟩,Z1447,(R Z2408 u63 63),Z3574⟩,⟨⟨Z796,Z4144,Z796,Z796⟩,Z1639,(R u37 Z2716 37),Z3750⟩,⟨Z966,(R u101 Z1891 101),(R u123 (R u121 Z3036 121) 123),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1044 u5 5),(R u101 Z1933 101),Z3158⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4005,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1198 56),(R u37 Z2281 37),Z3397⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4091,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R (R Z1521 u14 14) u26 26),Z2485,Z3616⟩,⟨Z864,Z1729,Z2770,Z3803⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3951,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1083,Z2022,(R u123 Z3244 123)⟩,⟨⟨(R u71 Z369 71),Z4039,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1250 57),Z2346,Z3449⟩,⟨⟨(R u7 Z710 7),Z4112,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1581,(R (R Z2565 u52 52) u58 58),Z3661⟩,⟨(R u90 Z901 90),Z1814,(R u56 Z2807 56),Z3859⟩⟩,⟨⟨⟨Z160,(R Z3969 u14 14),Z160,Z160⟩,Z1129,(R u57 Z2080 57),(R Z3316 u120 120)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4056,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R Z1388 u89 89),Z2372,Z3509⟩,⟨⟨Z768,(R Z4130 u63 63),Z768,Z768⟩,Z1605,Z2676,Z3712⟩,⟨Z928,Z1868,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3896⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3987,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1169 71),(R (R Z2194 u44 44) u59 59),Z3337⟩,⟨⟨Z519,Z4073,Z519,Z519⟩,Z1452,Z2418,Z3579⟩,⟨⟨Z801,Z4148,Z801,Z801⟩,(R Z1654 u94 94),(R u101 Z2736 101),Z3756⟩,⟨Z973,(R u101 Z1898 101),(R u123 (R u121 Z3040 121) 123),Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3938 u63 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1050,(R u101 Z1939 101),Z3178⟩,⟨⟨(R u7 Z339 7),Z4009,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u56 Z1202 56),Z2299,Z3424⟩,⟨⟨Z635,Z4097,Z635,Z635⟩,Z1553,(R u57 Z2493 57),Z3620⟩,⟨Z876,Z1750,Z2786,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1098,Z2029,Z3293⟩,⟨⟨(R u1 Z398 1),Z4043,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u90 (R u74 Z1328 74) 90),Z2356,Z3475⟩,⟨⟨(R u7 Z722 7),Z4116,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1585,(R (R Z2592 u113 113) u122 122),Z3668⟩,⟨(R u90 Z905 90),Z1825,Z2843,Z3863⟩⟩,⟨⟨⟨Z186,(R Z3973 u14 14),Z186,Z186⟩,(R u7 Z1139 7),Z2122,Z3320⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4060,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R u90 Z1424 90),Z2377,Z3519⟩,⟨⟨Z778,Z4134,Z778,Z778⟩,Z1614,(R Z2694 u120 120),Z3718⟩,⟨Z940,(R u37 Z1876 37),(R u57 Z2926 57),Z3900⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3991,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1182,Z2251,Z3353⟩,⟨⟨Z541,(R Z4078 u63 63),Z541,Z541⟩,Z1471,Z2430,Z3599⟩,⟨⟨Z810,Z4153,Z810,Z810⟩,(R Z1658 u94 94),(R u56 Z2754 56),Z3763⟩,⟨(R (R Z994 u28 28) u52 52),Z1905,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3925,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1017,(R u37 Z1910 37),(R u123 Z3087 123)⟩,⟨⟨(R u71 Z321 71),Z3997,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u56 Z1189 56),Z2260,Z3380⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4084,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2450,Z3608⟩,⟨⟨(R u1 Z823 1),Z4160,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 (R u1 Z1678 1) 37),Z2762,Z3780⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3944,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1060,(R u37 (R u7 Z1973 7) 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4015,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1219,Z2329,Z3433⟩,⟨⟨(R u74 Z683 74),(R Z4102 u63 63),(R u74 Z683 74),(R u74 Z683 74)⟩,Z1559,Z2511,Z3644⟩,⟨(R Z886 u26 26),Z1760,Z2799,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3961 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1115,Z2055,Z3302⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4049 u63 63),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1358,Z2365,Z3491⟩,⟨⟨(R u71 Z740 71),Z4121,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1591,Z2613,Z3692⟩,⟨Z917,(R (R Z1844 u44 44) u52 52),(R u56 Z2869 56),Z3874⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),(R (R Z3979 u14 14) u63 63),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u7 Z1148 7),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3325⟩,⟨⟨Z497,Z4066,Z497,Z497⟩,(R u90 Z1434 90),Z2404,Z3534⟩,⟨⟨Z788,Z4140,Z788,Z788⟩,(R (R Z1632 u28 28) u64 64),(R u37 Z2710 37),Z3742⟩,⟨Z954,(R u37 (R Z1888 u5 5) 37),(R u123 (R u121 Z3027 121) 123),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3929,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1032,(R u37 Z1914 37),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z330 71),Z4002,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u56 Z1195 56),Z2273,Z3386⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,Z1504,(R (R Z2461 u44 44) u64 64),Z3613⟩,⟨⟨(R u65 Z843 65),(R Z4167 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1723,(R u56 Z2767 56),Z3786⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3948,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z365 71),Z4036,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1231 u120 120),Z2340,Z3439⟩,⟨⟨(R Z702 u94 94),Z4107,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1578 u63 63),Z2560,Z3654⟩,⟨(R u90 Z895 90),Z1787,(R Z2803 u120 120),Z3841⟩⟩,⟨⟨⟨Z157,(R Z3966 u14 14),Z157,Z157⟩,(R Z1126 u94 94),(R u57 Z2070 57),(R Z3311 u120 120)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4053,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R (R Z1366 u28 28) u59 59),Z2369,Z3505⟩,⟨⟨Z758,Z4127,Z758,Z758⟩,Z1601,(R (R Z2619 u52 52) u59 59),Z3707⟩,⟨Z922,Z1861,(R u56 (R Z2882 u52 52) 56),Z3879⟩⟩,⟨⟨⟨Z293,Z3984,Z293,Z293⟩,(R u71 Z1163 71),Z2188,Z3333⟩,⟨⟨Z509,Z4070,Z509,Z509⟩,Z1448,Z2409,Z3575⟩,⟨⟨Z798,Z4145,Z798,Z798⟩,Z1650,(R u37 Z2719 37),Z3752⟩,⟨Z968,(R u101 Z1892 101),(R u123 (R u121 Z3037 121) 123),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1046 u5 5),(R u101 Z1936 101),Z3166⟩,⟨⟨Z334,Z4006,Z334,Z334⟩,Z1199,(R u37 Z2284 37),Z3401⟩,⟨⟨Z628,Z4092,Z628,Z628⟩,(R (R Z1523 u14 14) u26 26),Z2486,Z3617⟩,⟨Z865,Z1732,Z2771,Z3806⟩⟩,⟨⟨⟨Z88,Z3952,Z88,Z88⟩,Z1091,(R u56 Z2023 56),Z3247⟩,⟨⟨(R u71 Z370 71),Z4040,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1251 57),(R Z2351 u14 14),Z3469⟩,⟨⟨(R u7 Z713 7),(R Z4113 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1582,(R (R Z2567 u52 52) u58 58),Z3663⟩,⟨Z902,Z1817,(R u56 Z2810 56),Z3860⟩⟩,⟨⟨⟨Z161,(R Z3970 u14 14),Z161,Z161⟩,(R u7 Z1132 7),(R u57 Z2083 57),Z3317⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4057,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R u90 Z1421 90),Z2373,Z3512⟩,⟨⟨Z775,(R Z4131 u63 63),Z775,Z775⟩,Z1606,Z2677,Z3713⟩,⟨Z932,Z1869,(R u57 Z2923 57),(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3988,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1171 71),(R (R Z2195 u44 44) u59 59),Z3339⟩,⟨⟨Z522,Z4074,Z522,Z522⟩,Z1468,Z2420,Z3589⟩,⟨⟨Z803,Z4150,Z803,Z803⟩,(R Z1655 u94 94),(R u101 Z2742 101),Z3757⟩,⟨Z976,(R u101 Z1899 101),(R u123 (R u121 Z3041 121) 123),Z3916⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3939 u14 14),Z35,Z35⟩,Z1051,(R u101 Z1941 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4010,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1203,(R u101 Z2304 101),Z3425⟩,⟨⟨Z644,Z4098,Z644,Z644⟩,Z1554,(R u57 Z2497 57),Z3632⟩,⟨Z877,Z1752,Z2788,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3957,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1100,(R u56 Z2030 56),Z3294⟩,⟨⟨(R u1 Z401 1),Z4044,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2358,Z3477⟩,⟨⟨(R u7 Z723 7),Z4117,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1586,(R Z2593 u122 122),Z3670⟩,⟨(R u90 Z907 90),Z1831,Z2850,Z3864⟩⟩,⟨⟨⟨Z187,(R Z3974 u14 14),Z187,Z187⟩,(R u7 Z1141 7),(R (R Z2138 u44 44) u58 58),Z3321⟩,⟨⟨(R u74 Z488 74),Z4062,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1425,Z2382,Z3521⟩,⟨⟨(R Z779 u14 14),Z4135,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1620,(R Z2695 u120 120),Z3721⟩,⟨Z943,(R u37 Z1879 37),(R u57 Z2927 57),Z3901⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3992,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1183,Z2254,Z3359⟩,⟨⟨Z546,Z4079,Z546,Z546⟩,Z1472,Z2434,Z3601⟩,⟨⟨Z811,Z4155,Z811,Z811⟩,Z1659,(R u56 Z2755 56),Z3769⟩,⟨(R (R Z995 u28 28) u52 52),(R u37 Z1906 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3926,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1019,(R u37 Z1911 37),(R u123 Z3088 123)⟩,⟨⟨(R u71 Z322 71),(R Z3998 u63 63),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u56 Z1191 56),Z2266,Z3382⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4085,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1497 u94 94) u125 125),(R (R Z2456 u44 44) u64 64),Z3610⟩,⟨⟨(R u1 Z828 1),(R Z4161 u63 63),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u101 (R u65 Z1692 65) 101),(R u56 Z2764 56),Z3782⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3945,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1064,(R u37 (R u7 Z1974 7) 37),Z3198⟩,⟨⟨Z360,(R Z4016 u63 63),Z360,Z360⟩,Z1220,Z2330,Z3434⟩,⟨⟨(R u74 Z685 74),Z4104,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1564,Z2541,Z3645⟩,⟨(R Z889 u26 26),Z1763,(R Z2800 u120 120),Z3830⟩⟩,⟨⟨⟨Z141,(R Z3963 u14 14),Z141,Z141⟩,Z1121,(R Z2060 u120 120),Z3303⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4050,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R Z1363 u28 28) u59 59),Z2366,Z3495⟩,⟨⟨(R u71 Z742 71),Z4122,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1592,(R (R Z2615 u52 52) u59 59),Z3696⟩,⟨Z918,Z1855,(R u56 Z2875 56),Z3875⟩⟩,⟨⟨⟨Z287,Z3980,Z287,Z287⟩,(R u7 Z1149 7),(R u74 Z2161 74),Z3327⟩,⟨⟨Z499,Z4067,Z499,Z499⟩,(R u90 Z1435 90),(R Z2406 u63 63),Z3545⟩,⟨⟨Z790,Z4141,Z790,Z790⟩,Z1637,(R u37 Z2712 37),Z3745⟩,⟨Z956,(R u101 Z1889 101),(R u123 (R u121 Z3028 121) 123),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3930,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1034,(R u37 Z1915 37),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z331 71),Z4003,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1196,Z2276,Z3388⟩,⟨⟨Z618,Z4089,Z618,Z618⟩,Z1509,Z2483,Z3614⟩,⟨(R u65 Z849 65),Z1726,(R u56 Z2768 56),Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3949,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z367 71),Z4037,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1233 u120 120),Z2341,Z3443⟩,⟨⟨Z705,Z4109,Z705,Z705⟩,(R Z1579 u63 63),(R (R Z2562 u52 52) u58 58),Z3656⟩,⟨Z897,Z1788,(R Z2805 u120 120),Z3854⟩⟩,⟨⟨⟨Z158,(R Z3967 u14 14),Z158,Z158⟩,(R Z1127 u94 94),(R u57 Z2074 57),(R Z3312 u120 120)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4054,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u123 Z1374 123),Z2370,Z3506⟩,⟨⟨Z764,Z4128,Z764,Z764⟩,Z1602,(R Z2643 u113 113),Z3708⟩,⟨Z924,Z1865,(R (R u56 Z2883 56) u64 64),Z3881⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3985,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1165 71),(R (R Z2191 u44 44) u59 59),Z3335⟩,⟨⟨Z512,Z4071,Z512,Z512⟩,Z1450,Z2411,Z3577⟩,⟨⟨Z799,(R Z4146 u63 63),Z799,Z799⟩,Z1651,Z2722,Z3753⟩,⟨Z970,(R u101 Z1895 101),(R u123 (R u121 Z3038 121) 123),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1047 u5 5),(R u101 Z1937 101),Z3167⟩,⟨⟨(R u7 Z335 7),Z4007,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u56 Z1200 56),(R u37 Z2285 37),Z3403⟩,⟨⟨Z629,Z4093,Z629,Z629⟩,(R (R Z1525 u14 14) u26 26),Z2487,Z3618⟩,⟨Z868,Z1734,Z2773,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3953,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1094,(R u56 Z2025 56),(R Z3261 u125 125)⟩,⟨⟨Z386,Z4041,Z386,Z386⟩,(R u57 Z1253 57),(R Z2353 u14 14),Z3470⟩,⟨⟨(R u7 Z714 7),Z4114,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1583,(R (R Z2589 u113 113) u122 122),Z3665⟩,⟨Z903,Z1818,(R u56 Z2813 56),Z3861⟩⟩,⟨⟨⟨Z163,(R Z3971 u14 14),Z163,Z163⟩,(R u7 Z1135 7),Z2086,Z3318⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4058,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R u90 Z1422 90),Z2374,Z3514⟩,⟨⟨Z776,Z4132,Z776,Z776⟩,Z1608,Z2687,Z3715⟩,⟨Z935,(R u37 Z1873 37),(R u57 Z2924 57),(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3989,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1172 71),(R Z2218 u105 105),Z3351⟩,⟨⟨Z525,Z4076,Z525,Z525⟩,Z1469,Z2424,Z3591⟩,⟨⟨Z804,Z4151,Z804,Z804⟩,(R Z1656 u94 94),(R (R Z2748 u113 113) u125 125),Z3760⟩,⟨Z982,(R u101 Z1901 101),Z3052,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3940,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1054,Z1958,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4011,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1209,(R u101 Z2311 101),Z3427⟩,⟨⟨(R Z647 u69 69),Z4099,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1555,(R u57 Z2499 57),Z3633⟩,⟨Z880,Z1754,Z2796,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3958,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1102,(R u56 Z2031 56),Z3296⟩,⟨⟨(R u1 Z402 1),Z4045,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1341,Z2359,Z3479⟩,⟨⟨(R u7 Z725 7),Z4118,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1588,Z2594,Z3689⟩,⟨(R u90 Z908 90),(R (R Z1839 u44 44) u52 52),(R Z2855 u120 120),Z3866⟩⟩,⟨⟨⟨Z188,(R Z3975 u14 14),Z188,Z188⟩,(R u7 Z1143 7),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3322⟩,⟨⟨Z493,Z4063,Z493,Z493⟩,(R u90 Z1431 90),Z2383,Z3524⟩,⟨⟨(R Z780 u14 14),Z4137,(R Z780 u14 14),(R Z780 u14 14)⟩,(R (R Z1628 u28 28) u64 64),(R Z2698 u120 120),Z3722⟩,⟨Z945,(R u37 Z1880 37),(R u57 Z2928 57),Z3902⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3993,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1184,Z2255,Z3372⟩,⟨⟨Z551,Z4080,Z551,Z551⟩,Z1473,Z2435,Z3602⟩,⟨⟨(R u1 Z814 1),Z4156,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u1 Z1666 1) 37),(R u56 Z2757 56),Z3773⟩,⟨(R (R Z996 u28 28) u52 52),(R u37 Z1907 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3927,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1023,(R u37 Z1912 37),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z327 71),Z4000,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1193,Z2267,Z3384⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4086,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2458 u44 44) u64 64),Z3611⟩,⟨⟨Z833,Z4165,Z833,Z833⟩,(R u101 (R u65 Z1698 65) 101),(R u56 Z2765 56),Z3783⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3946,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1067,(R u101 (R u71 Z1988 71) 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z362 71),Z4034,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1222,Z2332,Z3436⟩,⟨⟨(R u74 Z689 74),Z4105,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1565,Z2547,Z3647⟩,⟨Z891,Z1765,(R Z2801 u120 120),Z3833⟩⟩,⟨⟨⟨Z155,(R Z3964 u14 14),Z155,Z155⟩,(R Z1123 u94 94),(R Z2061 u120 120),Z3306⟩,⟨⟨(R u65 Z424 65),Z4051,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1364 u28 28) u59 59),Z2367,Z3496⟩,⟨⟨(R u71 Z745 71),Z4123,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1594,(R (R Z2616 u52 52) u59 59),Z3701⟩,⟨Z919,Z1856,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3876⟩⟩,⟨⟨⟨Z288,Z3982,Z288,Z288⟩,(R u71 Z1158 71),(R (R Z2164 u105 105) u122 122),Z3328⟩,⟨⟨Z500,Z4068,Z500,Z500⟩,Z1445,(R Z2407 u63 63),Z3572⟩,⟨⟨Z794,Z4142,Z794,Z794⟩,Z1638,(R u37 Z2714 37),Z3746⟩,⟨Z958,(R u101 Z1890 101),(R u123 (R u121 Z3029 121) 123),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1041,(R u101 Z1932 101),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z332 71),Z4004,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u56 Z1197 56),(R u37 Z2278 37),Z3390⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z4090,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,Z1515,Z2484,Z3615⟩,⟨(R (R Z859 u89 89) u113 113),Z1727,(R u56 Z2769 56),Z3801⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3950,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1080,Z2011,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u71 Z368 71),Z4038,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1248 57),Z2343,Z3446⟩,⟨⟨(R u7 Z707 7),Z4111,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1580,(R (R Z2563 u52 52) u58 58),Z3658⟩,⟨(R u90 Z899 90),Z1791,Z2806,Z3858⟩⟩,⟨⟨⟨Z159,(R Z3968 u14 14),Z159,Z159⟩,(R Z1128 u94 94),(R u57 Z2076 57),(R Z3315 u120 120)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4055,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R u123 Z1376 123),Z2371,Z3508⟩,⟨⟨Z765,Z4129,Z765,Z765⟩,Z1604,Z2675,Z3710⟩,⟨Z926,Z1867,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3895⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3986,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1167 71),(R (R Z2193 u44 44) u59 59),Z3336⟩,⟨⟨Z515,Z4072,Z515,Z515⟩,Z1451,Z2414,Z3578⟩,⟨⟨Z800,Z4147,Z800,Z800⟩,(R Z1653 u94 94),(R u101 Z2729 101),Z3754⟩,⟨Z971,(R u101 Z1896 101),(R u123 (R u121 Z3039 121) 123),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3937 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1049 u5 5),(R u101 Z1938 101),Z3168⟩,⟨⟨(R u7 Z336 7),Z4008,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u56 Z1201 56),(R u37 Z2287 37),Z3408⟩,⟨⟨Z631,Z4094,Z631,Z631⟩,(R (R Z1526 u14 14) u26 26),(R u57 Z2490 57),Z3619⟩,⟨Z871,Z1735,Z2784,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3954,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1097,(R u56 Z2028 56),Z3291⟩,⟨⟨Z387,Z4042,Z387,Z387⟩,(R u57 Z1254 57),(R Z2354 u14 14),Z3472⟩,⟨⟨(R u7 Z716 7),Z4115,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1584,(R (R Z2591 u113 113) u122 122),Z3666⟩,⟨(R u90 Z904 90),Z1822,(R Z2832 u63 63),Z3862⟩⟩,⟨⟨⟨Z164,(R Z3972 u14 14),Z164,Z164⟩,(R u7 Z1137 7),Z2117,Z3319⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4059,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R u90 Z1423 90),Z2375,Z3515⟩,⟨⟨Z777,Z4133,Z777,Z777⟩,Z1609,Z2689,Z3716⟩,⟨Z938,(R u37 Z1875 37),(R u57 Z2925 57),Z3899⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3990,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1175 71),Z2250,Z3352⟩,⟨⟨Z540,Z4077,Z540,Z540⟩,Z1470,Z2427,Z3598⟩,⟨⟨Z807,(R Z4152 u63 63),Z807,Z807⟩,Z1657,Z2753,Z3762⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3941,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1056,(R u37 (R u7 Z1962 7) 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4012,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1210,(R u101 Z2317 101),Z3430⟩,⟨⟨(R Z651 u69 69),Z4100,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1556,(R u57 Z2503 57),Z3635⟩,⟨Z883,Z1755,Z2797,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3959 u63 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,Z2033,Z3297⟩,⟨⟨(R u1 Z405 1),Z4047,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1353,Z2361,Z3488⟩,⟨⟨(R u71 Z733 71),Z4119,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1589,Z2607,Z3690⟩,⟨Z909,(R (R Z1842 u44 44) u52 52),(R u56 Z2862 56),Z3868⟩⟩,⟨⟨⟨Z247,(R Z3977 u14 14),Z247,Z247⟩,(R u7 Z1145 7),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3323⟩,⟨⟨Z494,(R Z4064 u63 63),Z494,Z494⟩,(R u90 Z1432 90),Z2386,Z3525⟩,⟨⟨(R Z782 u14 14),Z4138,(R Z782 u14 14),(R Z782 u14 14)⟩,(R (R Z1629 u28 28) u64 64),Z2700,Z3724⟩,⟨Z947,(R u37 Z1883 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3905⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3994,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u56 Z1186 56),Z2256,Z3373⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4082,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1487,Z2437,Z3603⟩,⟨⟨(R u1 Z817 1),(R Z4157 u63 63),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 (R u1 Z1672 1) 37),Z2758,Z3776⟩,⟨Z1001,(R u37 Z1908 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
