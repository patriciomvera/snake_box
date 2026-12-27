import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 155653) (lf 106114751783081) (lf 140202833862871) (lf 1695879)) (node (lf 46731190542357) (lf 549471593488007194) (lf 1941613) (lf 11274936360)) (node (lf 2080595991) (lf 1646665) (lf 68727732019293) (lf 126456320278586)) (node (lf 30239724199971) (lf 122060287959190) (lf 3326235) (lf 126458870415456))) (node (node (lf 1122439) (lf 3959840787) (lf 1925349) (lf 16912539772)) (node (lf 116560313417877) (lf 16980123805) (lf 62129856929895) (lf 109962706092076)) (node (lf 35736342732825) (lf 12175328519692063703106) (lf 140203706269886) (lf 138551351017536)) (node (lf 468400752277372936) (lf 119311307448473) (lf 3178821) (lf 139654083887216))) (node (node (lf 24740957888517) (lf 105015642742935) (lf 1071984270166769830) (lf 15302066200)) (node (lf 17593863946260) (lf 140200551833775) (lf 508967238281003056) (lf 13893009460)) (node (lf 2617548835) (lf 1712335) (lf 16980385985) (lf 131954818023496)) (node (lf 1417261) (lf 122060556427418) (lf 3211615) (lf 1417261))) (node (node (lf 5436088337) (lf 136901614297241) (lf 136904835915945) (lf 116558702215196)) (node (lf 32437673631771) (lf 46734412161093) (lf 8523800631) (lf 14362787894)) (node (lf 10773132750418740527108) (lf 5704933395) (lf 3326211) (lf 14363033684)) (node (lf 16040583343) (lf 123709890978005) (lf 11274616839) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 132503030833321) (lf 1843297) (lf 1753223)) (node (lf 29139004465157) (lf 12953542813) (lf 68727060930637) (lf 123156577386536)) (node (lf 14966595743) (lf 468418346611146760) (lf 8389492828) (lf 139650460008506)) (node (lf 88859811120685952352403462) (lf 123709622509781) (lf 3178789) (lf 139653010145376))) (node (node (lf 1122313) (lf 29140413874196) (lf 1925283) (lf 92369177608216)) (node (lf 30238650343447) (lf 16979959965) (lf 69826572574767) (lf 123156845821996)) (node (lf 53330676293661) (lf 128657491869900) (lf 17114833089) (lf 15033172035)) (node (lf 8560081976655523119240) (lf 136903761928345) (lf 3162443) (lf 8560081976655523119240))) (node (node (lf 647199) (lf 101167352037526) (lf 66527500755017) (lf 138548666662936)) (node (lf 101715094462613) (lf 532528) (lf 8892402629997261095088) (lf 15302295604)) (node (lf 11208532131) (lf 1712209) (lf 16175079617) (lf 14227767375)) (node (lf 59926403964965) (lf 68725718605909) (lf 3195245) (lf 59926403964965))) (node (node (lf 10805715081) (lf 136901614280857) (lf 132506789388457) (lf 126454307012636)) (node (lf 1286173) (lf 117111747322053) (lf 16711884985) (lf 131953610063926)) (node (lf 99517413499043) (lf 50583239802900) (lf 3244303) (lf 131955623329876)) (node (lf 62125695688745) (lf 139103322218709) (lf 12080021511) (lf 62125695688745)))) (node (node (node (lf 2483200005) (lf 3691421747) (lf 53332622934096) (lf 1867911)) (node (lf 83417800140907063963435012) (lf 12550774941) (lf 13429734148749316948012) (lf 136350717116456)) (node (lf 14966579351) (lf 119310502125705) (lf 69827243663455) (lf 13893107776)) (node (lf 100617059360931) (lf 136904298930391) (lf 3227943) (lf 16913301628))) (node (node (lf 40133852274697) (lf 101167217803412) (lf 1062977070777794724) (lf 102264782405656)) (node (lf 118208171548823) (lf 106115691405495) (lf 110620845065368920025317422) (lf 136350985551916)) (node (lf 53330676293649) (lf 7315497029) (lf 17114734817) (lf 16643981379)) (node (lf 32438747504683) (lf 6376104027) (lf 3293515) (lf 32438747504683))) (node (node (lf 1433745) (lf 101717107974313) (lf 66528037642281) (lf 98966515908636)) (node (lf 101715631349897) (lf 4362469408) (lf 1007699) (lf 138550545711156)) (node (lf 1351717) (lf 62128917192777) (lf 1144050660901912768) (lf 1867855)) (node (lf 3288719399) (lf 53332555767837) (lf 3309935) (lf 3288719399))) (node (node (lf 1812127763) (lf 7084382990303170461848) (lf 136905372803273) (lf 139648446742556)) (node (lf 414348759850500116) (lf 125358017413317) (lf 8389615707) (lf 105565599039546)) (node (lf 125906229469349) (lf 121510599237781) (lf 3178773) (lf 15034138720)) (node (lf 35737416605713) (lf 139103053717661) (lf 12482723847) (lf 35737416605713)))) (node (node (node (lf 73735) (lf 3959873587) (lf 15101321437) (lf 16107233392)) (node (lf 117108525703317) (lf 12953493661) (lf 139104396091565) (lf 100067101294636)) (node (lf 53328528793629) (lf 7969930299079227113608) (lf 69827176546398) (lf 15302393920)) (node (lf 26940786663461) (lf 136903762043033) (lf 3260721) (lf 138553901154406))) (node (node (lf 110512261243017) (lf 64874877435926) (lf 531481937547149350) (lf 10201194520)) (node (lf 963857191877664902) (lf 105015911309487) (lf 62129856946225) (lf 102266661453876)) (node (lf 106113677893785) (lf 663631) (lf 16980582625) (lf 14362935368)) (node (lf 10994736874783114616866) (lf 4501428942933745877018) (lf 3195219) (lf 10994736874783114616866))) (node (node (lf 927837191354318982) (lf 106115288719513) (lf 128108608659625) (lf 10469531676)) (node (lf 7969822190145161576596) (lf 565315) (lf 8523817079) (lf 12214362166)) (node (lf 24741763391493) (lf 132506252353737) (lf 3227907) (lf 16643981391)) (node (lf 12819243183) (lf 68725718556701) (lf 10200743943) (lf 12819243183))) (node (node (lf 29139004465171) (lf 67074169126954) (lf 8855486620552901755048) (lf 102265856147496)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 8523833403) (lf 116560715481146)) (node (lf 30239321546787) (lf 120960574849172) (lf 3277079) (lf 16644751480)) (node (lf 62125695639569) (lf 69825498701855) (lf 548871) (lf 62125695639569))))) (node (node (node (node (lf 286725) (lf 132503030849705) (lf 123710025162911) (lf 14227767303)) (node (lf 29138736029701) (lf 104466155389082) (lf 68727060930667) (lf 13892911144)) (node (lf 6375596055) (lf 468418346611163204) (lf 68727664902236) (lf 131953878499386)) (node (lf 56628540203047) (lf 118761685827734) (lf 3178785) (lf 131956428636256))) (node (node (lf 1237127) (lf 1482805) (lf 1876131) (lf 17046683655)) (node (lf 1237015) (lf 12148121757) (lf 69826572574827) (lf 11543371820)) (node (lf 53328528777241) (lf 1794253) (lf 17114833145) (lf 139650862661696)) (node (lf 468400752277356552) (lf 136903762026649) (lf 3195205) (lf 138555109113976))) (node (node (lf 253969) (lf 855785096552431766) (lf 1908841) (lf 126454038577176)) (node (lf 13745371906056) (lf 9371810785588751483038) (lf 508967238012370992) (lf 116560312827956)) (node (lf 2885984291) (lf 1695943) (lf 16712081633) (lf 136352864600136)) (node (lf 26941055131685) (lf 1810525) (lf 3277151) (lf 26941055131685))) (node (node (lf 5436219409) (lf 106115288703129) (lf 128108608430249) (lf 14362574876)) (node (lf 32437539397651) (lf 46734143692805) (lf 7986798647) (lf 123157516910646)) (node (lf 95119098552483) (lf 12470404363979179180050) (lf 3350935) (lf 123159530176596)) (node (lf 1450033) (lf 139103053766869) (lf 11275395112) (lf 1450033)))) (node (node (node (lf 1327238) (lf 106114751733905) (lf 53332690051105) (lf 15033171975)) (node (lf 46731190509573) (lf 12550840493) (lf 68727060930605) (lf 15302197288)) (node (lf 10671579287) (lf 128106595147973) (lf 2072813) (lf 12885450816)) (node (lf 100616656707747) (lf 119311441764553) (lf 3227941) (lf 15436906598))) (node (node (lf 22541666164741) (lf 3557064724) (lf 128658297356450) (lf 94568200896536)) (node (lf 10256524826167014998022) (lf 1135012671697354908) (lf 69826438324327) (lf 15302230060)) (node (lf 35736342700049) (lf 5436448837) (lf 17114800369) (lf 1867843)) (node (lf 8560118005452542083208) (lf 9150593986187843240136) (lf 3195211) (lf 8560118005452542083208))) (node (node (lf 9961593105864873607174) (lf 855785096552431766) (lf 66527500754985) (lf 139648178307096)) (node (lf 119307280507029) (lf 532512) (lf 1007735) (lf 126455917625396)) (node (lf 1351843) (lf 53331750395977) (lf 1144052860462170304) (lf 14228774996)) (node (lf 15906218125) (lf 68725718605853) (lf 3309933) (lf 15906218125))) (node (node (lf 11879456905) (lf 106115288604825) (lf 136904835899593) (lf 131951865233436)) (node (lf 18143888236565) (lf 125907840344261) (lf 136904768684216) (lf 136351656640566)) (node (lf 125905692565667) (lf 46734747664404) (lf 3260687) (lf 136353669906516)) (node (lf 62126769446959) (lf 123709890928797) (lf 12080701492) (lf 62126769446959)))) (node (node (node (lf 4630683653) (lf 3959857203) (lf 53332622934048) (lf 15435874311)) (node (lf 83418980732527781374738436) (lf 16980074669) (lf 13429788191944845393964) (lf 138549740404776)) (node (lf 14966841503) (lf 128106595147913) (lf 572024230805094494) (lf 116561118134336)) (node (lf 127005875298467) (lf 123709622509721) (lf 3309863) (lf 17047519358))) (node (node (lf 40134926082057) (lf 1499191) (lf 1892455) (lf 105563317338136)) (node (lf 118209782161559) (lf 106115691372719) (lf 8855513644349823500462) (lf 138550008840236)) (node (lf 87046200935750735069642768) (lf 7315628109) (lf 17114734785) (lf 16912449603)) (node (lf 32438613270563) (lf 6241869851) (lf 3342667) (lf 32438613270563))) (node (node (lf 1302663) (lf 101717107974297) (lf 62129453998121) (lf 100066027552796)) (node (lf 119309428007049) (lf 12953575601) (lf 1007667) (lf 139650057355316)) (node (lf 29139809902627) (lf 53331750363153) (lf 3162371) (lf 1867983)) (node (lf 7449485359) (lf 68725987057741) (lf 3252619) (lf 7449485359))) (node (node (lf 1220629) (lf 9150449853405433594024) (lf 136905372803241) (lf 94569274638376)) (node (lf 414348759850450956) (lf 125358554316997) (lf 8389615675) (lf 12482797626)) (node (lf 125906229502117) (lf 120960776315076) (lf 3195157) (lf 1867990)) (node (lf 62126769446957) (lf 9298167940976811278492) (lf 12483354682) (lf 62126769446957)))) (node (node (node (lf 188423) (lf 3691405347) (lf 15101304993) (lf 16643981319)) (node (lf 117110136316053) (lf 16980123829) (lf 139104127590573) (lf 102266124582956)) (node (lf 35736342749209) (lf 8560262138234951729288) (lf 69826908110942) (lf 126456722931776)) (node (lf 26940786647049) (lf 136904298930389) (lf 3309873) (lf 139653412798566))) (node (node (lf 756688309946753158) (lf 531454995955236886) (lf 128108608413863) (lf 116558433779736)) (node (lf 1253401) (lf 105015911309471) (lf 62129856913457) (lf 105565196386356)) (node (lf 123705863938201) (lf 647239) (lf 16980582593) (lf 123158724870216)) (node (lf 102816082665643) (lf 14967087323) (lf 3342675) (lf 102816082665643))) (node (node (lf 2214731785) (lf 136902151184567) (lf 136905372803303) (lf 109961632350236)) (node (lf 7969822186296669536392) (lf 581699) (lf 8121147495) (lf 109963377180726)) (node (lf 29139809902597) (lf 132505178546321) (lf 3252619) (lf 16644694136)) (node (lf 16040468655) (lf 68725718491165) (lf 10201653272) (lf 16040468655))) (node (node (lf 46732801122323) (lf 67074169126938) (lf 7449976939) (lf 105564391079976)) (node (lf 2214846491) (lf 963883583378350214) (lf 8255266875) (lf 14362820666)) (node (lf 30239724216359) (lf 119311441649815) (lf 3195163) (lf 16913186940)) (node (lf 62126769446929) (lf 12913153249393756454942) (lf 1105987) (lf 62126769446929))))) (node (node (node (node (lf 286739) (lf 106114751766697) (lf 140202699612375) (lf 14228185172)) (node (lf 46730922074117) (lf 12953542837) (lf 62129722712109) (lf 116559507521576)) (node (lf 10805829783) (lf 468414498119122952) (lf 8389607532) (lf 136351925076026)) (node (lf 88858040197222780681601030) (lf 999917878962077846) (lf 3211553) (lf 136354475212896))) (node (node (lf 1368199) (lf 3557179428) (lf 1925351) (lf 17046757502)) (node (lf 17044108140563) (lf 16980025517) (lf 62129856929839) (lf 116559775957036)) (node (lf 35736342732817) (lf 1925325) (lf 17114833137) (lf 14227767363)) (node (lf 6789194545579406164104) (lf 136904298930377) (lf 3211591) (lf 139654620758136))) (node (node (lf 385041) (lf 104465954168998) (lf 66528037642343) (lf 131951596797976)) (node (lf 17593863946248) (lf 1581121) (lf 508966138500743216) (lf 14362771508)) (node (lf 3422855203) (lf 1827023) (lf 16712081601) (lf 138551887888456)) (node (lf 59926672416811) (lf 53332555817045) (lf 3318163) (lf 59926672416811))) (node (node (lf 2951695242168969035784) (lf 101716973658265) (lf 136905372803301) (lf 123155772080156)) (node (lf 50031738724379) (lf 11953832472922519257092) (lf 2039929) (lf 15302311990)) (node (lf 99517145063587) (lf 1744981) (lf 3162383) (lf 15302557780)) (node (lf 35737416622125) (lf 121510733455517) (lf 11543085063) (lf 35737416622125)))) (node (node (node (lf 1409359877) (lf 132503030800529) (lf 53332689952801) (lf 15033491552)) (node (lf 46732801187861) (lf 12550840477) (lf 62129722466349) (lf 126455112319016)) (node (lf 14966579355) (lf 110514274869385) (lf 2072797) (lf 109964048269376)) (node (lf 100617059377319) (lf 136903762043093) (lf 3260709) (lf 16107995248))) (node (node (lf 40133852209157) (lf 12416622741) (lf 15638241477) (lf 98966247473176)) (node (lf 10256632915856606773254) (lf 1135012671697289372) (lf 69826438324271) (lf 126455380754476)) (node (lf 53328528744465) (lf 7315529805) (lf 17114800353) (lf 15435874371)) (node (lf 8560118009301034123400) (lf 9150593986187708924056) (lf 3244363) (lf 8560118009301034123400))) (node (node (lf 1187975) (lf 104465886920854) (lf 57731273269289) (lf 92369446043676)) (node (lf 119307817394327) (lf 4362469408) (lf 974931) (lf 131953475846196)) (node (lf 1368227) (lf 62128917192781) (lf 1144052860462039232) (lf 1753167)) (node (lf 8707655931444491223180) (lf 53332555767885) (lf 3211631) (lf 8707655931444491223180))) (node (node (lf 1543675923) (lf 136902151184537) (lf 136904835899561) (lf 136349911810076)) (node (lf 51129505521691) (lf 125908377215173) (lf 8523849851) (lf 138550679928886)) (node (lf 125906229436579) (lf 414377900465750036) (lf 3293455) (lf 138552693194836)) (node (lf 35737416605737) (lf 139103053717709) (lf 12214255623) (lf 35737416605737)))) (node (node (node (lf 4630814725) (lf 3557187619) (lf 53332622835744) (lf 15436144742)) (node (lf 83418980840616371454885892) (lf 16980074653) (lf 130307900350637) (lf 139649252048936)) (node (lf 1318945) (lf 128106595131529) (lf 69827176611950) (lf 14362869824)) (node (lf 8486285992611741450374) (lf 136903762043081) (lf 3309867) (lf 131956831289446))) (node (node (lf 92919001391241) (lf 30239925518358) (lf 531485236149411910) (lf 10201096216)) (node (lf 118209782210711) (lf 106115691372703) (lf 9372026984762365821102) (lf 139649520484396)) (node (lf 106113677910169) (lf 14027432133) (lf 17114603713) (lf 17046683715)) (node (lf 58827831877675) (lf 6376087635) (lf 3178833) (lf 58827831877675))) (node (node (lf 1433735) (lf 136901614297269) (lf 66527500509225) (lf 102265050841116)) (node (lf 6789122479188201341064) (lf 12953575585) (lf 679987) (lf 102266795671606)) (node (lf 29140078338083) (lf 62128917192721) (lf 3187075) (lf 15435874383)) (node (lf 7449468971) (lf 68725987057693) (lf 3187075) (lf 7449468971))) (node (node (lf 29138736029715) (lf 9150449853405299277976) (lf 132506789159081) (lf 98967321215016)) (node (lf 10537312397) (lf 1630279) (lf 8523833451) (lf 12482895930)) (node (lf 1368103) (lf 120960776315028) (lf 3277077) (lf 15436791910)) (node (lf 35737416572945) (lf 1826911) (lf 12885426183) (lf 35737416572945)))) (node (node (node (lf 319495) (lf 3691405331) (lf 15101272273) (lf 16644104312)) (node (lf 117110136348821) (lf 12953428125) (lf 130307497500845) (lf 105564659515436)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 17114718399) (lf 131954281152576)) (node (lf 468400752277372964) (lf 123709622493337) (lf 3326257) (lf 136355548954736))) (node (node (lf 900803498022609030) (lf 64874877337622) (lf 16040911047) (lf 14362542104)) (node (lf 18143619768341) (lf 140200551866551) (lf 62129856716849) (lf 12080144436)) (node (lf 8265006124671624773776) (lf 778319) (lf 16980517089) (lf 15302459464)) (node (lf 129204227498147) (lf 14832853147) (lf 3277149) (lf 129204227498147))) (node (node (lf 3288473609) (lf 101717107875993) (lf 132506789404873) (lf 10469629980)) (node (lf 7969822190145161576584) (lf 680003) (lf 8121147447) (lf 12214460470)) (node (lf 29140078338053) (lf 8855446076609906966672) (lf 3260675) (lf 16912449615)) (node (lf 12819226791) (lf 105180088500219139439820828) (lf 10469212167) (lf 12819226791))) (node (node (lf 15944596496389) (lf 67074169061402) (lf 7315742763) (lf 11274838056)) (node (lf 2214846487) (lf 1035941177416278150) (lf 8255135803) (lf 123157785346106)) (node (lf 56628003282983) (lf 122060287959238) (lf 3244315) (lf 17047404670)) (node (lf 91882494582086001678942224) (lf 12913288357382577569822) (lf 13422878792) (lf 91882494582086001678942224))))) (node (node (node (node (lf 9518817198302440767492) (lf 97318390276241) (lf 9371954918371161129118) (lf 1753095)) (node (lf 46732801155093) (lf 12953542829) (lf 68726792478765) (lf 14362673192)) (node (lf 12819112095) (lf 468418346611163144) (lf 8389607516) (lf 138550948364346)) (node (lf 88859811084653856798556166) (lf 122060220711062) (lf 3277089) (lf 138553498501216))) (node (node (lf 1630343) (lf 3557179412) (lf 1892515) (lf 85772107743256)) (node (lf 30238247673875) (lf 16980025501) (lf 69826572574823) (lf 14362705964)) (node (lf 53328528777233) (lf 1925339) (lf 17114833121) (lf 1753155)) (node (lf 8560118009301034123428) (lf 136904298930329) (lf 3342663) (lf 139654889193596))) (node (node (lf 385055) (lf 104465954168982) (lf 62129454243881) (lf 136349643374616)) (node (lf 17593863929864) (lf 4362469408) (lf 16175194289) (lf 123157382692916)) (node (lf 2886000675) (lf 1958095) (lf 16711950529) (lf 139651399532616)) (node (lf 24741897609229) (lf 68725987057755) (lf 3342687) (lf 24741897609229))) (node (node (lf 9731940489) (lf 136901614280873) (lf 132506789388489) (lf 15302098972)) (node (lf 10404368998033204142098) (lf 11953868503918561476612) (lf 16712016089) (lf 126456051843126)) (node (lf 125905424130211) (lf 50583239802948) (lf 3211535) (lf 126458065109076)) (node (lf 35737416622121) (lf 123709890928845) (lf 11543830572) (lf 35737416622121)))) (node (node (node (lf 2483101701) (lf 8855301943827497320592) (lf 53332555735073) (lf 1867783)) (node (lf 46732801122309) (lf 16980074677) (lf 68726792233005) (lf 131952670539816)) (node (lf 12819095703) (lf 114912455614601) (lf 2089087) (lf 12885549120)) (node (lf 127005875314855) (lf 119311441764505) (lf 3211559) (lf 16644866168))) (node (node (lf 22541666230281) (lf 12148056213) (lf 128108474179749) (lf 100065759117336)) (node (lf 100615985504407) (lf 1135012671294636188) (lf 69826438291503) (lf 131952938975276)) (node (lf 53330676293657) (lf 6241755205) (lf 17114800321) (lf 16107044931)) (node (lf 8560118009301034107016) (lf 1794139) (lf 3260747) (lf 8560118009301034107016))) (node (node (lf 1302673) (lf 106115288719541) (lf 66528037642313) (lf 94568469331996)) (node (lf 119307280507017) (lf 4362469408) (lf 974899) (lf 136351522422836)) (node (lf 1400995) (lf 53331750395921) (lf 1144052859925168320) (lf 15033172047)) (node (lf 3288719403) (lf 68725987057749) (lf 3285391) (lf 3288719403))) (node (node (lf 1812111379) (lf 136901614182553) (lf 128108474212521) (lf 138548935098396)) (node (lf 51129237069845) (lf 125908377247941) (lf 8389615723) (lf 139650191573046)) (node (lf 125905692598437) (lf 50583239688212) (lf 3326223) (lf 139652204838996)) (node (lf 62125695672361) (lf 121510330736797) (lf 12214919222) (lf 62125695672361)))) (node (node (node (lf 1105927) (lf 3557187603) (lf 53332488618016) (lf 16107044871)) (node (lf 99516339658901) (lf 12953493677) (lf 132507057823917) (lf 98967589650476)) (node (lf 35736342749213) (lf 8560262142083443769540) (lf 69827176611934) (lf 123158187999296)) (node (lf 1384489) (lf 119311441666201) (lf 3178801) (lf 136354877866086))) (node (node (lf 110511187435657) (lf 64874877435942) (lf 531485236149411878) (lf 109961363914776)) (node (lf 819742003801809030) (lf 140200686117047) (lf 1974385) (lf 100067638165556)) (node (lf 88521223381137) (lf 14832738501) (lf 16980582641) (lf 116561655005256)) (node (lf 58827831861283) (lf 6376087579) (lf 3342673) (lf 58827831861283))) (node (node (lf 1433759) (lf 106115288719529) (lf 136904835916005) (lf 105563585773596)) (node (lf 7969714099905612644488) (lf 12953526433) (lf 67078128812082) (lf 105565330604086)) (node (lf 29140078370853) (lf 101553901283135817486237712) (lf 3195139) (lf 16107044943)) (node (lf 7449468967) (lf 68725718556749) (lf 3219847) (lf 7449468967))) (node (node (lf 46730922074131) (lf 1531963) (lf 136904835670185) (lf 100066832859176)) (node (lf 14832345237) (lf 12027736546106338197510) (lf 8523833435) (lf 13893058618)) (node (lf 25841275035683) (lf 118761551593620) (lf 3211543) (lf 16107880560)) (node (lf 62126769446953) (lf 69825498701915) (lf 12886007872) (lf 62126769446953)))) (node (node (node (lf 581639) (lf 3959840803) (lf 1892581) (lf 16912449543)) (node (lf 98966516727957) (lf 16980123821) (lf 1957999) (lf 11543273516)) (node (lf 53330676293663) (lf 876635) (lf 17114587327) (lf 136352327729216)) (node (lf 468396903785332744) (lf 136903762026697) (lf 3350935) (lf 138554572243056))) (node (node (lf 900812294115631238) (lf 531454995955236886) (lf 15503777959) (lf 123155503644696)) (node (lf 18143619751945) (lf 140200551866527) (lf 508967238281003088) (lf 12080242740)) (node (lf 1335331) (lf 909391) (lf 16980517057) (lf 126457259802696)) (node (lf 1053944579064422562) (lf 14967070875) (lf 3342685) (lf 1053944579064422562))) (node (node (lf 3288604689) (lf 136901614297257) (lf 136904835915977) (lf 13892812828)) (node (lf 7969822190145161560200) (lf 1613893) (lf 8523800679) (lf 116560447045686)) (node (lf 10773096719422698307588) (lf 6107603027) (lf 3285391) (lf 17046683727)) (node (lf 16040452263) (lf 105181121531399715726917660) (lf 10470088732) (lf 16040452263))) (node (node (lf 29139004497941) (lf 549471593488007194) (lf 7449960491) (lf 109962437656616)) (node (lf 6375612447) (lf 1035945575865442438) (lf 2072701) (lf 15302344762)) (node (lf 56628540153895) (lf 999917878962077846) (lf 3277083) (lf 15302656096)) (node (lf 97318524526761) (lf 123710025195735) (lf 1105999) (lf 97318524526761))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6417342f7803e0bda056c01b015902ae00d80aa862b008418a403f804200fa01dc021007500f6010803c86830d041ae40b9804602e205bc023016d06560128194868f0d1c2594345868a101a25ac347096904361a2810c8217008c085492f9132141a496c5490cc924ae23d8512925315e42b5c56b0095214e00388530aed249e1e78506924b085c10a815b0ab5248e1b084d69243021c3e4491f810e230a3efc3fb06421f7c2e045578aae001a48ec7b30dfd246e228878c83f312fc26284a303f21f8248cc211046d243626d88d88aa7001c0af85530baa1622406c393101917361ec890c8b5702343db457d81ce09fa24ec3cf1045125624e84950651156607380070ab215f22ccc321096216ac2eb85cc8b0f16642e78586922f0fd41be491584b2091a465c25d1195244e2fb88da8def02cc1bf42438046009412145f38dee17ca488c087044d243e1e18822892f125c218490d811a22e2480c21110ce24022c1c583009520f601180271079160e2b285d50b05242e38c88671175242624b816f0861100e058840306fd241e2538436870b0be41c248fb91f61c022d4c5a90641241604388b8920700a406b4901883e1ab247fc6ad11fb107c355456b8b9e15aa47dc41f0dfd23e6108886691ef137411c48f5883e1a2a479c3c3118123c637288ef883e1b9a476c615001523ae3ca88e9883e1e32473c3c311ad239620f879291c7107c320487789b221da15ac41f0e310ace15a82b300b123860ab868a91bf00940138440889310041be420b84161154224868c841719fc225873e8403082c10048dd8726215246dc82104892156200885491b322ec38c48d78916142246ac50711a713441b348d189161e32467c41f0dc9233620f8780919709140c68059015e091a464c781118f107c3bf48c5831e0922461c4cf044d23062768506917f028c1c048bd883e1e522f9c5f300b122ee20f871a91730cd411348b7814622d61fa8380916713b428b48b18baa154c00348af831e00e40d648ad8f36138c37748ab811a225644a8226915313cc453c3d50a0d16ce2d98320914b13ac238854e9147095412348a18c4a10ac3c9481f8492091c0ee881e86230e041888386913f01fc063489d810e031a18ac3150079226e1e78368913313441b448978152029c3e0489589aa0da2449c3f5070d22460c587dc911f07cc16745678ace012a446c46b0f25222e0c7824490f7020443d48898a721e222d6c5ad0641221e09082ca910b02cc1c14883825e0302440c39909d521fe0fb82d090fb02cc123487b824621e601980c690ef136c3cd4875816609741234873810e0daa438c18b048916be2de855f8642157c2d7486f82ea10e2436c2130f9521ae229830786a20c1a434c0b30491219e271817f046d219624587b28477006c00e823a90c70f8c1bc4571810e08aa049c0070126154c2ea857087ff0ffc1be4861822a0b2a42fc151044921762ef842a8407080c02c48578bbe215a42dc42700152166333841f0cd1215e215866690ab02cc1c045a985ca16a42ea85a08aab15542d4832090a7175c2ab485189da14121dfc4e1094e111c3d6405b80ba016c167410d821a0efc203484f810e146e11384d506d5146628d84cb0a31213627c82789097133c269851683bf1da429e876283b7077c0ed81ac9093138411c484789e609ea19ac4d30a0d0bae1758334908b16ac190484382e21902420c21904f520fe0b882309073026441c483d8706182241dc09901ad1ebe23b87ae829306b40a481ae90730fc41ba483782ce06aa41ac46b0d1520ce3458831883e1a32417c445063b203c3204319829a002a175c81706360c74175835c85e70bcc18c482d8f6208c2415c2f9070520a61ec882389e6141a19ac8230669209e1cf84ea904b17dc215871890470c7418d82e906b920860c5800a903f041c02c481d8bee10aa40dc00b1033062c124481786820d0c18e45e78bce10ac35542018402016240ac6c90bd610aa409c47709d50cd618e831b066a0bca408c3650141203e20f8642901b10041c0480b883e1b2a404c5770af7175c2bd48078c32002a402c61d0015200e1e18374900317ac00547ff8d16178c21547fd88d613aa3fdc5e700151fe61e8836e840b09ac10247f78c821fd62ed842a840b08140d247f384ca09ac35d474b8c0a1d2c02c47f18bee002a3f7c5f300151fb629387168fd71aec368853b0d9d1fa63b1876f0a5a1daa3f3c26904ca1a423f2c3a9072e1de23f1c33705e11f8602583210ace1f7e2eb85aa864f0c9c1f947dd848a092408780b88fb70fac1ba442f89ce10bc1bb47d984d21f5e1d184ea8fab0f44094841281e703cc11842cd82520b320a7c14f0015042e08580b68fa707b43e8c12105a11f3e0c78245088210940f084b48b4f0f64283456f8b4e158e02585630add1f361ea84128f97055c11247c98426089a3e3c12f05951f1609482ca8f8707b4163442b8846002a079c16d001503c60a5842a81c3135413c404181e603c402080e301c21f06003804b0aae175c2b347bf899a0da22adc0070ab3156c2ac47bd842608923ddc21104491ee60f181a88f6f084411347b5800e0c842ac85d30b591ece27985048ac3001c2b185608b2f012c0fe85650baa165a3d8c16500151ebe13384ea8f5b05fc21b47ab85da0dca3d4c1f30591) (ReplayFast.packedGroup 6 0xbc4bb80c3018e04ac0bc80a70a2e0d7c0dc86bb0a821b1a0dcc213045226d40a9815b0aae17041ae41798dae1504371400389b212344c984f9136e000c44389c71276145c28a8219080e219c11b835f014e05ec0bc81b90ace128c2bd87bf81ce0ff2246c4f9137226ec060400389b2264c27c89b70a1e1f2435b86bd0d76086420389530a8214fc28b8515046e029c00186c70d9a0d7c251817b0f7e11440dc848d0acd26f64de88871276248432882a90d2d274629e86cc939f04fc40049c789b2273427c85171392271a4e6c1f5139704ac16749c98236040c06049c789b213e428b835f124217a44db89c10d8e14f436689b1138b15ac4e1c5c306b90d7e1af83b106d1270627c89b7025e220c16781e70ad615e40568221124526f6119830512421aec2a0853f0d9a26f404082a10ca10ee61af83c507ee0ee24dfc21f028609fa4dec4d913621b1c4d985e909f226dc150865110f6048c4d6485390a602b24ddc4f90206145a4dcc0ff0a2d26be4d78566936f0cfc19e8512936b0b7426b49ad8182031c4bb802b0ace15ac2b98579135a02b24d9c4f912eb0fe428b448d83de25d4242848d0b6125d626284c1069a25d24d8c4f9095214524d7c9230aad26b61b0836906d60f341724305860a1a4c4d686908d071a0c19449ad8c5214ec29c89ab934e19ea4d4c5370d1d269e3e38688860b0c144d2c7911347108c3024705874a1c124d0c17504890c16182899a933f129c26f8512933b0d7c1e28368881b130c206851893371e3c4ccc42310090c16182853b0a6e1c4c4cbc94b0ed125f63b387eb883e1d92182c97d0fd60c121bdc37b04911c463888328932b055c35549938036006406147eb810e14dc3f587c90e051fae29d87eb12421bc24c7c98f07051fae29c80870f921faa4c8c157045526261ab85550b69255e23287188d831b0419440b9848a092408780b8928b04bc0908664860b25f429d85390a6e0c1438e87c70f051fae4a386fc860b14ec18289570dae1fac4c487150a76251438c498f816a0d141be494592de14ec38d84a7088e09544a289830e1a0d44152869d03de130a4c6c16d0fe1262e04083d106d1262629d82b492af25f40fb8956930f07740ca498584aa13aa4c1c46b072a13aa4b3c4df094e13e428a49578a6e14e44ab82cf025e259a4c0c3c512ff0f342d9497d8a7614dc4a6863292f30d4c1a5897892eb128c2d8430385be0bd4181490b872a1c1622f84ea8adf137c2538514860b0c142b787068ba3107c3cc456f84321742182c305121615bc382490b860a242c4ba497b8f2e165620f878e8373012c2b585950afe06e42be49758e3e14a43d2853f12ea1e724bcc3f707f21f824bbc02f025a031a4bac4f90f1e138428a84a712e7107c3cb490b860a242a3dfc40902461efa485c53b121525c61b0836892170864485496f8a76148c391494f876e039a182c3050ed6191c3828921060a253c4a8c93b0d61253e4a88305860a253c3b6864912421c1a4b6c07f044d253e4a785390a6e257c49ec21112210c1649e83050e0d252649d86b2860b0c143b645d190ce1e6423fc41f0f210ff627c85150502075423f804b0ba20ff2182c649060a1e9c296852b0f0e251c3cf43058432219c3cc877b0eba1ccc30f84e1080e08dc051817b09621d144a487870a861e7c0fb8453059e00cc0548304929304bc4a482ce92c722d428b4949806607d44b18952927b24f4154894892d71bf44a3870292d30a943164967854a1b1a4b2c13f100d258e04280c6860b04ac4a9833b05c60c124b0c34d0fc1257e3b189470ed1257617a837e9293252449e495b92761a5a4acc5370d9924f64ac893c9013039c40480aa92b314e429b895792761aa44a386ae92ab109c1a1495389c2086420385998b3208da4a4c94912a31e8c15286ce92932524324894f8a6e2536322894b83ee0b224a4c8870cde14e429b86650cd6251e097887e8f7f020406380c1005600bc4a383d1082e0dbc19c82d90b321efc11b49478e521d3c3c48599127121ae019886a8b3305ec2cc42c7825e0b1a4a2c53b0a721c5a4a1c46b0e3116660bc85988adf1bc429d870686770cec2b782f6928313e428b493f8c9e24ec326493d8c5624ee0f682c89273138411b49378d0219f43e0493583d6120c3f0493389da22cc16582c90a0e03fc1d8835d00be158c2e3493182c6062c1248245015e0ae402c8035040e069244bc215042e156a424c5090a0a0f2c1ed84ef0b59211610882389057183400546058c42002a2efc5db0015175e2f7800a8bab181400545d38c12002a2e7c5df00151726308800a8b8b189400545bb8bc6002a2dcc5fd0015167e2ff800a8687009c00542ff86860bfa17dc34305f50bf61a182fc85ef0cec16d82f68b3b167c2ce45818b3e1602190c5c50641012e2e2804a800f173c003458d8b9e16322c8c5d30b21162e2e9858a8ad3175c2b445b18bae21122abc5d70aad168e2eb85c88ae7175c2d1456d8bae15ca2b2c5d50ac90d8e2dd83628ad316e41b143218b620c82025c56d009515962b2804a8abb15a402540078aba001a3e7c2510f9d166600d889689670cfc2cc44b1872a20aa203c2191091062600e8188830b00740c24187803a061a1b1c2dd06c50d5e19c835685cb0b6417243fd867e12c21fdc33d07f90d7619e83fa85cf)) (q (ReplayFast.packedGroup 6 0x1240fb84f30fa21984282848b00c30a8c352404983ee13cc02482cf025626ec28285070916122424183c900c209f404280bf0342068c00e81410aba162c0b0427d932626b43f040e18ea21cac30787e080b70c1400086790d0a18a4349805b0a7e14f44d5405b8c52016c33d86930536248433a405b8c521a4c490867500b60204153864c80b70b1434786930bc21a04272827d0a1e136427c89b103f2154428b840902b2016c070427d8d2a149c4d3422983f60b3a110c12b0ab907e626c848c837307b43594001934a00040dc863a83bf107c3b341b98df206e43b481df0a7e1f1c38941b983721b0c4a5886d0e260a7c35241b985360a94389802f92761a92015c80b0d910006000863100561bc401786b9053e15c40ab869a8337225c2d6402f85361bc2015c6310dea1bcc2f881b903f21ae4043894b0e0614f437e812f018e00ac01782cf03ce066c1148897109627242ae41f98c620a94153869b0fa61952017c02f01c106e631887090a4e14944b54001800206e431981f90c5a21b414f862a83f30a6c31941e9824e105a0dcc94b0c8a14f431f893b0c561f141548626836f084c13d4189850207e2001c19d001e0682000c00300020204002893b020105e64da82190db105de1e2841282030a6c4e9404583da0012000c003060a0114000802f12ee05dc08080e18256031a000c00101c205dc4a5810082ef14a42a0878882031fb439140e1814a1e8429e8788814b149c292878280c30ce419f84c28093046c43f4005854a0a9c32740018092000426784cb000a0474060810104f50126030812f036d001600084cd05022674024812f10fe001431185250c2d00160978879037215942b585b50b860012024c001099a0a041b584db09ba128c228804902f20b8c0f489bc8093114402480a503d20622052c9930aca0cec2d082e500660c1a024c451132626744d685b10aaa159c2d080c305c900064ce89930002012408e88790182031c08180a5020200ac20983cd135a038426884fb0b520daa070c0e109aa09ea070c9ad06d6135c10f88b101c10006000812f02ee06e60f382ce82ef04bc0db80c7005621e44418993128e05da0dbc339067a10520bbc12f135a15942b585b50b8615e40bb84d506c216640564177933a0a04002c35707f61052000c99d135a01842518451000207a40c480050b620d341e684c506620dba002c451018607a44ce89ad000a13441b5828102f216a2070c5a105c9030e0f4803306a206840eb84c2800b17042bb81e908a2264c4ce80e106c20fec0618005005605da0c4c4a50982121414d82a50d3905de4ce89ad0b6615542d081768187030c0d0817b015905de2c0899d135a15840bb81a1033a00cc17287f901ce26fa070c1e9132626744d6836b050203840bc84d7043e156c45885ad0b421294261835105c905e601580150345038611084d680c31d7c294870e8003264c4ce89ad0ace000426884fb050216c2000c9930ad6170c2b3857b0096164c2b285a108a226744d6800100c2135410c821f06d20dac4c582810aae005407385b10056067c0638189081e128425f847d04f901864d6857b133a0fec00285b100c200ac0638123037101862bd8993133a26b42ab81b70afa21ec17287f8800b0d341e6841080030014000822102f1011626c84f9136e264c24689ad008a0b1428b8515139a221c1af806101c2056425784ad06ba17042bd85b1050213541b087be85030da4197836a83f3157c2de83de82b30d7c4e240e1939a26b4246899309f226dc09789c1018e00ac4a9406189b213e44db850f09ca12dc4d885510ad610244e1404581c225dc14084d9005e031c030805f12ee01144d6848d1326114426281a10986068c23d84a70282056426a821904420dac0c480150aae163a0acc141135a13e449181f90b46155c00a815906de0ccc24941f98b8224aa070c1f901c20a0614087170a7a1c72140c5410a7e1e0a070c4d9135a12344c984f9136e267407080c1018e00ac4a983fd0a2a075425689650502135410f822106d215844bf4965933a26b403880ad0aee15ec2d880e7079a1fe4195841687fb26b427c89b70ace275c4db89d481c3136427c83fd0a2e145420581d501c20da21fec4d9135a12344c984f9136e159c1fe84d50432087c110836906d6155c1e689ae87fb136424684f9136e264c2b585790ace15ec091899d135a135c1b080e707fa02b4061802b12ca274e153865692cb14fc4b243fd89f226dc43383fc92cb25942ab41f983f2274a4ebc21f0442155a4eac56b0af2248c05649d389b2123427c89b7132626c42b585c3125526be17189bc925713e428b835f06b907e626c89b1135a123427c89b703f224aa4d6c2dd05b20daa495c0c7005621e44c98953135907e626c899d1326123427c89b71362159c2bd8451024607e426a8361037107e64ce89b706d20dac1e6840f08160b640fc892b0b6106e6073827a8007000c4d780870da6274c0dc49af935e1f2436989d38a4e149436389470d99271e08d82ca937b264c2b2856b0b4215e41728001005602b406149bb83ce0b224d7c7c90371128e25187230a4a1c72251c5290a7e1e820dcc6d30a521aea0bcc9b5132626ba001c30509b213e44db89bd0006021c04080850d6e1af43288953139a0a8435d400389b213e44c9848d0006) (q (ReplayFast.packedGroup 6 0x1f7601287dc85ff009c17f42fd804e0bf251ac1310ab928ce0068092946321c44024a2f831620122ebc42d06e50c0e180838d0bae0c0c1b945d7871a263c2eb8372945b008c01383829457182444885d2837f06fc0e64a29831e02e217dc02705f5185630a889111d9289e1588244831b063415c82448fdb27ac1c6846d08c20bf410687ed131d289620f86c885e30c94178437b86f613aa511c3530262105a510c113070d287e2768512943b208412447bf8f7e0dda50dc023004a0922107c3d50a1101ae0d3806b041d0b060c682c10489208601288209257122c428410f821e24aa50cc4df142f12bc28a49ff93fe091250ac1650ba527f64fe8244942714dc3c14a118f3e148c3d04a0f8e2a07cc3534a0d8e3607cc3564a0b8e3207cc3554a099412151429d879e94131c7429b8720940f1c642a2878c8b3b16742d94a058fe215144034a03804200940d64a0189c225d42b349ff8316174a496c92d09d527f60c58604925b0e942a7423f843208fa1b6c2dd05b20db22bfc13104f2050c0e787c089f715ac2bf87e101ce13ec13d402d810600b406348df832609223eec43b05f901ae0d3806b0355076e0c781db048a118427587dd098f078425ac18f08c212d44fe84c703591f760c78461125a237c17d83a90fb9147627688a683b71184275837b031e27f40d681db098e063c25ac425048a147425a437b831e0dec49649fd8042216a4fdc02310b5197e32f832893f3136428b446388c60be422049f78016174c1a18023070d27d60ba81a493e70d44208424b815e092a4f8c0b3071e0e0a4f7c3d500fe22e24e2c3cb138922ae1e888aa820b037c08280da93db01e411349eb871a13aa4f4c38d06e9279e27784870a0924d60fd84891269279626589a7844e269c28349e387d61eaa4f0c38d0979277e1dd83448fb702743ed49dd86561f824edc17f13b3138448c41998422066416449d7878e1422440c26f1101275623684ea93a7118427549cf878e271627885069387122428449c18a0e141419983c70b5926fe2708211033308dc0cc8224937b102c45949af82621f824d5c45709d51f7e0fa87de934f01cc401498b84560894041889692ff159c2ae8557112e01d4113497d879e24124b2c477104d120e241896492d707ac49a87e112cb13bc2824925845624941134961810e226a4a9c1230f9924b62308440925714740f082c290270e54409492388b613aa43dc09b02e608c240ec3810a3e091a3f6c323077616d23f1c09b046110561a88414897b0e0c1be8111016d0d5625e835509ea14523e9c4f50fa51f7e09882d08fa713dc3f0435586aa2582261c35108a6130a3e8c2511121030609180c08f7f1f8c1ba45d786460bc22e5c11f0595028606e80db026e0282106c38d06f9080e10682028b8713e4383417d82fa1f822dec09906e916d617883728b5f134c28a45a984a609222d1c21b043a155a2d0c2ed06ed0dbe1b7899d05c21f822cfc27904f611f407385810b650206040812110f1166623583a51309164e2a387808b1f0954118458b83ee1f421dcc169100d016e10c886680930124225805b11f5039607283b8890b0f64460405b8092112c4be805b00921214225845111d6152424e88c8890b0124225831d00b60124228844b0b16121445d458b890a1c622bec42311d9159607e8103082503ee07d82ca8aab11f413c44c5876222ca256c6e50846175a1afc35f0ea103ee07d827a8923074c25943638bba19643f0435f8846167a024c049063f1bfc21187ee809301243fb40bf879e2302024c05b017e012430187250e921b0c18f821309e61f2411288230a0a01d404181530666156c2d683b304f50cbe26d81de863f084c392860309e60c7c197871309221da4299876f09b21f2411280750106054c26b856106c50cbe3a487250c0613cc1978763095a1da4298876f06be11ec42844ad89e612462418504865f084c0978227059e01d404181f503ce271c112856703f3054c2ab404989e6012449085050a0e1b342f486bd0d7e0f3c19983c90d8e152429886bb0da626ec4e389cd06be11ec3f0404989e60cbc02489210a0a141c35e86bf09060f3c1e486c70b6614d436981f900ee021435e85e9139e1582024c92100921aea05fc05b09e602fc2488769095a15243b1850707aa0a6433044c188f61452256c7490e4a180c27987131376271c4e685050a0e158c19984ad0b660f1c1d887630a621dbc26c88b2895b1c4c279850508f60d7c3b78531094b1f1c3b1449189e6129428383d9079e0a64496866a8643124419085ca87fb0ff43bf44a5890a20920fcc5b10b8207e426c835d0a2d121627989bb0a0a141c1e78333079212144e384a5139a12b425f85310982136428b89330bf21f7a260c6230e6a1f8225fc6170e5e1f82256c60b0e521f82252c33f0e9e1d5c1af85310ebd1216279847b06be1212251c6b5054619c2250c66b05461aba249c66505461aa2242c3fb07fa1214246c4230b891216298840f8846201a1fec42310550fee3c6877f0a621e4a1afc4d90a2902fe02d84f3017e0d7c389850509160a5c35243df8b5e0f721afc4f30a0a141c24583d907be0d7c38c43df903a0d7e14c82970c9d0d3620f8876865f0f5c2448502860f05cc0b687fa860b0ce419e841085cb0b7416c836682c308ec2f640bf8446) (ReplayFast.packedGroup 6 0x148c297852b0e421a4c3a28a11025e00cc3a983f50ef627941c68a83070108f6056814f12de08f41b2882709fe2224297852b0a5a28a45264889904e13fc3c485470a8622344964827953222243d3423d89ca053c3f4882708d608f45544a998a4614b43c3496f899a2aac043889b15560d940a788830a4614ac508852f15321c82441c14f0d2a1e9c441896e955702b45558aad09ce11ac2388aa90a5e1c64557c4ff081203144f24aad89fe1024056814f104e1dbc297852b13ca1c4a555c14f154e209c2358aa90a461e42554c14f0f252a9e3b785230ed929fe53f8aa5950e1dd2551c78109c61b8a550c1f3058d2a7e0ab81ed03452a763cc84e30dd92a6e36f84e30ecd2a6625b840913c92a5e3c584e30dc92a561c1802308552a4e53f8774837f0a440df4a9194fe107c3ba4a8f90fe04bc3bf4a89813e0dda53fc4e30dc129061c6839b0ee109c647089950ce502b6300852d015a097c13886e309c62322138c2710c02148c29787c714bd09c613886010a461e443008523015a097c37684e30ba102b6300852d0a5614bc29180ad1452297a4f2c9e51481297e0a784cd149a1c844b08712945328a43448a418d2625f43424a29899e2794488876293cb02ec11184cf13ca251c53149e592221db2056c4e90c0214bc29180ad018a1c82056c601015a148c349827189d20312056c6010a5a02b41fe40c5899e2792056c6010a5e02ec11182710a5602b44a3878c815b08cc300852b09d2148c26584cf044e0894039808300ea054c2d080ad058e07dc3bb89e90786141a056c12f0c3e1ccc3cf8745000e00cc2bc80c50ea6040c05648c7829e231c391442d87220fac1b9842d0f25281e1f587aa8c03053c45042018c02080224ac6010929080e30082029263180449843298c020ca2159c6010565232e30088ca903f180440f47cf8c021f3a02cc60100b1231e2c587a09107053c29c85370f12251c3d044b583d60b2216bc0871105053e53f830309be053c16b8775071a2a220a7c2d7029e02ec25a83910d0e097c51444b59482021c50388c714be12d4545c7c9063d297e04384cd0ee2226c3bd4a4181760b5c503825f031e12c43f54a07918e0b5c0a784cd0d0e1a24349838d12c21a124c7c921063d231e29d841f0e32164e3e3877e896b097c1bd818d096912c61c680b885af0b5c181c4e109be23c216bc4df029e0c0c16b445388c227aa181c14f0606118422b868a8607053c1b588f485af1a343c5825f13a9053e26c88c705ae12c450382d709be1e2c16b84e10dca065c05d859305ae263c25887191482297c18084530a1e151c12d89eb0efe053c1a8831f121e143c1814a5f89c2297c36d82f913c1297e12d890b0e79290616b8772931f290416b8a8a829f0e3452f82b10876053a16bc4df09b2263c4b942d585ae0b5412349e380ea15823d5c38b0f55263e25884df1176164c26f850f13c6151c12d841f0eea0e344f5898305fa08344c783bb0bad278e26f84e10b2602ec37386e10a8e1b8c4f0854505ea0be4374886b0db5164e26f8a7f14822a343b3859313c614ec3cc4a8d923e1faa545c53b0f21290625884df11b1278e1e78a408327064c40244b189b212c4463c4df12f512c63e384df09620c0446387750f020bf41c88383004610ac26f878a918f231c2a1841f14c1231e3e388c689631f1c26f84b10eea1e0439f89e31513247c3b349e38722150c3ca858b0f16278c33444b1950e1f1c46384cf0962150c3a0858b0cb6247c39b83eb13d227ee0398226896327ec2584a87883e1dca542c4df12e529062668a409507028c0624a8191820f0c5214a7f89be13644bd4a7d899e089232fc3f107c60fb432f4a7b88c209bc3eb436b84be13aa0a2c57109aa05141b5801512fe272e0fd89ca845304c41144a7984ae091253bc0750106158253ac0390f7d29ce0a087c0891312241ed8508948b29141154753825e1052217c09b04d21f642178230895712ac19046018c0210ac3a94a7184a608c2537c38906f929b6098856294d705fc11a4a69829a0652533c1f10fc129962d881e503e2159a49cc2191271289e0ba8a2682cf0e64320406b82ce11b403542fb874a0e4417d4a638ed21b34322897d0f0529864a5878c847b14b43bf4235847a133c11a4a5f84b6289a52ec355116e145a434c26110d1296e172807b0aad103620682ce94b31b343ca8a5793b61ba252ac68903ee1e0a229c4b708a61a2a529c6cd0ade1b2a223c68b0f16111c3c644538f1a114c39e4a5187320ea417d4a4f89961412526c7230a5a1c5a525c6ef0a5a1b8a524c7a50f0a14c43ce4a478f260c9e295878c864b0c941934a458112225a521c39f0f55290604383688393084c13f82250392141251fc15d112d06a623481a8947b0bf41c1414f87060834011810d029e0a0a51dc2551473286c42d497988e2209a4b5c15b02a6156a2c1c583026524de425886686ab1384422433986720d523e8c0090fa124c6004893086f711841bd436f83f625aa1b6c36d06dd056619e8158902f0cf44bc47ad89c61eb2061c45301850bae40b82ea897f1d5c25f43638cba0d8a000c197000124c612e89309123178449b481f9436207a1bdc25f06f513f6004889081cb13f4072433b84be274a11fc4e1047d076e12f81da803f007c19d4a37812e177a3adc75b0651)))) (q (q (ReplayFast.packedGroup 6 0x13ac4858573047a1b942708792847b02cc1c187dd10d1053e136825b0c01031606282f70dd6138c4bd40c585ee007c062814f152608f4137839913aa2a5a11ec62f09c6190a0a7c0c5150e118420f88810ae502c606c80df016200d402c40c585ee053c2d28a7f047a0c9c17e8523153a0e6422488ad07320312456c837153511262248aa2864f0ad40a78889064d2236295852d0f050c9e20f83269113252c47a488381321efa11ec14f05ee169453f8399103a08f454b48378996249a11ec4cb0a5a148c5518a9d047a249c54d481d883e04722d2c01f0c5e138c18e42f7803e0bdc32385a504ba1de40598a2f049120360c7825d0491169617b871f003e191c0a7881d0166203441b87a3003e191c26585a50a0d21e626584cf137603ec2b381f5059120de34885270f0a14943ce8a7d02ae1ac40fb82cd055219b2406c80d0f0916961e7876b071e169240ec2f70ef1115e2e98453831620da17bc14f0a5a053c22b887905ee114c2b9413d80a204f2229c0b30732098440e42f790f20bdc130845285ef148c43c801f0c7e192400f84cb05ee0e3444142f7803e132c267888905fa089c0398883041a0ddc20282f69113007c265823d1107249c31d423d899e0bb411e48798a461dec3b8801f0c7a132c43c83a310d521e63b884cb018a21ae49387608fdb26ac38c445790d61fb422b857308770e6421d41f9899e089c112801100f607e2435c7ed08ae1dca2bfc11f0afd209e01b80588fdb053c291841f0ae609843eb877f0eb71e4426589270ec9053e0a7875b0f3722b426f84e10dcd1d6e47284e1119d1d4e3be84e10dc1180632584e10c5d131e230847705f9110622084c70489124623d84908b4b0f0c1ea8375013219b20a7c14f0f1e2a143d2443b90d210ec442457d85fa2212281c50313d511f600f88e2829f11f40a7878b09be1e4a0a7c47d029e15cc258847d0ee515ce00f864089630e6405984eb09620e0a281c9f1096310ec434447d829e007c20f81af04ae114e1cc80b3130628f212bc77d09be1dd20d7c64b09be190a0a7c01f04c2192c01ec4df0639007e12b875b09b61e2c12b875b09b6007c0a7803d035e0cbc20080bb0446133c22989110ecd114e1c4837d05fa0bb43a9442d89ba233a0d3c1e3034d0d3608d897e84af2a34543801f0712114a0d7c8770f49007e00f8601069a136c26e84b1035e1b9c15b825710e223b21a6c03d0c0212c40d7801f0f2e138c3758257056e28c2197c77909b61dd20d7c1af09ba12c430088cf003e063c15b8a78861315f43c542f78842030a177c2bd049906fe23e827e803f007c01e81be858f0e240618372803f007c1638535058e007c5548535069a00f40a785350f49007e48f801e85cf115439e401f8eb6007c1978764803f007c3ad84db0f16007c08ec4270b91007e3ad84db119a18043ad84db058e007c20f85330f29030e1778328803f1d6c06184db083e1dd400f842d0e7d030e30080c30f2214a416340c38c021d6c16384db0a52174200fc03308aa136c2658351018621ac18482f705be16942b9801f00e6020c1bc82e707860cc4281401f92ee21e408e801e8eb700f43c7803d13310b1e16384db10660b1c26d88d9099e2444258860112961d6c298879a8f43107c17e479b8eee1da41c480c48eb7252c25886010a4e14c43cf4753940e2a22377c401070d139e2008a6e896312c426d88c909621f1c48644cd92221d92258c03d0e3e1f1c3c24453884e28b4005442d87160312163c03d0f1e00f405d822304ea107c3cb84e30dd60b0650d842a847b27ec1bb41bf8d221a2c26d8830835f00f42ca40ad87da0f8c210875a80cf136c552403d899e1394033814f015a08f401e88c71496138c3778a410a5a13ac230878080cf114c4be80670eca114c4be803d00ce107c54d4067847a02b401e89650176019c0d784e708c21b9417e84e3097a1dd20d7c067015a27ac3b94067815a08f401e89d5071a2a4201ec45309fe08f4056842d0a5e00f452f852f0176259425882fd0e2a083428f8912807b13940a784cf099a231c22984cd12fa1d94266823d017610b4229897d015a14ac296822314c61d84409846d149e120424584230d4a05bc461807f0842198416082c703c606bc01e8067037d133626684e7018a114a266c0bb015a08f44f58a2a885b114c11e80ad029e13343a987230a8e10b43cd89610edd1e6e31289650fd91d4e0a784cf111a053c11e80ad0f361e8423987528f37053c11e80ad08a60b1427f84b70a9e0e6c4ea879288a7053c229891f154d114e11e80ad029e209c37785230ef6114c54e46ef8dde138c3cd84530ef9209e05d814f015a08f4413852309621dec4b282fd041a147c4fe482792ca209c20486250fdb1fb43be44b18676063c258442d8a8e14bc3c4423d89ca053c267823d110610b42968889118f24443f44889815a22244f58770885b220c056814f099e1a543c485470a86231c338842d111b24443b7442d873613ac216877c910708f44be88830a5e14ac11e888d09ce2abc0628712911b220c29780ad111a1c4c4f58714911b08f4441852b111a02b4441823d09fe102429589e513d61a1a446c0ad09fe10244f289eb128e1dda441c23d029e220c4be876e9107220c444c4e70189220e0a780ad0ea727ac3be423d847a053c41384091106) (q (ReplayFast.packedGroup 6 0x16561c785950ed926be20582ca92df0a9c4bb82a7071e1984152896e808b01141b2814f017e1d6c0dcc2c9054606e2022c045029d010650c8a2300810b8635382e10cc5011616582c9025201124cfc3990e292656332893b106d261e52a82c88f071a2429b894b0f05231e1248987048d1dbe1cc876e901b0e3c3bc4805817e1e623b7c77907461d82290c8930a2d053e290814f0e461c5c39080bf0e261ad61c78714829f148440e814f0d8e1e243c0874f0e52182c344878709da286446386b50f111d7e16482cb03ea160a0a7c521029e20144ca87a50da60e3c4bb46d38cc214743b6414f8a42053c36986c50da20e3c05f86c2829f14840a786950d2602fc2bf414f829e1df4290814f0e8f1dec2cac595118112ae2768a1f133e12aa39ac0bf0ef5053e290838f029e1dbc3b687490c061c9446085731376172c1e983c7101a188e4f389af0f85053e1cb852113da188c39a875f0f4e1d1c49383cf1172134c27784f111aa01ec0a7822493db148405f861f0a4202fc3ae873313da0a4438381f989f2084c0fc49fd9446104c20885170a32047c1a584af0fa527b605f89488a43148435d89ed0e2a195c38b838f11561c4a4f6c52113da0aa434e49ed8cf61aec43689e5852a1bc2290c5210d8e1d3c394860b0d12279433288c3910222b44dd88c293cb1e2436386b58d12182c3a780bb01d221e437e82910d6a1aa243cc4f904260b2c4dd80fb10f11ad649d86888a43148435a89958f8a19c235ac5210d2a24ec15486b484db1f2413687bc928f1f143264521928e14844bbc7c50cc525be17086a492c31b1433188ab0ec1251e29082a9128d138e36286070e9a1d843ba86fb09f21ef44d982cb0f92145c50c84e2928f24fc34348278042209a49fc93b0d4d24b649d87fa8dcf091c0ee8a688a430e3c29086750d0a22ac267864c8a430e3c29085a5052624b409487c30d4a1b9c34b492d871e194437386608a430e3c14a8520923f288416145a58f8a19442d2866084db0b2c03d89bb0b9609b2290c4cf05521484361491592761aa2489c09b0eb70b2c094875b0cc12436145890b85920b2c0f681290c9d23963e285ce865f0cbc349486b89da21aa46ec8c112921a4a467c2531471231e3328881115a230e1658125822e04942ae48ad92d61c22440c21713d921e6164805f0b0521de354885585221bf241bc2910d51203614886a4900b1b4c368851d0ca11f7628e864c8f4b22ac3adc0bf0cdd1c2652282248dcf22ac49f46c19276193a2d2c8ab0ce2193432c85dd0cba136c32a4595937a0b2a2b9c5730d0914862b9838f0d4e21b4290457f8d0a0e3c34345738e921c9430186f9042613e416587bd0f9209ec164815b00dd136e10984f9056f0b2c3de87c90592056c15b44cf85520a5426786d30d2a1ad44368708899f133c4ad8674899f133c33c8673042613e43de827903860b22267c4cf1376148427c82cb0f7a24ec4d987c9136e145c09881530bca102c26d452192761a6a271c1310816056c0a984db94b6159a224c449099f056c047822a88fb0d141c344498892084c37f4449844e089437f807b09f20b2c30787510e5615fc1644193823e104a027c0b3032616a201fc04f020e00fc06a444182da201221fc0bf0f2110b612e818f14a21184220432f817e1a1217bc0bf0d2507e616582c90f921ef403d808f0afd033606681f885c304a43e142d593221ac215bc07b0afd09b64b58a3483f304dc40f41bf930a116c2a740c587ca0fbc36040678d8a007e03380c509b606fc3c08877003e190c272832f09ba237437341bf818a1394033832f09b61374373801f0c8602cc43b81bf018a136c03384e5065e007c32184dd0dce07e412e80b3103223b20fcc0c509b6019c3c580c509b6019c38d826d0ece07e43ca82b7106e1e6215bc067018a149443b41f980ce031426d81f90ece09b43c541f980ce031426d868d08a207dc272832f09ba1b9c00f864301661d54396861310ee0b3433481f90e020bbc0ba819d02ae0ad614886ac84db031426d8067003e190c272832f071e08a6516842a837f0adc48a4067837e11f454380b3101a019c47a406f80de15fa033c067037f10b4062406788fa019c13682b705aa2a1a033c26d003e06fc0338229072618cc298894c8453019c0df8229083e1dfc2b9838f0eb508a620f8067037e133c2b9838f044e08944ca8765011a0aa442b41bf837e11f406284dd083e1b941368855150d019e03380c4837f0ad40df841f099e089c047807b044a1f2c0a987510c1e1cac2ab8879011a199c35582910dfd06fe20f82290efe132c0df8857114e1e420dfc0e91296007c26584cf044e1e4411287cb0a0a141c4ca815b02a60f1c1e987510c1e1cac0498291064201bc0df86fe84532a1c20f847d018a1374372877f0166133c11488570252089c039876507020fd41ba83c3082508a641c876483f3132c26780fb137608a40fc856684db031426c88e4829f25ac17085ac818b007c0a78647018a09b4197879709be138c3d282f70dd50c9e202852085ef0adc16ac0b3122909b60a7859484b702cc1c1843f0491059e3d384e10dd9053e062801f0a5e053c0b381af04ae1e6c1cc80b30706009c17e891505aa0acc01b80dc847b1e9c26f879882cf007c20f823d02ce1dca11ec0c5150e107c00f852f029e) (ReplayFast.packedGroup 6 0xa60178029007e01043b080410e6905de39a8760805300bc014803f02ee0a9c02082a505c21a1a0bbc03f00821b12014c02f005205da0ecc0410ef105de1118433007e0104034c4e30d0d00a601f802f00821de402086870082088c225896110c2037c0148291153e1a9a020c0b301b60364034881e805f2094020802f0ed6076404c817683b31dac219803f01ae1de2017c04104a600bc0ec81e10d8602640ffc7c50ca107860398a8a83b301041298433007e076436180d70d890766017804103b2078206bc0b301ad078601f85730e8e02cc21980d683b300bc020803f039715cc084c83903f1035e1c182fd07020dd41bb83bb061a0d1408480d6805f094c017881480d7108c364402f8ffe0104225802f00e601ac4dd85cb0f8a089c11586590bba197410a821702b6155c3ef856680d702ec07480990e4a0a4403586a4805f010401780b312ee03a422580bb0e4e068e03582910d4d01ae0f681570f96068c1158215042e0064519402f807e00bc03587c50cc60e041fa88b3059604a4337406b805e00fc225811500d505f632f866080d70a4c3e2864e805f0104017803f0522112c08a806b0d4d04560f681570f8604540d1406b927601aa08ac115120501ae35986a30d3e13b4460850506660f1c45a84aa805f00fc41c8291005d0106412825300d61d64398861b0d221b3c02080c989b60c7a020c25300d61b3c3488041019205de3e2866c819301cc14882d480d70104064825306ca00fc03585a502ee1ae427c8517116a1b120bbc073017e1f2438386790f9224ec154869a80d7094c0358675017e22ac349813d852a1932035c253008203241b2803f027a05dc328806b12c105de12986bf0bd20324039803f05221a5c0f686c5089626741c182cf05ea047c0988963135a134427a8439050205f209ec2530082204405f8041052a04f20b1c291127d04f6039829113221aca020c0411036010409e86f109f200fc4b18714827b010412986bb027a22ac32b413d852a0112089c57d0e29043610982b68083010407cc7730846174a068c421065101ae45a87d4808300fc12980b300d61b3c33a844b0082221417a811301f1010601f84330afa094c05986cf0cea112c1c182f500821b3443080d081f321bc12640d181ae0c4c413830f1002064412681d903c21324285854c819f0fdc0bb406b80d622ac059803f0706199c211834280d700fc067813d007e01ac0598113086602cc02b8a69049901ae01f84330afa01ac06880b30706209c0b1830f0686064412681d903c2108c1888271021a0d141dd80f9039613243c684470081044e089838082c702cc01f8383104e0c3c1a18191049a07640f082b902c61a4418f886d12961ac43ce84c9093215320b1c0bf0f7a19e4383844b1276010434d87030932132209ec2f51109033e01f84330afa01ac189888480d700fc059886101ad01062538434807f010401f806b0ef9032e0b181a503fe081c02c406b84ba02cc40c85c48083032c020803f019e02bc1cc825d027a27fc0118241035a07641018059040e1dcc03585d2827b11b43b940cd820e04f416140cb808200fc12e88190732174a020c041007e032c05987708197097440c882a808300fc12e80cd08ae010406585208083115c06680410e29128e04d85208083207401f825d071e0e5c38982fd0082195c1e884a306d201cc290c83f0e31115e066803f08ae008c06585208e8b0a34383452184ba20b222bc0cd103a1d143c48775007e00e43a2825d12de148422b877292df0e843b0828d0cc60f4414788c10ef5247e3b087d50cc51e260668745007e09741d5809b142a08c23a2c03f103a0e3c1cb82fd0082224c3a287670e6e198439286030e9227f41ea85170eda13e414786f88e8b1d1428b84ed09f21e6414787008e8b145c27c8745051e0c7a3a2c519067e22cc399861f0e8a19bc1e889fc8083025c02040cd819a1e2440dc0b30e291e26066803f04ba20643f840cd8a9a03340598149081b0a544bb4149881a1bec19e86c50c0e1c9c037c21300dd03360668149072e0e843b0406f844e0894008821309f209ec165806f05911a563e28668829305240fcc7c510ad0526066803f029207e41d5440d8a2e13e437d41f984ba02640fc886101a907e612e80211035053e01a813701a9052612e838f10321752066c14f0fca00fc0a780cd004602bc40e83970eea1c9c3038695067a1b140a481f90df5052612e81490eee1114253840d141e24c42e9469584ba05243bb857f894e14620a4c03908ea080c0a485d2819b033401f452188ea1bec288c9670eed128e2688520886f144421b414f829e00fa0cac6cb115619a20a7c365075604fe05980cd84ba2872020c0b304ba286c1238249019a077406a80351442016201fc03f0d2a1c8c3c4814f05960b2409481ed094500fe01f814f04a60104389809b0462263438c4041903a00fc38b814f0082011605f872080831c5412980b3072e0a3c2d4824705fa077448f403f87fa01142bf804506ca0cbc022814f054e19341e88687008a053c153864d0252178433e8681103a1a3412980b3072e0a3c2d482470cfe0a9433c81dd0ce613e40ca82c3027e00fc03980408b2b1f0c3534045903a053c022896f0b2a1dec303874d0e4e1dd42768a191182172c1e983c707aa188c33182a30d4d))) (q (ReplayFast.packedGroup 6 0xbdc0308685031a018433d81b98bc219f43408675052a01bc33c4163852a1c82030c0610e260adc0b1406182c606e449d806083730a9c0dc42b982d21aaa0dcc0bf0371058e01481630dae0c4435d416382c60ae408e4319800e15d404842b9883e058e014816306020e5c105c2b90ee9058e01480bb0632082c0b1814f0ecd058e1058029063202ec26781628417082c3cb844d0e85058e0a7816286331b7c05f84cf0dd90c5e1cb877086271cec22a80031191040e49d8492800705fc433893714d61eb410d821d020612bc05585770af2000c2ab431191f22362187c2910d310c36151895082d305a42e4430582f612ca17ac4f913f10b860b688ec85b70e5c38a42b981760ae41cb87e50dc21a1c16ac44b029d0ae636d867f0e86082c0a742b7817e0a9c39042818dbe076605f86ec83471a140c6c0bf054e1a4a0a7c17f10ce29ac3d68439043a212c00d833f095e0b6c1fc80ab0aee15e42d180038ad607d4001414982da16ea09bc0110282024a06dc31305f900a601488a080b3097401fc03f0072026c11881710f7d00a602c88cf005100fe04d80db0462008c3d84029826e00fc014825d14360adc0ec8772826f00fc17e888501f102be4ea86c88143131c2754059807e00a415b87710572028414081a301420a04014825d007e286c0bb814f015e04dc01a8058826f053c057809904ba037c09b805980b206340a4414f8132097406c814f103d0a06014825d007e0a0215dc7a50da5028605082b9805204fc38a40a18052028412e8a38814300a412e8a1b01420ae40ec87c50ccd0ae601f82fd110a25da050c02904ba286c05081d90d921d44307872b00de0a5437f42b784ba0a06059888504e320641a141d984ba00e423784530015028601f82fd110a0a54362874d0c0e1c9c03786fa805302840ec802904c200fc275854f08ca1dfa0ecc0a10e2e1e0c014411387c60fb406840a1805200fc0508985022606fc2a7846508e20bf44428772832b026c2868374822700a401f80a10a6e0a9c4c2828f063e065422f8113130a0984059888511460c4c06680dc832b00a401f80a1051e0c7c1308537032a26ac0868772832b0bf444281138a221dd2050c029007e098405087ed04c200fc275894302250286014826101421f5c0ca854f08b611944bc81d884db02640be41d985fa27c43b94195805206540ec8686832b00a40ec819484b70a4c34b424783ee0b320e5c1cb0cd1076613081d8840f248c2a740a1807e00a413084eb005202842a7846503c310fc3b240a1805200fc05088f50d0e09842758885106a0bf2050c03f005202841308a38814302840cac53701af252c3bb40a184c214dc0508041063e01cc27c87c914a500a606b802911910436129825a81af035c01488d881af035c014883281af035c014803f021a025c48982530d2a096c0f04163900a1d9a086c163040e035c03986c50f92043437a85f10de60264461885682c7081c06b8163013225da0b1c2070052058c54381950ecd081e014803f01660e0c103834284831f141384207884e108c3c540d7807e035c103825300821a1a103c0d70cea178433e8681007e01bc33c82070d2602fc46088030d09081e14a894681af00fc06b82530082081c3bd88c107860dd443540d78f8a035c13882410e8e035c12086c5007e20e4086c2470c0e1c9c37d84f9136e0432120c0d7007e02cc120826d048e0e041fa828111661b42140c803060a230438387330c3e01ba136c0bf0e0e1d74399861f04da1b42120c03f10720902138c6510caa19642ee865d00dd090606b8241048f15cc361424181ae02cc01f82410d7213e44b1424181ae00a4120841f08910906309872d0eaa09b438040d78f8a035a0e5c6130e5a1d5446140d78052035c42c417d9006230208ac365084a05f41ba40d780520a5401f80d708fe02fc46083c306ea1faa06bc6130e5a1d543cc829110a223042e589bb0d5a0f1c1998622805300fc05d80290e9e1ca430586890e2e1e1406b81150dfa072c3638097013619943b1893b10521aa41528786822b00fc01487170f0a035c34481150d8e094c04d860b0e9e10cc3b880a10f0e13b450c893281af035c3b841cb918621e208ac60b0e521d3c461899481af1a24225860b0e521d3c05d80b30082094c36381150d52230c332887910a900be44088ac805300a438a802f03b101a6220878e805300a4034809903f101a60148433007e01a406b874680d301a40148365086600fc06b824103961b12034c02900d20264017843312ee02cc373824883b302cc1248a1b063101a6017803f00d207620c8c2ed08ce0c5a034c03f005e010401480690d0e00fc0208191051a068e3bd851d0cc5064601f804112ee00fc020872701d2112c1b280bb03461b12034c02f007e01042064029805e00a40c88176805300a40178191048210cc0344191807e02cc1c180b3068605341244029805e00fc01482710f461de430e843301660e0c1248247118e0bf40c882bb00b2209c06e81370a3a19b2138c029005e00fc0bb80b30706092417a817504e21a4c276896284e3112c21c4029807e10cc01780a1005209063438207854e07863318129054a1652014c03f086600bc05080290d8a1a1c03989770522264435340a181660e0c50d88c70492091c17e819105760164413828f0141) (q (ReplayFast.packedGroup 6 0x1ec11a83550f7602ac0aa85770e56155a069c0bb01a60a040c1830d034d0a0623480d3034f1eec0a889d9059205d40d340d38176034c18282d505020c3622c87a90f290c1616a818384220b2c113811f026201ec11a835513b21ea405581830eae24a216ac46905031eec0a889d9059205d43dc426d8d3a22ac32786a30bca1a7c03782950d35068e13789d4833300a4256414f854a1ada045c5cb05920b2c0f281f10aba159c04583cd08161f4c28b408b912a023c52d8061912e0554112405b81161c5c34480290dc601840a781a303321b1c134805b040e1e0202dc91500b60a2c37e41998e2e1a240cc86e28347022c3bf814f01161a2401486e300c2284c0d186c704d226ac1df878083471a2437188f91199053e045877f011602ec3a787290c1600a437186890e2e1e1446680038896000a08cc9e906ee0bb417e820d070604444ef410988be1efa051c2ed0e31022e04588248133269c390408b8132042434987dd01320424051808b0d0e1a4c27680290cee01841408a5d0ce9026608480a300c2053c04c802904da1f143288269040e2434334805b063d026603080a30212053c014808b05aa026449d8119063e068c15186c48347016c34b81a30d590466146811885ef05fc16dc939063d0266030808b014604240a782810da2026447989e885ab1adc140c269114a10bc441414f805204240a7817d04db1bb428e8652829f053c014817d0dc1076639984ed1369053e0458099014627a40848029029e05f64df82c8829f0f0c46086ec822b026c28689e88213022c03081088147028c2a640ad847222dc45940a3811601840518839128d028e045806101460454367878f013602b41ba41158052022c0518061029e02ec16a87c510721944334809b0229053e41c86b70ca604a40a740a38052022c03080a303b219dc34981f502f9090627688c1135e27e20fac0730f6d07660cc81028373026442b41038dda147413686528147022c0308839128e00a40458061107206642f686d90dba230c329408b814606e438e808b00c200a408186bb04d2255c27541b983b2022c27f80a300c206e435d826914120a3c37889670fda1c6a0dcc0290146040e33d83110dad028e3e280a30d0a0bdc051864d005201840dc81f50cee0fd4081868683eb0a9c33a41b9814620cc051808b0a6e15fc347418d86c202aa0bbc07b12e1028e3e280a2819326ac37240a38116018405180c902ee066432881d904d219ac27584650ccd05de0c6865104d214dc33583bf02ed063647c885882ef19a44d5866681930324051808b037205dc2a78061033207d40c6824104d2081c3c54241831a1b220fac3f5117e29aa0ecc4b70a9d06e605180c90332022c030893711661b443cc81a384d2081a0c6c465037213aa064c0a300c203240c681a303b20a9c36241d987ea07d418f41b9883e09a436541a3831a022c051828f0a6e00ac1df86cc831b0664051417b85221aba081c8bf06a903260648941063d0326051808b01920a3c29b81030d9904661488696820715fc01540c982060a440644103852224ec48040c992761aaa051c0290dbe194c01481d9054e1adc36e86d90bda032449d830e81170184081867b03461c4c074871f00521b5c2fa870b0e1e04641fa871501461c6c0c6808a814705fc2258a6b0146257421c411987a2145c42584130822134427a84f7046e049c08c836702f627720d1c103034619ea0b1c3cf02c5068e32b8713008a00a436b8311054e1aea025c3f9009607440e985af046d012e031804b0672166c0fe41038f8a215c08181a303720c3408141f5917e101a0dcc10303720a3415188dd0596102c0f0c8b30b8627e20dcc2a70205063617c838501460632081c1b9065e040c0f081990d9d07860dc810303c202ec16a8199101506e60fa81b88417108434141f582060aa40cc895a831b08e448b884a820700a414080290ca60a9c01486770dba1b642f686b700de24ec18786d480c301841c7877100c20e3c38a810300c301840c687170cca07d43b18783090a1e1a0fac18d0d120c5c05d871700521b8c30587850e521d3c189418d80c2063433d899f05b6022e38f80290e26195c1e886d70e1a022c10581270e321c3c38585f500521b5c38f870d08aa07d428b89371096146420889f309ea13dc11b834b0609082e389870d08aa022c1e88413082e0d4c10587188117022c17187f8841717d4385870f03eb22ec0bf88670f5a10dc2d184af14010636030894700c206343e283990cc507b608f8a6c831b01843ad8061031a19b41208129059e07b415286b0831b0184014818d07561d3430387610cc60c041e88129041621fc3bb82cf123e105c22e81e303ea079c0f683f906921a9c2b184990b6e13241ab849f06560ade4698514831b1f140c642358036007411a418d872e063405d85dd0cba196432d845500062162120c2410526242a0c6c0290dbe194c09488ab0d6e053e3e182a50d310186030838f0ee201841c7871500c2040e1c780290d0e040c1d0838f074602ec3bc873908aa053c5524103871e1b82061c0c306f1018603087170d12040c0c686c6820703a4081418d81761c5c305874f01d221e449d887680c301841cc868700c200a41cc8177031a0e6415382b6823b04743c542b78d8a23e4552418d87321b82030c0610d0a) (ReplayFast.packedGroup 6 0x18aa09bc1e5026d06c60e98596835b04ac2b340d381a60ff2072c0e50c9106ae51b84230c81069e2f08891043e13ea0b4c17302d1034e28782c506ca034a0cdc66703270a44355418d82f619aa0bac2910ca1034e01480d3032606340ba82a7110e19920c4c1891131066623384c883271f1c0ba418d814620520c0c843046105d605180290c7e18b4072c2a701c9058e1df86428147028c412413793ce299a093c157064104464f38102820b0a4418f41039172089c1e4819a81d3244451f85708087033c02189210df9010e07487a90085040623b836a81cb1f1431340e38a6e1912051c0290146129431d40a3814600a4069863f0e9e1ca43058787010e089c276890509aa0f241eb822b10e6214400a8897098216b2069c7c7017e1922051c029014618fc3b189210dfa0a54067c9450595028e01480a30156033c01488ab0f8e189c014863900de0a5431840cf8f8e18ea057c2910c5502b644b822481570b7416c872510e618d2051c01b0c060b5c2ec40a18b96299416440998b96279c53382c880c70044422806d00c500a601488a080c70b24165891900be0744539404b8422135a023c1130f5500a601483fc808720dc3324039811a160a014c05b0072010c0148265094500a601c80430d7600a436b80470d6a084439084ed0131011e02187150052010c36b821113f6010c01c838f06ee028c0218039071e0dd41f183ed0e2210843df40438072016c025804300c6028402387d881431dec120877880c70e3c01f40438072010c02d804b04de153c23987d6808b011c4f54043807200a402180450d89010e02580430da209043674043807200a402580a10206084402180ad0f45010e02180e900c5010e1b280bb0422089c12081d90c3e2764021835481430e3c362838f008b0d9405d80450dc1012e025803900b6028401fc265007d012e025881481431f1442b82a70072012c1c786c481170284409820d07062754088834506460f8c2da404b8096066401c80291072018e108822713b20d540b081830b961f1416582c90f7601b432c813103a2050400887c08097066401c8365071e02ec022c2110476089c39389d906aa1f14021c7bb00da04da01cc0450ec20114389803900b6012c3b5826f0732010a025c2410ed9011601c80450e6a02fc1cc808b00b5011e239854e808b00e40148045008e02ec05f87a30dda1b4416581290cde0a3438381e10432102c02540478576018c1488046811709bc4ea8790808f02fc0234063817e1ccc30f875d01161aca023c7330c3e1d740378706808727543b24039808e010c02d803904de275438c40478086267c01c40438f8a016c01c826f0332011c4ea80630cce0a9c021406384de275403182950ccd018e05d8192808f02ec1cc80470d8a0a9c331404783020c7c14a8662808709bc0574039833200e438980930e921c9430180bb0d86084403786f906aa1f1433082910d4a033c03682268073011c0cc805b00c6010c3f986bb051e1bc4152869d0202086427c80e504f621340d881b501c626cc38a84f907a217d4385870f017600e411f80ab0aee15e42d8856b069e07a201cc515093e145c2fb85f50e161c3c0ba80d30e1a00e4231871b0ade1c7423a81ad0356080c117810481a70f4440b8417024e03ac1b6404380c617d4385870f033202ec10888ab044e089432b808f00f60aa414a869d0de20554021840680c7018c15381f8809708d40b1804b0f8a034a031c1990176018c36785e90596047c09881290ca20a5435c84f9043227e420580d280c7066405d806307a2063433682950327060418f418d878a0f341e882cb023e04c420589f9046a27640c1851909f213d40eb87d306c60a5437940638422089c047806281a708dc0698238830313e4108835504f626cc28b8071076e20220b1c3f90325033e16485cb03e2079449480aa80c7060c4ec8355046a0b940bb85650156010c2bc81810ad6012e09882cf00c6105a023c04700961c4c3618093854e1f14330404b904a024c1528199030608d404981c1008e016c0cb86bd02c6194409483d10faa0b3c067804b082d058e1548093808e024c36282a712ed024e0cc8047072e266c05d8093031a07fc0b18407051e0b2c0948654831b0a9c364409380b602ec04981ff034e058e14782cb025219540c68162834f05c41328407047213541188073051e0da41e88654812702ec074809302c60a9c14a82cb0d72063620582f482c7060c11a82e50aca058c069823709aa086c10e836706d2004c02141638262288c16781f10d41034e0c180d306d213440c685150af2075c2b540d3830601b405585770af215b42b5809103ae004c15b4093880e0a5415386b8808f024c02387130c061c943a4806f0df21f141488660808f024c0cc81630422016c112815101a61c62021c561000e155c2bc80ab008e010c2b28a0109ea2602069c49b0552195c04687f905be034c21841638332024c02d80bb02c5060e19f833d0a31058e4ec8355038208440cb87bb0282089c2e5808f00f602ac0af858d0af1034e23485508127066410880bb01a61c4c30187250d4a089c1aa87c50f7601b40aa815d0125034e0cc805b04da034c10888450bea1c2c05d88ab044e089432b808f00f605540038579015626cc2b281630de1034e05d80d304220b2c113811f011e))))) (q (q (q (ReplayFast.packedGroup 6 0x43406680da83bb0b343b841d9885a0cea0c7c4b7029e03761628a3b01b9041e138854e81bb095c43e80b310d20e640ee89850586153c083831301b7036c06e4185824a053e3bc804f0f2d04961468125028f198c2588668824b28ec26585a7047902be0ec854e803b12dc08180d30812007409288570f520aa416481eb015d049625b8103052a007442b4039852a189a00ec185059612d418f894b003a08d40c181250b22259c10c84f9028e24e200ec185007212dc08186d509f2145416481f309761a6400e814e830b096c164808d003a12ec28a84d3044d00760468039003a1edc4784039896e034c204818500720b240f587a9020602bc154813d8306177417a8654815f060c34d85e505e900e60c2825b0f520364057813d03f60b14164830f003a216414882c904ba0b14356818f049202cc507401d8306129c2b780390a320074197425b896e040c3d4825a83f719b414881fa827b04f40c280d308120b244a581eb0d02178433c82f58442250209ec4b70279061625b82f50592061404682270f92134c2b788fa830b07cc25b8103030a0a9435c84f9144a294a0c2c69b12ce23fa057c0d3081202bc0c2863109f218e42ec89b10a2e088616582c900be08820c2c2fb096e061408140af896e0bd405741a78d02069a0b9c1730f7d072627981c8867b098428141a78cfa069a19cc01f14b9062627681888097007c025420384a6080a045c38d011501260cb804883b3150c0ec432f899610da065c00901950cae130826c862f007c42243138726100a188c097100102be31387a9015d04f617a8103059207dc09e430f889e111412e844303c6280c187893100150c3e0f1825d141a22bc35042fb81b220bc32342f582060b1416481f304b6023411384d30ade0a4c47e8a0c84b70a3c12d41fb8f521ac20c2c94b0c72176411982c9059607cc0fd81eb022e18ac2ae818512d107a603d81a1842e089a00cc019003a17840fb8451034106162c8808d044e08540c28907063905160c48517139207a207fc087028a089a01cc0d30812129c28a851905920b2c26980ff03f607ac01c822685c713b428a80d308120b240e989328487097412188ca831313d427b818883d3145428b84a902b10626268818882f707a428b41038a1e0364162854a81b3034c2a180d30a720bd417185d105f605ec04382f505c603643db88ee81b305ec17d80bb05ea0364069810101721cfc3aa86130e5a040c3ca417b85ea0b8c162841f0f321e54365848502f62834164430d817611b412f80b9060a185217dc0d301b20b8c17a841f0c860e9c0d142f581a6150c0698539061e0364171846d01a60bec043830d07220dac17a82e303c2268a17dc0d9062209bc17d431181a60b8c06c846d060a09b431e430f81a6150c06985390866036417180d3061a0e444ea82670da213b4529430d8ef607843bb4305872213aa17dc64903c21912171c0d30a72034c2a182e30f190bd63db86e885c70b8c06c80d30f221b2417a80bb010e07843c580b90f6e1b9217ac4ed01b2034c32083a704de274c2b7878a8173097c05c4101874a04020d6c11b03590b8e3c682e3063e259c08e42e3858a0a2c50582c885bb24ac35540d981a614e406c42db92961aba0b1c64502c618ba06cc0d90a86034a110c0ff0b05061e08d822081b3036416d88e8828f09e40a3818685b7222406c417582ea1a5a06cc0d9056e1a4a06cc0d90d1e078434642d5802a225a06cc0d91296185c3ab872f0f2a0b5436689db0dd2098432289110ae208540ad82cb137627341a642d58f2a1d5c30b826904aa191437484ed01a610244dd82cb139a046c2b185c703ae0d7449b40d981b20b54349879f0f320efc37642d589da0b54347856f0d190b5606c82d51296296216ac94b0f2a1ba40bf84850cd60a3416d41e993760b2c07f875e82f70a8c33440d981a603640bd85e10cfa1a04349868f03d219d4345816d0cfe040e48283d7010e213c1718483020505ee06c894b0f3e0b54366898f0eae185c39788c30cd6021c4c8817a85af2144260832085ab121433582a3057724ec357416d874a1ff206cc16d01b219d4349868f0d1a24ac3398967063e1734148864c847f0a44337422f92961e5206cc16d01a6252c32286170eae1cbc36683a7118619ac09d822f01b202cc3bb422f8c2e1cbc3ab88c30cd601cc4c886af05222a2a0b6c16d0d2607a611f885082db07a42c7822f02da252c40341e981a607a411785990e82252c33f422f94c21a2a0f4c2bb06020bf4272894d012e08bc16a879f094e07a428c42d585aa121433542d589ca078411742bb8c521a4c04b84850c990ade4a5879e8503252c335423f8d1e13b42458673054608fa138c3a7135508fe2d3864c845f034c117823f12e609b61d389d4847f25ec1d3833b0f1508be069822f047e25cc1d3853913561e6211fc22f01a61e3c29c8a3b0f3108be117823f12e509061fa88b2847f034c1d389ab09da08fc170858e847f025c2d38668845f1e3c0698301074e26142a18a3b08f1080e0598271072622120b2c1650b9105263268097029208c20ffc3930ded07e633382a30d5507a606983a707ea1bdc3bd41e189da15ba0d5c4ed0a0e0f643138843035608c205cc18f06760e4405c41d988c20cec17d87ce83af0f24283414982e205220dac6310516) (ReplayFast.packedGroup 6 0x143c162804f0226045433b80690d0d045600f850f058a00a413087d70bae0f841f3820a822700fc023801d01e6019c089801f0a1e0b14014894b0a86295a089c50f058a013c13087d711e6175a084c1570339019e28782c500ce00a433a894b020f150c36640f3807e011c364801f0a1e0b1401480f30a721e42079c03f008e0074364801f0a1e0b1401480f314f6150c3c581e10f1903ce01f80470d92007c28782c50052039634580d18a862982033c4df09c2019c365833d0d6d0076162850f007e011c027801d003e036406886df01ca007c06c817d03461a12072c01f01c703643b240d1803e036428782c500521d94195854300b7265c342401d807e0074361404f87320e9c0338028808f00fc316805b0c52013c32486410c7a007c06c863b01a2278402387a081b7131c25e40d18a1e097c29c808b0c79013e027805b0c5218b4320846d06d618bc31e806989da0ce202dc62d00d2192400f80d90c76190408986410a6e191429c863f101e007c06c863b03ee129c261805a80d3013c31688e300d218fc28e8627003e036431d864101b618dc52183ef07ca034206dc64106020bf454a863c80d3150c4a6405b948618da027c62d003e036406d863a807f00fc027864704a61f9c3c786eb12761ac420f828b05ee1e5a02cc17f1271013e12a82690c5e099c3148641083e190c0bf893b127206d201fc059044600740348059009e143c16280e300b600fc072802909c21e6c53d867681cb0e8c04d85390d262754083403f8746143c16284ff007e03cc014403f8746150c072803f0d1d03961d180e513aa026c43d837511ce19ca072c0e50746026c083c37514ea106c06f40e583c2026c1d181250d19016e02c80e3009e143c162819701ca041c02d8753022a059a083c5430a720ada072c19700b2038c1d1804f0a1e0b1427f80e500b603ce103879a81cb0164071809b09fe143c162854301ca03cc08382e1046103ce2a1878d01360e8c3c587050f521aac0b9823081cb01640718a6103c224ec43d86ae81c7088c00e8059009e143c16286df09c200a4071868504da1d92071c6df0a1e0b142708029129602be2a1876880b3013c111801d0c76191c057805901c618a2057c0590c520e6c31f80e5073618fc28e8627013a060202cc31d0866058c06d843312f20bf425e863c809f088c00e804f015e03cc3b58691101a0162079c223003a02bc02780f3074610bc02c868a81e7143c162868503b21d9c26f802906561d92057c04f0446007431d86470c5202bc071c9d50c8102be1c687d10bbd013e111801d01c601a4071804f044600740798109015e0e8c0ca40af8ece02bc3b041098446007402780e301e61db43cc809b0fb20e8c217810881e7143c16284df005214e43b6842f0f21038e02786470c920c740718967051e18c206dc38d0c79013e0cb8223003a0b1427f80f3009e01a4287854300b6036c3b781be824b1c143df40f381e60c72086c3330b3d03ce111801d0a1e0b1426f87f70052013c2a180698ed6026c0348230809f1fdc111801d1436013c0798223003a1fdc02780cd12961e7435783b90b1d0336495878c809f026c01ec5d508461d92015c01d005600f4066804f029205c4118809710b9013e01e84d901a6013c34540cd819a12144d140cd890a1a4c26c80d3009f080c3b9403d807a033426c89bb01a610244db804f02f604f4151893b0bc9013e145828d0d8100f601e84f909da1c1c1458948807b00f42d389a2807b00f402780cd89f213b43a2866e809f00f426c80d3081226dc307817a807b00f42768790807b169c3c8402b803a192401581ab0c5100ae26c84ed0b4e18e42ec80d3081205ea00ec03d09be138400e86cf0c8e013c3bc401d807a138426f80050a1e00744ac8125005614dc066401d807a138426f8005021a18b436686b700ce1b2c130801c821b00f4270810d024b09a412a862e821b00f427084df000a143c01580cd01b6116c2a18985021a0e64543410d89961924493863e81b706bc12b8399130a11c42be40cd8c8a1ddc3ca80af873210ec4c2403d81b2266a015c6010dd61e6c3a986e9003b0e644914005800a00f44c7801c800b001401e86b909f215bc015403d800a00f400e80db015e033404382950ca102be086801f000a02ba086c0db01b207ea002c03d01b6001206ec6f309f205e2002c7a90009036e443801c819b00744c989ad003a13644e5818301a6102401e84ff02890326128888a81670944462403d896e040c00f803d015f137c015403d807a12dc1818102807b12dc08184d909be25ec25b850f058a252c01e80af11e900f64a584b70206137c00e850f058a1a343c5830d0a9d007600e801f09be138426c803d01661b3c35b86cb00ce098425840b3807a007426c84e10a1e02cc3cd87530dd60e6413480c8816700f400e84d909be053c00e803d04a6143c05984df051e036c0fb80cc816700f400e84d909c2137c00f850f01661b3c3758253030a063a059c03d003a138426f801f0996037436886b70d96019c13080b30732237c02083110b4e194206ec03d003a138425b850f058a09a406e879b020e1b9206ec03d04d2007426f84b70a1e049406e403d807a0072027c797009e1baa06dc28f019a07cc15286ad03b219ca066c539058a0a9c0a381dd01660e6443e89850706)) (q (ReplayFast.packedGroup 6 0x26e409985830b0a17e42d8406188520ca201dc03b000a191402cc53d005500ee31c85d900761922028c0610ab500fe00084d9007d012e3b280050056012c29e878c8097183c3a8803b0f2100fe28a82c90596074c02f89b903fa161c099403b800213641714033878623043c8402b8002136428782c50052034c31d401d8446094c0154001803a00044cc401d8f1e0006019801d01760b1401f803b00b20e5400087af01c614340518a4313d201cc3648a8b052a027a000c051006600ec00080e3007e019c0258762800300743e3803f003a02ec01d828f006601641ca84ff0d1201a4275850d045a27a4000406988e2261a025c50d148500ee01f801d009e00cc01d8477007e007405d850f058a012c1cf836b010227843d7854f05f201a417687ab023203dc48482ae80d300cc23b839f06d61ebc36480690dc90206019804b15021dca033c03f0efd012e019801d007611dc01f82c500b20e543d7804b014500ee0198067003a02ec040839f05da00ec4c187ab06ee08b407b809e80770204033803f0066007405d850f058a0e7c235854f0076107c17f403b85da064418d835b00750206019806708d600fc00e8059072a012c01f80510ec5012e06c804b003e26140794059807e016400e4067807e019a028c7c70039013e3e3878680970364270804e807f14e401f822300660b14025809300a202041554051815e0b14019804b007e088c049801d0102014415740af812600cc540804a81271e440198093020200fc1d286e500d21dca049c04b0066150c072809315021e7a049c03301ca012c049869301020074054c58b0cdd024e025803315020392045c94b0d15012e01f801f01b21db4057803f003e036408a8764807f14e401f804b020e00fc02586c90da213b425b841f14a502061f58a42809700cc02583a50b4208b40b6404b809607e4443801c8097012c01983a5058a07043ed82ac80970a34333828b003a04843558543111e1e3201fc033007e150c025876912961a1413388130ec1012e2a1813c807f1b0c0028106806700fc0198998807f1e3c019c01d017600cc025803f010214e41c6850f0115020600e80f500b100fe01980a9009600cc29c803f0a6e0a3c04080930ec50206162800501b2032c26f879506f6032408780b2807f00cc29b803e8097034406b80330102044c02586848103034406b804b01ae00cc04080b481c7001408580d8810300cc29b801d006614e4071895f000a0204092c2a70cd5044e00289a881471b0c00f80a28217007c4ac40f58a7200ca071c737000a1d02068c0330a6e03443bb40d78066035c00e40a38a1e028c36140d78a6e14e43c68a8f0d1503464a58686816b02d400f84df101502d606c850f058a02d4361408b8116097c25e895505f902a628782c50152007c05ac539014502a6361800512b1029e08583c080b72144460833307621242023c3c7008b123c24385b2806700cc4cc878f006700cc0238045083e143c11e80d90eda012e1c68228808b1dec019c047003a02ec02d8033009602a405d850f058a097c0228a2a809700cc023801d014e012a054c0a900b1012e114804a81531e844f040a78066016c00e838d00b31f1c3b8404b8d0e107c3e3804b110e24ec071404b8f8e007c05a84ed0c161ca43c082cb142e044c0c34033808e107c023805b073600cc236836b00b2007405d82fd01a2035c00f840906ca13b407a8317116602a4053804b076a0d742b485c081eb0e6c236836b0a861ba206bc1e10ee903461cd84bc8067016402d804700660c7c20f839b0a860bf4068868f0eae1cbc30b886d05b623cc46182810592078c06b83ff13d228b400582c702d612540de80f5039903464b3894b0d1900ce0238059083e150c00e81250d1e1e543a08033089a034454f818c824b1ea409281e1056904960f081cb0d19016602d804700b2049440581e1020d04961cd826713a901660238125063e051427680590a861a3c2b7883080b3107c2a1822f1296016437441458a8605140238255058104962a18125028b19d44a586cc824b150c145812512960aea092c68f125619ca05cc01f0145016e02d8047003a129406c84df0f8e233202dc047003a049405d80b90a86016c09ec00501b2137c4754125803e03642a18769022b07840ef4113931625ac03a892481a3048444f40b98172150c23680cb0d86099c1828760817311b4276850f0a86097c05c830504ae03643b4856f0ecd032e00280d909c21ba2028c887047d011e3c88051003e011c28782c509da1dcc1c680690dca032c345825f067601142a1878b05fa1e3410684a707ea144a065c01d01a2164a05ac4ed136d01463c88047003a02ec28782c50d9218443b9838d02261a2c133804513d6150c263878d070608344f080b508320dcc00582dd10e2062c065828b0586014418a4113808e1dcc00e8593003a0e343ed85430cce162c3c640f38f8e1b1a071c4930d8d011e02380678b260072027c7c70dc5011e2a180e309be23ac0028764807f1d840028776803b00fc00e8998807f1e3c00ec03f0a1e0b14023804f01e6068c079801d007e011c0898831058a019c00f850f0052150c4a588bc822700fc023801d00ce007c28782c5005214e401f8047003a019c00f850f058a00a408986931296150c3cf4113807e011c00e80f300ce) (q (ReplayFast.packedGroup 6 0x38e01180250012093415887f101c6177c14a88870b9d038e011802505de1894004824d05621fc400084d9049200842fd85ff002e00a42d4825d01c217ac2f1839d1186173c09d883a81c3002400e85d480b307a402c407b844e023c03d805880cf172c03382c8802b023c28d8015045501660288058814f01dc05340dd879e142200ec0050039036e00f80d98b96018a06bc4f30432137411c827b01f60b2c282850700e20ecc076810c808f141c0238504811b055c04640d380ea0682046c48b011a089202cc9e700b200ac2d640d187aa235a067c3990705032e40384230f1902ce24480b281930a942f3406186e60ba403040c5842601fc37880b9852a195a05bc0b90e45016e276800109b222cc28a82c910a212e402d40b593ce14241e985ac8167271416482cb022e0dba057c27903aa1452055c38d06e5029e4f389c0814b029450d800b014a02740a58230814b029421182990546002c042892d0bed029615186ab05321c6412880a392761a2a04fc4f30a0a09e407d82c9039e07142cb407780ee05744c5406b83ca0b22032c99b0a46013e3ff804f00ca266c12f80bb09fa1f1c4cd852d10550196057804f0156266a018c03100c9013e035899b0a5a013c18f87c7013d010e20280a70085027e37182cb0f9202f418b404f933614b40278291019d01ae4cd80af017601ac12f80ab09fa0294400406b933602bc02780a3013e01ac4cd804f01760a2c36282bf071a147c05b8380813f266c057804f013e01ae18f806b0a5a1b1415180ce80d702ec1c6852d00d602cc13380db13d502ce36388a90ca101ae03589e90546031421086c880d70e3405d809d097a01ac1a1409f933602bc027828b0d8a0e34295852d013e27a41bb833705220c941f98405064e0ef41068283087a06ec1a3409f851602ec148809e815f143c00287c70fd102ae0ed825f12ca0bf41c6820d145a147c46d40a5810a002a049c893082901de44b8076811b134c282408793ce141428484d307a616b403bc22700ea014202fc1410aa5013e3e3804f00be14b4354405f8f522232027c6b10a1e1ea45244043880a0e02002c00500861e4c02180050919010e443804f00ee149c02f87c70085020600489f680ef013c03b852701e501de42b82a7009d017e3e380a4809f024c02f804f0da21ccc3ae861f0a621e7c16481eb0596046c07f405f812601dc3e3805f0d8d01de0498365017614c4040808712220b2410a82170596046c09585711326146c0558077002a0234458858902be07dc0f38757030d020635f85e90d7a020436640a38a5a013a049c0930cde0a8c35980a30f521e7a051c531009d024e42b82a3051a028c04984a10d3e1a8c2f280808127024c27987a90a0a103c46840a38a621f1c1fe40938d361ea43814085943609442f140818592271c0334077805607cc02c89e703ca12fa033c03b00560dba02fc97d0c161ca43a78087044e22e410983d707b21bf433285710a360054088883680bb0a3442b405987ae01262478508807f00ac283850911aa0b9427783310abd00ee1eb89c2805713c40eb40058002136401f805905920b2c02f811b005613b44608851000a14541e483d708f6074c13e80870bd21af43f0402b80021364165811b02420b2402f803b007e016406984090c3e1c1c39984f90a2a145c0e98067030e06b403b80850ab615ec10f894f04f5001600084d90596046c09082c900be00ec01f8059020600141b280bb09da230442888b30a2a0f241eb848107ea127c0e9847b009209f40398077010a0174070802b034e19e2015c00109b2034c0f1802b08d205c4264841f083a0bf41be82310c0e094406e813680bb165c0fe85f90b3900ee00084d9007e01640698409000a0b24165805f0242046c04980810c3e1b44399805d010e079c0f2818900750206049800109b20b2c08d81210592017c01f805909da2304428851507920f5c0e9847b04fa021c04085e90d7a04da049c03f05960484049828d0cdd024e00084d90596046c09082c900be13b446088510a2a0f241eb81d308f60a341b1405d8002136401f80590c3e1b4439980870ae2244428d8215002a02344bf818705a2017444e408d85aa15c2040c08702e901664db84ed0eb900fe00084d901a6001401f805900021364443800501a614f40924069843e06cc4264067830626b4033403f80021364069828f007e060c16482cb00be046c29e80050e5e185c36686af01d207942ae406789b206240ac851680b32744490853d0e0500fe00084d901a6001429e8291110e19aa01dc00109b2145428b89c9036100ae1ac8198803b012c002840f00b2000e01d804b010200fc3ae87330c3e1a4c00186d1118600aa001c61f0e661d74000841f0f32000c00e86ec805700fc03486b301021a4c30f875d0002136401584090cde05ec27c82910e0d00fe2428067007e13b400084d9118226dc046403f80ce00fa046c3d7079213b400084d9000a00ac204817b0bf20b5a040c00109b2040c002804b032e01a4040875d0c3e1acc16482cb00be023438384f90a2a26e40d8408d811a0a2c368408d88d205bc24b82df0a36023411f408180d2065c01fc02b081213b40028485007d01a603386210856012a033c4ed000213644db802b081213b400084d9090a23041e483d705920b2c4f381f103ca) (ReplayFast.packedGroup 6 0x2161fe801f010a23044de82ce810b18e42ec863507fa020646083c707a6172c09b407d87fa1f1c412406d803e00a41fe806d0cae0ff43e3862680db27bc28e864a80cf24944b5808f0159001e108801f0f76089c003823880cb09441184063832e0192020c38f008101560a6824480a707bc084402d84d60b4c125803e800f001c0314003800600b2026c003016100fe0018200804f000c1594023800610aa010c7bb0f6e21240ae807900a1006e2798505104607241d98044802b006c429401380fe0302005c0030015002627680a68007000c00485d300ce009c011838d0705000e004805500a601343a580030b72004c2e980090fe2001403685de80270024033853b0c0a00fc41583cf058a28141a880270046174c44984108007002403380030fe2151400983950ba5004e009803f009a0d040338027004201f41754003809a0154029874b007e019c0098003004e00840048001000a17142ef852b075200541a0807d88d60bca036c067004e008c06740678006187202cc4d9000100b642d8308804b10cc078401788660bf2009c0030c3a0024009802d0bc600fc41580250fe201b42ed80590006187413780090fe200042e286190bf617fc00b87d70a461754033862080db0024001800100ca171200ac0030c3a0134013802100120bac1cf8014807f000c30e803f0a8e17da02cc46d0c2100fe004800301ca1872016c0130c320024012894b0fe10096001861d0a5e0c8c01380230c120e0c001861d0c12014c0138023072211f2009c4b70006187400480130c4a000450240158baa0ea400285de8027000c295861c800f03f416540038c12013402a805300061d2c00383891459000e003802700460d943048003000a176c1c9837f0802038431240038012001c30480270046000c37785c4800717dc0038609004e008c2a08621070e0fd400184dd1165001e004802d0baa001c00180130b5617aa009c009105603a4004882b000e1f143f84007801200b42ea80070b9e004c03e882b010218841e7800302ee08442fd85ff002e005449388d500561424112805909de0cc40a887fb0b5a00944b585e28027000c26e800910560204310802d0baa0f3c00380bb010a021c11c8091007e004c0364091801220ac0408621005a17541e788d480db24bc310403f8c420f3c4978621017617fc0368091007e15d2043c0030bf6005c26a821b043a0da41b380130631021600184dd00121fc42fd85ff002e021a040c0090b9e001c001808100e61edc1884081810200243f885cf10c2000c11984e5000e008401180d5010a001c010802301aa000c26e800910561fc42fd85ff002e09942f580878422089c06c8224810b0a9c13940818012173c003807d010209ac2f186110006107c47c83088103001c001807d0272008401181f501a901f609c80210012008c2f5831104c60352012c02500420812016c007107a0e3c3044007907a0024415800300aa014c02680270046177c304802d09aa084410c85eb0be602042e2800700fa1d2c1c583870bfa0fd4042862112a6024a042c3f5001214a43f8812f082a03b203ec005113617dc0428620800f002430485df107a20ac003838b010d001e029804d00aa000c01682190be6002404085c50c1208442f5821d0436177c41e882b09ca009c2fd8017004617f41d68365070e0fd403e80070aea025409187cd082a03b43104081800600b426984dd0102145a03ec00900fa024e14685ce81030fd4040402d801220ac2ef802d010f175400285f7000603a449e85ea805b02f430480030012177c41e882b0bf617fc00b838b0bfa02942f5802d01e6089c112807f0b9e038c3108093010e140405387fb053a036a071c0030bf617fc00b80090542036e06d87f08127009c01180e2810f034c01280210bf617fc00b800913ae14142848093010e13bc1e986190ff616b44b585e30c2208240d44093804e008c04940f3814a217c2f540e39126104a052c0bd0012029400480e9105502f600485df105604bc2fb80bd01d217aa05ec0090bbe03cc05e80e281e723dc00140ed8a4a1862074c009050a0a6c14c87ef0c4222a42e740e38f6e000a052c2cb0fe1021600485290b89000e071808501d217ac10980030bde002450d82590bbe25b415085ce810b038c13b85ef00aa014c0128023010a143c05240858bde00940118249000600242e280850a4e1832042c003001217143f880e30bde149430c80ed0bc6021412e85eb0bbe084c55082270ff601fc15485ce81db00243f880030b8a149430c80e30bde0094011819703ee03b42d485eb0426089416681570b9e0aa43fd40ed81da139400487f1000609d415388e481db00242e280030a461872074c5ef049e286a001c0030c110396000852d0b890296161824c8007038c31084f30bde009c00480e50baa02943f880050bb6000c2e289270c1a10040ff40a58bde009401180a50bb6096412440a5801203942ea80e3014a24842f540e581c602942f584f30bde009c2fd85ff002e0024011838313e20e242ef882b13de173c05387fb0f8e0a742fb40a581c609dc2f7805500a6013401380250012008c2d4824d1436177c12787f1058600143a584e7014a239441540e38bde0154029804d004e009400480230be60bbc312824d05621fc400084d90c12038c3108241070d)))) (q (q (ReplayFast.packedGroup 6 0xf4001872b0c1e01ac1fd860f0e56005401a80b30f2100d600a80a7000500ce00a80750066026c00a83750f8a0242019c035000600cc3d483fa806700d40438032806b1f1400ac00301460b1400a803502ca019201ac1970006183c372805d01061bfc02c87908007000c3c7807700ae00d404086fe80af015c03a808501360ae45384085858a004404f878d0596021405040a98f1a1274050409f813e1bfc01e80771052015a04fc0770e56183c059806280ef03243c84075910e190200ac07700ea0052042c12903f101c63c880358e56035c37240018f2202a4364800109ca0b1401a801300e100d604280cb000a183c39580350dfe1ea404f40a98f22020c3c880c9014f1f14164808503e6032a052c93b0e31015e02b8856812f04e442b40898512215a041c2a710ad01f6150885680f30a6442b4077812e215a038c50f014d00e601c88a080bf14a4450404f89da145201dc4f30422007c01d823900e2210201dc23710ca017a002c0230f8e001416481e503e21cac30788870596046c01d4005910e215c00280770c1e1cac3c887c701a6064c37f84f30426271c3e4804f0f7a208c3d980830aa60ccc0a1827f07660f7407385810b7d01de05c807680d301f4450401d811201e406d400b8016269440a801d0026032a00ec7a9007a205445580198172215a005c00b003e2052005c03d003a22841e78005093a141c4e780dd11aa134c27782d906620b2c16480bb00d202942f485d90be2058411282bd015a002c00c80d4814b047c05780c1102901a611d823703a201a2050c0a51141027636488d1005a1b94010809d10ad0086468860f0e56008204ec2891239026645486fe812b024c3c64077910e215a008c71900221d9203ac09d10ad016610c886500b20b22037c29901a2215a036c5bd10ad019e03a885680c702a442b4061812a215a02dc0f310ad013e3de815b02a626ec4e380c28077031403b80b0805707a4015803b0906019c05b404382a6085411240318a662282012c2130f6613cc411805b0f79005e011852b09ca1514050400b8bb217b403785e08007000c040831e8007000c01e8051104a002c2918031093a269200ac0630ec9002e2728001006202040648057063e1e9c45486708007000c0288824800700540018523009e009404d800b00da0e34055804304aa01544c2851f041a0c2c00b4043871a278400b804300c101b60018523009e009404e80310102026418f402586ea0de41cf84e904620c1c1788024806300c4036406380c61c62036c06d104a00562728014818f0a7c2f340b98552179a04fc2930bcd020614585e680eb0a742f340578546179a028c2970bcd006e109801a808b084411289cf044e055403a8a77008a014200dc2250f92006c0aa815d13c501361358057026a013202dc3d301c9011e02d84ed0102011c06382d080b713b450c805a80b307c404f4035806a0162054c2910bcd02863c980010e31013e02785e680c70014320404f89ca0284000852b05160c7c02782a300c602a42078a468153243c054406382d2018c21787f480c702e4320404f82d20284031804f0c5202e613487e2809f1394027406382d2139405080630172190413389d506e208c205cc2670fc5028614b88248133198c454877a80d703742478487139e0282024c9cf00d602641e98048816b0a1c2f34069823e04c405c4051816a141402884d302ba0892025c4f90422007c203827b00d2145c4d9822500e20edc0ae855880230014025400d801a00440cf402f891227140178483016d030e4e680c2815b04fc07c406f90ea03e202cc21309f201640378517015a036201ac2cb006a03ac3e4403589f206da016c00b0296208412e802d034a00d4013824281e7024404a85bc81e3279c0ae80da81830f3c06040ed81220dd2074c15d00a10306015850711aa142419a84ef066201ec06040e58aaa0352071c33308f60302040c35f0101001e1af800680f70d7c03d404786be011a059c35f0165035e1af80d680370d7c00d400986be0022010c35f004102d61af80b481c30d7c4c4409f86be027a022c35f0089036e1af87b481b30d7c11040a186be028206ac35f024d02661af8098819f0d7c46140c786be07b2037c35f00dd03161af858281870d7c4bf40c186be0c8205ec35f07bd02ee1af85b081730d7c2b340b786be16b2058c35f0ab902be1af8934815b13e405740138a7e004a053c4090aa1029629883fc812b0fac1fe40938a920ff2048c39d07f9021e1f483fc810b14f41fe407d8a4e0ff2036c54707f900e629a83fc806314b41fe40298a820ff2009c5250a7a004a00ac0011141004e00f802907fa00e43198723016e01b4390870b0bea1c3c069800f0cae0fc4009807301060054112807d0de226cc27c80af05521a740aa871912fe00c421080c2806304b438585f5075e218c2ac82ed04fe1c340e181c706a600c203ec01f00520ff401c86330e4601b4390870b001e02e200ac01300da00e4390801f00520314319401380da00e439083fd003e00a431987230e16003c32b822704262792007c0d3003e004c03f8123044e031c11587b709a608540078975002900e61fe87c707fa01b400f80290c6a19242ec86390c9601bc31880390f8a0ff2036c01f005201b4412807d0c96021431586390bb218d41fe806f0209) (q (ReplayFast.packedGroup 5 0x24c00087910032033400540058032000c36487190022001403080150c81003600c800b00061b2400087910e56183c00d800d00130024320400d80021e4400c801b017e1d9400b800f012e09640dc800d0742037c01b85c9004e0152006c01900061b2400087910016006c009878f002e003c12c88e10d161cac30782e70f9621441098215042e273c24784870dfe036c158822b13420032009c00b0026006200dc00b00061b2434580010f22005c04680948033003c00580010f22000c364872b0c1e0064014802d0c82006c04486fe8053006400780030d921c6400280ad0c81006600c8719001600043c880030d921a2c046802480331a2c49d800a802f1a2c052800a8027005c00c400f80161b94009800f000e000c364872b0c1e0224019400f8026000c36480010f22002c00f872b001e0d9446088510666121c26280bc801f000c364800f0c821b9410884cc80330004066879080271b9400186c900021e44005872b0c1e0064320804500061b2432080050025006600580190e32003c39580010f22183c024400f80b6003a00cc00b00320096018878c8033000c36480010f2212dc046809d0d15004e01c8718801f1d9400186c90dca0844000879100161cac307807a8017066c37f80030d9200640028641001e004c3c7800b0372009401480410ee500960cd86ff00061b2400c80050c82003c009878f00021e44395802b0052097434589cf004900ae00186c900320014320802b04ba022a015c19b0dfe0064009878f00530004038401380061b2400c80050c82018c01487650746004c00186c9003200140368640805300043c880630dfe1274007401380021e4448786fe801f000c3648019000a190402d80010f22066c37f80030d920064162872b0c1e00f4008800f07f61b9401580128033019c38c4015837203b2009c0030d92001432080ad0d15003e1628011007a000c36480010f221cac30780a912961eec01d808f0f91000600186c900261e3400787190f52000c364800f0e32006400080130f1a091c34580050c82005405686e4802b003c003c71900061b24395860f000d000627f800f0e320004034400f80061b2400f872b0a7e14ec02f80290f1e01f4063800f0c8200d437282110ee61f2c345826b11561d941c78015044900d6001878d0d9200b412c868b123621b40298a270dfd00ce02586fe802b1edc0a8807314ea013401f89f5046d000e0018719002a0a6c3c8401580061c64019878d002a01bc028401580061c64019878d007213b400a403380061c6404980330a3a000c03c87188067000c0188718802b15bc08e4003806a1e4401982c50022) (ReplayFast.packedGroup 3 0x190403f88c11102089c1ed83cb0426085437f822b01e202d2006c00900021e4400186c9000a007c395860f118222041ed83cb10a2003400789e7016e03a4384400f896e003a005c60f0e56000c36480010f22001434580cf00221c62003c6e5000e004c049800a80271b9400186c900021e440038211000a02d437f88230f6e03bc4234011805e0252007c0e3009d00360008791000a1cac30780b30f19002e00186c9000a00040108790801300e438c800500021e44395860f01660fea002c00f0016000c36480010f221cac3078019001a00140088719005a0022008c0050032002c00087910e56183c0234005800a))) (q (ReplayFast.packedGroup 2 0xc36480010f220014345860f005e0092004c72b00021e4400280070d161c641238009060204a41ea820f0fbe273c283841709de0cb407040098c1e1cac00186c900021e44003800502520f5439e88a7139e010c45c841709de0d2c00e4007800e0024000879100061b24002872b0c1e002c0068719005a) (q (ReplayFast.packedGroup 1 0x2400380010f22000c364800513de19040068031013900360008791000a001c05a80988017001400387c50e31002600280010f22001c28e80090e56) (ReplayFast.packedGroup 0 0x11800500021e44003851d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h30 h31 h43 h44 h50 h58 h64 h66 h73 h94 h113 h128 h188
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1213,Z2414,Z3920⟩,⟨Z453,(R (R Z1473 u31 31) u157 157),Z2753,Z3988⟩,⟨(R u7 Z716 7),Z1818,Z3166,Z4060⟩,⟨Z928,(R (R Z2219 u105 105) u123 123),Z3449,Z4148⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1254 57),(R u121 (R u113 Z2519 113) 121),Z3936⟩,⟨(R (R Z491 u66 66) u73 73),(R u94 Z1542 94),Z2807,Z4005⟩,⟨Z770,(R u37 (R Z1888 u5 5) 37),(R (R Z3263 u123 123) u125 125),Z4077⟩,⟨(R (R Z995 u28 28) u148 148),Z2264,Z3632,Z4164⟩⟩,⟨⟨Z264,Z1384,(R Z2645 u123 123),(R Z3954 u50 50)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1597,(R (R Z2881 u64 64) u184 184),Z4024⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1988 71) 101),(R u128 Z3306 128),Z4110⟩,⟨Z1076,(R (R Z2325 u105 105) u125 125),Z3752,Z1076⟩⟩,⟨⟨(R u7 Z343 7),Z1430,Z2682,Z3971⟩,⟨Z602,Z1723,(R u57 Z3012 57),(R Z4042 u43 43)⟩,⟨(R Z889 u50 50),(R u57 Z2074 57),Z3327,(R Z4132 u43 43)⟩,⟨(R u71 Z1175 71),Z2356,Z3899,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1221,Z2435,(R Z3924 u43 43)⟩,⟨Z457,(R u94 Z1529 94),Z2767,Z3992⟩,⟨(R u71 Z740 71),(R (R Z1844 u44 44) u164 164),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4064⟩,⟨Z943,Z2250,Z3488,Z4152⟩⟩,⟨⟨Z141,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 (R u113 Z2532 113) 121),Z3940⟩,⟨Z499,(R u94 Z1546 94),Z2815,Z4010⟩,⟨Z774,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 Z3294 128),Z4089⟩,⟨Z1019,Z2269,Z3661,Z1019⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1391 u89 89) u123 123),Z2655,Z3958⟩,⟨Z575,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2908,(R Z4028 u50 50)⟩,⟨(R u65 Z840 65),Z2011,(R u128 Z3310 128),Z4114⟩,⟨Z1083,Z2335,Z3811,Z1083⟩⟩,⟨⟨(R u71 Z365 71),Z1436,Z2686,Z3975⟩,⟨Z652,Z1749,(R u128 Z3097 128),Z4046⟩,⟨Z895,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3385,Z4136⟩,⟨Z1189,Z2367,Z3903,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1239 57),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3928 u50 50)⟩,⟨Z461,(R u94 Z1534 94),(R Z2776 u50 50),Z3996⟩,⟨(R u71 Z749 71),Z1853,Z3225,Z4069⟩,⟨Z954,Z2255,Z3501,(R Z4156 u50 50)⟩⟩,⟨⟨Z159,(R (R Z1338 u89 89) u122 122),(R Z2593 u122 122),Z3944⟩,⟨Z526,Z1580,Z2829,Z4014⟩,⟨Z778,(R u37 Z1911 37),(R u128 Z3298 128),Z4097⟩,⟨Z1025,(R u37 Z2278 37),Z3668,Z1025⟩⟩,⟨⟨(R u71 Z321 71),Z1422,Z2665,Z3962⟩,⟨Z589,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2924 57),Z4032⟩,⟨Z864,Z2028,(R u128 Z3315 128),(R Z4120 u50 50)⟩,⟨(R u7 Z1135 7),Z2342,Z3824,(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z398 1),Z1441,Z2690,Z3979⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1761 u66 66) u97 97),(R u57 Z3111 57),Z4050⟩,⟨Z905,Z2156,Z3412,(R Z4140 u43 43)⟩,⟨Z1196,Z2374,Z3907,Z1196⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1248 57),(R u128 Z2464 128),Z3932⟩,⟨Z479,(R u94 Z1538 94),Z2794,Z4000⟩,⟨Z762,Z1866,(R (R (R Z3235 u31 31) u64 64) u191 191),(R Z4073 u50 50)⟩,⟨Z971,Z2259,Z3548,Z4160⟩⟩,⟨⟨Z187,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R Z2618 u49 49) u179 179),Z3949⟩,⟨(R Z541 u73 73),Z1590,Z2863,Z4018⟩,⟨Z796,(R u37 (R u7 Z1962 7) 37),(R u128 Z3302 128),(R Z4106 u43 43)⟩,⟨(R Z1046 u5 5),(R Z2299 u173 173),Z3699,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1426,Z2677,Z3966⟩,⟨Z595,(R u37 (R u1 Z1666 1) 37),(R u57 Z3000 57),Z4036⟩,⟨Z876,Z2054,Z3321,Z4126⟩,⟨(R u71 Z1163 71),Z2348,Z3895,(R u71 Z1163 71)⟩⟩,⟨⟨Z446,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2696,Z3983⟩,⟨Z700,Z1799,(R u57 Z3118 57),Z4056⟩,⟨Z919,(R (R Z2168 u105 105) u122 122),Z3427,(R Z4144 u43 43)⟩,⟨Z1201,Z2392,Z3911,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1215,Z2415,Z3921⟩,⟨Z454,(R (R Z1499 u89 89) u125 125),Z2755,Z3989⟩,⟨(R u7 Z723 7),(R (R Z1839 u44 44) u164 164),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4061⟩,⟨Z935,(R (R Z2220 u105 105) u123 123),Z3469,Z4149⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1288,(R u121 (R u113 Z2523 113) 121),Z3937⟩,⟨Z493,(R u94 Z1543 94),Z2808,Z4006⟩,⟨Z771,(R u101 Z1891 101),(R u128 Z3291 128),Z4078⟩,⟨(R (R Z996 u28 28) u148 148),Z2265,Z3633,Z4165⟩⟩,⟨⟨(R u7 Z304 7),(R Z1388 u89 89),Z2647,Z3955⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1603,(R (R Z2884 u64 64) u184 184),Z4025⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1997 71) 101),(R u128 Z3307 128),Z4111⟩,⟨Z1077,Z2329,Z3754,Z1077⟩⟩,⟨⟨(R u7 Z344 7),Z1432,Z2683,(R Z3972 u43 43)⟩,⟨Z605,Z1727,(R u57 Z3014 57),Z4043⟩,⟨Z891,(R Z2086 u43 43),Z3328,Z4133⟩,⟨Z1182,Z2361,Z3900,Z1182⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1225,Z2439,Z3925⟩,⟨Z458,(R u94 Z1531 94),Z2768,(R Z3993 u50 50)⟩,⟨(R u71 Z742 71),Z1847,(R u128 (R u94 Z3199 94) 128),Z4065⟩,⟨Z945,Z2251,Z3491,(R Z4153 u50 50)⟩⟩,⟨⟨Z155,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u113 (R Z2537 u97 97) 113),Z3941⟩,⟨(R Z515 u43 43),(R u94 Z1549 94),Z2817,(R Z4011 u50 50)⟩,⟨Z775,(R u37 Z1906 37),(R u128 Z3295 128),(R Z4091 u50 50)⟩,⟨Z1020,Z2270,Z3663,Z1020⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1392 u123 123),Z2656,Z3959⟩,⟨Z576,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R u57 Z2919 57),Z4029⟩,⟨(R u113 (R u65 Z847 65) 113),Z2022,(R u128 Z3312 128),Z4115⟩,⟨(R u94 Z1122 94),Z2339,Z3816,(R u94 Z1122 94)⟩⟩,⟨⟨(R u71 Z366 71),Z1437,Z2687,Z3976⟩,⟨Z653,Z1750,(R (R Z3102 u122 122) u123 123),Z4047⟩,⟨Z897,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3386,Z4137⟩,⟨Z1191,Z2368,Z3904,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1242 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3929⟩,⟨Z462,(R u94 Z1535 94),(R Z2778 u50 50),Z3997⟩,⟨(R u71 Z751 71),Z1854,(R (R Z3232 u64 64) u191 191),Z4070⟩,⟨Z958,Z2256,Z3505,(R Z4157 u50 50)⟩⟩,⟨⟨Z161,Z1341,Z2594,Z3945⟩,⟨Z529,Z1584,Z2855,Z4015⟩,⟨Z780,(R u37 Z1913 37),(R u128 Z3299 128),Z4099⟩,⟨Z1028,(R u37 Z2285 37),Z3670,Z1028⟩⟩,⟨⟨(R u71 Z327 71),Z1423,Z2666,Z3963⟩,⟨Z592,(R u128 Z1641 128),(R u57 Z2925 57),Z4033⟩,⟨Z866,Z2029,Z3317,(R Z4121 u50 50)⟩,⟨(R u7 Z1139 7),Z2343,Z3854,(R u7 Z1139 7)⟩⟩,⟨⟨Z440,Z1442,Z2691,Z3980⟩,⟨(R (R Z678 u30 30) u142 142),(R (R Z1763 u66 66) u97 97),(R u57 Z3112 57),Z4051⟩,⟨Z908,(R (R Z2164 u105 105) u122 122),Z3413,(R (R Z4141 u43 43) u50 50)⟩,⟨Z1197,Z2379,Z3908,Z1197⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1250 57),(R u128 Z2477 128),Z3933⟩,⟨Z482,(R u94 Z1539 94),Z2797,Z4001⟩,⟨Z764,Z1868,(R (R (R Z3236 u31 31) u64 64) u191 191),Z4074⟩,⟨Z982,Z2261,Z3550,Z4161⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1365 u28 28) u155 155),Z2630,Z3951⟩,⟨Z546,Z1591,Z2866,Z4019⟩,⟨Z797,(R u37 (R u7 Z1971 7) 37),(R u128 Z3303 128),Z4107⟩,⟨Z1051,(R u101 Z2304 101),Z3706,Z1051⟩⟩,⟨⟨(R u7 Z339 7),Z1427,Z2678,Z3968⟩,⟨Z596,(R u37 (R u1 Z1672 1) 37),(R u57 Z3001 57),Z4038⟩,⟨Z878,Z2056,Z3322,Z4127⟩,⟨(R u71 Z1165 71),Z2349,Z3896,(R u71 Z1165 71)⟩⟩,⟨⟨Z450,(R (R (R Z1470 u30 30) u31 31) u157 157),(R u37 Z2703 37),Z3984⟩,⟨(R u7 Z707 7),(R Z1813 u97 97),(R u57 Z3123 57),(R Z4057 u43 43)⟩,⟨Z922,Z2205,Z3443,(R Z4145 u43 43)⟩,⟨Z1202,(R Z2404 u43 43),Z3913,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1219,Z2420,Z3922⟩,⟨Z455,(R u94 Z1527 94),Z2757,Z3990⟩,⟨(R u71 Z736 71),(R (R Z1842 u44 44) u164 164),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4062⟩,⟨Z938,(R Z2221 u123 123),Z3470,Z4150⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 (R u113 Z2525 113) 121),Z3938⟩,⟨Z494,(R u94 Z1544 94),Z2810,Z4008⟩,⟨Z772,(R u101 Z1892 101),(R u128 Z3292 128),Z4085⟩,⟨Z1017,Z2266,Z3644,Z4166⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1389 u89 89) u123 123),Z2652,Z3956⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1606,(R (R Z2885 u64 64) u184 184),(R Z4026 u43 43)⟩,⟨(R u1 Z819 1),(R u101 (R u71 Z1999 71) 101),(R u128 Z3308 128),Z4112⟩,⟨Z1080,Z2330,Z3756,Z1080⟩⟩,⟨⟨(R Z360 u136 136),Z1434,Z2684,Z3973⟩,⟨Z609,(R Z1735 u50 50),Z3052,(R Z4044 u50 50)⟩,⟨Z892,Z2117,Z3382,(R Z4134 u50 50)⟩,⟨Z1184,Z2362,Z3901,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1227,Z2444,Z3926⟩,⟨Z459,(R u94 Z1532 94),Z2769,Z3994⟩,⟨(R u71 Z746 71),Z1848,(R u128 (R u94 Z3200 94) 128),Z4067⟩,⟨Z948,Z2252,Z3493,(R Z4154 u50 50)⟩⟩,⟨⟨Z156,(R u94 Z1326 94),(R u113 Z2570 113),Z3942⟩,⟨(R Z519 u43 43),(R u94 Z1550 94),Z2821,Z4012⟩,⟨Z776,(R u37 Z1908 37),(R u128 Z3296 128),Z4093⟩,⟨Z1021,Z2275,Z3665,Z1021⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1393 u89 89) u123 123),Z2657,Z3960⟩,⟨Z579,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R u57 Z2921 57),Z4030⟩,⟨(R u113 (R u65 Z853 65) 113),Z2025,(R u128 Z3313 128),(R Z4116 u43 43)⟩,⟨Z1125,Z2340,Z3820,Z1125⟩⟩,⟨⟨(R u1 Z389 1),Z1439,Z2688,Z3977⟩,⟨Z656,Z1752,(R u57 Z3106 57),Z4048⟩,⟨Z899,(R (R Z2142 u58 58) u170 170),Z3388,Z4138⟩,⟨Z1193,Z2372,Z3905,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1244 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3930⟩,⟨Z465,(R u94 Z1536 94),Z2786,Z3998⟩,⟨Z758,Z1860,(R (R (R Z3233 u31 31) u64 64) u191 191),(R Z4071 u43 43)⟩,⟨Z966,Z2257,Z3524,Z4158⟩⟩,⟨⟨Z184,(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R Z2615 u49 49) u179 179),Z3946⟩,⟨Z538,Z1585,Z2856,Z4016⟩,⟨Z790,(R u101 Z1932 101),(R u128 Z3300 128),Z4101⟩,⟨Z1032,(R u37 Z2287 37),Z3689,Z1032⟩⟩,⟨⟨(R u71 Z328 71),Z1424,Z2667,Z3964⟩,⟨Z593,(R u128 Z1642 128),(R u57 Z2928 57),Z4034⟩,⟨Z869,Z2031,Z3318,Z4122⟩,⟨(R u7 Z1145 7),Z2345,Z3866,(R u7 Z1145 7)⟩⟩,⟨⟨Z443,Z1446,Z2692,Z3981⟩,⟨(R u94 Z695 94),Z1765,(R u57 Z3116 57),Z4054⟩,⟨Z917,(R (R Z2166 u105 105) u122 122),Z3417,(R Z4142 u43 43)⟩,⟨Z1199,Z2382,Z3909,Z1199⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1251 57),(R u128 Z2478 128),Z3934⟩,⟨Z485,(R u94 Z1540 94),Z2798,Z4002⟩,⟨Z765,Z1869,(R u128 Z3246 128),Z4075⟩,⟨(R (R Z992 u28 28) u148 148),Z2262,Z3551,Z4162⟩⟩,⟨⟨(R Z189 u66 66),(R (R (R Z1366 u28 28) u31 31) u155 155),(R u113 Z2632 113),(R Z3952 u43 43)⟩,⟨Z547,Z1592,Z2869,Z4020⟩,⟨Z808,(R u37 (R u7 Z1973 7) 37),(R u128 Z3304 128),(R Z4108 u50 50)⟩,⟨Z1056,(R u101 Z2311 101),Z3746,Z1056⟩⟩,⟨⟨(R u7 Z340 7),Z1428,Z2679,Z3969⟩,⟨Z597,(R u37 (R u1 Z1677 1) 37),(R u57 Z3003 57),Z4039⟩,⟨Z881,Z2061,Z3323,Z4128⟩,⟨(R u71 Z1172 71),Z2351,Z3897,(R u71 Z1172 71)⟩⟩,⟨⟨Z451,(R (R (R Z1471 u30 30) u31 31) u157 157),(R u37 Z2710 37),Z3985⟩,⟨(R u7 Z710 7),(R Z1814 u97 97),(R u57 Z3124 57),Z4058⟩,⟨Z924,(R (R Z2217 u105 105) u123 123),Z3445,(R Z4146 u43 43)⟩,⟨Z1205,(R Z2408 u43 43),Z3916,Z1205⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1220,Z2432,(R Z3923 u43 43)⟩,⟨Z456,(R u94 Z1528 94),Z2762,(R Z3991 u43 43)⟩,⟨(R u71 Z739 71),(R (R Z1843 u44 44) u164 164),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4063⟩,⟨Z940,(R (R Z2222 u105 105) u123 123),Z3472,Z4151⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u121 (R u113 Z2529 113) 121),Z3939⟩,⟨Z496,(R u94 Z1545 94),Z2811,(R Z4009 u43 43)⟩,⟨Z773,(R u101 Z1901 101),(R u128 Z3293 128),(R Z4087 u43 43)⟩,⟨Z1018,Z2268,Z3651,Z4167⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1390 u89 89) u123 123),Z2654,Z3957⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),(R u128 Z2894 128),Z4027⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z2000 71) 101),(R u128 Z3309 128),Z4113⟩,⟨Z1082,Z2332,Z3757,Z1082⟩⟩,⟨⟨(R u71 Z361 71),Z1435,Z2685,(R Z3974 u50 50)⟩,⟨(R Z621 u5 5),(R Z1737 u50 50),(R u128 Z3095 128),Z4045⟩,⟨Z894,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3384,Z4135⟩,⟨Z1187,Z2366,Z3902,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1232,Z2450,(R Z3927 u50 50)⟩,⟨Z460,(R u94 Z1533 94),Z2773,Z3995⟩,⟨(R u71 Z748 71),Z1851,Z3211,Z4068⟩,⟨Z952,Z2253,Z3500,(R Z4155 u50 50)⟩⟩,⟨⟨Z158,(R u94 Z1331 94),Z2583,Z3943⟩,⟨Z525,(R u94 Z1552 94),Z2824,Z4013⟩,⟨Z777,(R u37 Z1910 37),(R u128 Z3297 128),Z4095⟩,⟨Z1022,Z2276,Z3666,Z1022⟩⟩,⟨⟨(R u71 Z320 71),Z1421,Z2664,Z3961⟩,⟨Z581,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u57 Z2922 57),Z4031⟩,⟨(R u113 (R u65 Z856 65) 113),Z2026,(R u128 Z3314 128),Z4118⟩,⟨(R u7 Z1132 7),Z2341,Z3823,(R u7 Z1132 7)⟩⟩,⟨⟨(R u1 Z392 1),Z1440,Z2689,Z3978⟩,⟨Z659,Z1755,(R u57 Z3110 57),Z4049⟩,⟨Z903,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3390,Z4139⟩,⟨Z1195,Z2373,Z3906,Z1195⟩⟩⟩,⟨⟨⟨Z88,(R u57 Z1245 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3931⟩,⟨Z478,(R u94 Z1537 94),Z2792,Z3999⟩,⟨Z761,Z1865,(R (R (R Z3234 u31 31) u64 64) u191 191),Z4072⟩,⟨Z970,Z2258,Z3545,Z4159⟩⟩,⟨⟨Z185,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R Z2616 u49 49) u179 179),Z3948⟩,⟨(R Z540 u73 73),Z1586,Z2859,Z4017⟩,⟨Z795,(R u101 Z1936 101),(R u128 Z3301 128),Z4105⟩,⟨Z1041,(R u37 Z2291 37),Z3696,Z1041⟩⟩,⟨⟨(R u71 Z330 71),Z1425,Z2675,Z3965⟩,⟨Z594,(R u128 Z1651 128),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),Z4035⟩,⟨Z875,Z2034,Z3319,Z4124⟩,⟨(R u7 Z1148 7),Z2346,Z3868,(R u7 Z1148 7)⟩⟩,⟨⟨Z444,Z1447,Z2693,Z3982⟩,⟨(R u94 Z697 94),(R Z1791 u43 43),(R u57 Z3117 57),Z4055⟩,⟨Z918,(R (R Z2167 u105 105) u122 122),Z3424,(R Z4143 u43 43)⟩,⟨Z1200,Z2385,Z3910,Z1200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1253 57),(R u121 (R u113 Z2516 113) 121),Z3935⟩,⟨(R (R Z487 u66 66) u73 73),(R u94 Z1541 94),Z2806,Z4003⟩,⟨Z768,(R u37 Z1885 37),(R u128 Z3247 128),Z4076⟩,⟨(R (R Z994 u28 28) u148 148),Z2263,Z3613,Z4163⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1367 u31 31) u155 155),(R u113 Z2636 113),Z3953⟩,⟨Z557,Z1595,(R (R Z2880 u64 64) u184 184),Z4023⟩,⟨Z811,(R u37 (R u7 Z1974 7) 37),(R u128 Z3305 128),Z4109⟩,⟨(R Z1075 u69 69),(R u101 Z2317 101),Z3749,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 Z342 7),Z1429,Z2681,Z3970⟩,⟨Z598,Z1712,(R u57 Z3010 57),Z4041⟩,⟨(R Z887 u50 50),(R u57 Z2070 57),Z3324,Z4130⟩,⟨(R u71 Z1174 71),Z2353,Z3898,(R u71 Z1174 71)⟩⟩,⟨⟨Z452,(R (R Z1472 u30 30) u157 157),(R u37 Z2716 37),Z3987⟩,⟨(R u7 Z714 7),(R Z1817 u97 97),Z3158,(R Z4059 u50 50)⟩,⟨Z926,(R Z2218 u105 105),Z3446,(R Z4147 u50 50)⟩,⟨Z1209,Z2409,Z3919,Z1209⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
