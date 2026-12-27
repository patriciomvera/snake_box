import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 1161964988953313284) (lf 125355869110316) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 35737416605737) (lf 136903762043081) (lf 1720444884832075870)) (node (node (lf 1286297) (lf 14227767375) (lf 1286297) (lf 1286297)) (lf 1423205656064114732) (lf 105784551419033653416149022) (lf 3244315)) (node (lf 53328528793625) (lf 46734412128261) (lf 991335) (lf 3277149)) (node (lf 2751782921) (lf 8707854109071898083468) (lf 909421) (lf 16643981319))) (node (node (node (lf 79791760605864921497911300) (lf 136351656640566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3959873587) (lf 9150593986187708924056) (lf 141304359002337)) (node (node (lf 117658348617879) (lf 117661971955796) (lf 117658348617879) (lf 117658348617879)) (lf 69823216705567) (lf 53332690051153) (lf 3440941)) (node (lf 123705863938193) (lf 126458200178887) (lf 7449976939) (lf 3359083)) (node (lf 102816082665643) (lf 123709085556881) (lf 1666398938913718322) (lf 125354526933016))) (node (node (node (lf 647199) (lf 12885450816) (lf 647199) (lf 647199)) (lf 12953526455) (lf 1810525) (lf 3252619)) (node (node (lf 120409073885339) (lf 138553498501216) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866527) (lf 15504023779) (lf 3375425)) (node (lf 1315106069458231300) (lf 972891882211803272) (lf 7315742765) (lf 3473785)) (node (lf 97318390292621) (lf 186923151433810) (lf 8389615707) (lf 15033663584))) (node (node (node (lf 5435957257) (lf 15033172035) (lf 5435957257) (lf 5435957257)) (lf 136901614182553) (lf 139103322218709) (lf 3244303)) (node (lf 6375596059) (lf 11806208975238779502624) (lf 61029808365639) (lf 3342667)) (node (lf 10847144907794660253702) (lf 6241787981) (lf 1135037413930598572) (lf 3473791)) (node (lf 4228243495) (lf 122610110882003) (lf 2072701) (lf 123156577386536)))) (node (node (node (node (lf 2483134469) (lf 139649520484396) (lf 2483134469) (lf 2483134469)) (lf 4362477609) (lf 136904298930389) (lf 141304358985967)) (node (node (lf 1237015) (lf 15033172047) (lf 1237015) (lf 1237015)) (lf 35738356244527) (lf 123710025195735) (lf 3227941)) (node (lf 53330676293657) (lf 125907840344261) (lf 8121016361) (lf 3277151)) (node (lf 101716168335497) (lf 909391) (lf 7449747505) (lf 92369177608216))) (node (node (node (lf 109961364504713) (lf 12482797626) (lf 109961364504713) (lf 109961364504713)) (lf 1499191) (lf 6376087579) (lf 141304358772929)) (node (node (lf 1261025489527685128) (lf 136353669906516) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115691405495) (lf 1585320401457250336) (lf 3424567)) (node (lf 8265006124671624741008) (lf 5436416071) (lf 7181459499) (lf 3441009)) (node (lf 12550791339) (lf 1728595) (lf 16779067602) (lf 139648178307096))) (node (node (node (lf 1433745) (lf 116561118134336) (lf 1433745) (lf 1433745)) (lf 136902151184567) (lf 53332555767885) (lf 3416479)) (node (node (lf 10537361549) (lf 138553766936676) (lf 10537361549) (lf 10537361549)) (lf 9371810785588751548590) (lf 1892579) (lf 3506497)) (node (lf 1417381) (lf 876623) (lf 8389501005) (lf 3219847)) (node (lf 792728653582860428) (lf 119311307530437) (lf 8523833403) (lf 16912711804))) (node (node (node (lf 82209907429036952849055752) (lf 16912449603) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 94905178124558541550665754) (lf 139103053717709) (lf 3457297)) (node (lf 10805829783) (lf 141300197744825) (lf 131407143526599) (lf 3375445)) (node (lf 127005338443943) (lf 5167947789) (lf 1957999) (lf 1277959)) (node (lf 11879702695) (lf 122609976631495) (lf 1711436586065559612) (lf 138549740404776)))) (node (node (node (node (lf 319495) (lf 109963377180726) (lf 319495) (lf 319495)) (lf 106114751783081) (lf 136904298930377) (lf 141304358756543)) (node (node (lf 47830836387863) (lf 15435874383) (lf 47830836387863) (lf 47830836387863)) (lf 35738356211743) (lf 140202833862815) (lf 3326247)) (node (lf 10625756967207516225552) (lf 125358554284229) (lf 827433) (lf 3375457)) (node (lf 828755251310133384) (lf 1958095) (lf 663601) (lf 105563317338136))) (node (node (node (lf 95118293082253) (lf 116560715481146) (lf 95118293082253) (lf 95118293082253)) (lf 1396149973036711958) (lf 16846135515) (lf 141303956119745)) (node (node (lf 153933775577096) (lf 125358687682646) (lf 153933775577096) (lf 153933775577096)) (lf 106115691372719) (lf 141302345490593) (lf 3391803)) (node (lf 1400999) (lf 110514274869385) (lf 16846266603) (lf 3391859)) (node (lf 1417261) (lf 6107619411) (lf 17181909208) (lf 12483526714))) (node (node (node (lf 1695919) (lf 126456722931776) (lf 1695919) (lf 1695919)) (lf 12953526441) (lf 12839366271999406669900) (lf 3178761)) (node (node (lf 14832345229) (lf 139653412798566) (lf 14832345229) (lf 14832345229)) (lf 9371806279240076607646) (lf 13134568224772871192612) (lf 3227973)) (node (lf 125905692598437) (lf 1794253) (lf 139104127639781) (lf 3441021)) (node (lf 1062946280693858444) (lf 990910679573217476) (lf 16980599019) (lf 102265856147496))) (node (node (node (lf 10805715081) (lf 116561655005256) (lf 10805715081) (lf 10805715081)) (lf 137451705688234) (lf 1826911) (lf 3277079)) (node (lf 12819095707) (lf 565315) (lf 130857387704486) (lf 3359063)) (node (lf 127005875364007) (lf 14832771277) (lf 8523735087) (lf 12482723847)) (node (lf 16040452267) (lf 972895731106496662) (lf 141304224653533) (lf 105564659515436)))) (node (node (node (node (lf 40133852209157) (lf 117659958689846) (lf 40133852209157) (lf 40133852209157)) (lf 864788446912544936) (lf 9150593986187843240136) (lf 1153061709118423230)) (node (node (lf 84023517546408279781031942) (lf 16912449615) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638576148527) (lf 8265145767599913156766) (lf 3260715)) (node (lf 123705863954585) (lf 98531217785703672605851654) (lf 991273) (lf 3514795)) (node (lf 1342104577880981547) (lf 53331750363153) (lf 1007667) (lf 13892780056))) (node (node (node (lf 112161729937549) (lf 126456320278586) (lf 112161729937549) (lf 112161729937549)) (lf 104465954168982) (lf 14967070875) (lf 1157563659344150720)) (node (node (lf 1270046982769172498) (lf 139652339056726) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 105015911309487) (lf 9445746397715736690848) (lf 3326269)) (node (lf 1351717) (lf 7969930299079227113608) (lf 15772442795) (lf 3375481)) (node (lf 90673421184014633310388236) (lf 14698602707) (lf 140754200232120) (lf 1278031))) (node (node (node (lf 2214731789) (lf 13422362691) (lf 2214731789) (lf 2214731789)) (lf 16711622825) (lf 123709890977949) (lf 3244301)) (node (lf 2214846487) (lf 35738356162593) (lf 1062975421309026468) (lf 3162443)) (node (lf 30239724216359) (lf 1925339) (lf 139104127590573) (lf 3359103)) (node (lf 4228259887) (lf 1540282755446358086) (lf 17114816731) (lf 11274936360))) (node (node (node (lf 14027202705) (lf 126457259802696) (lf 14027202705) (lf 14027202705)) (lf 68723839311931) (lf 53332690001951) (lf 3424537)) (node (lf 14966841503) (lf 1613893) (lf 843877) (lf 3539287)) (node (lf 22542605918217) (lf 15906480325) (lf 140203773485231) (lf 14227767303)) (node (lf 1450033) (lf 119311441764553) (lf 139105000063196) (lf 13892943916))))) (node (node (node (node (node (lf 872488965) (lf 126455380754476) (lf 872488965) (lf 872488965)) (lf 35737416605713) (lf 119311441666201) (lf 1720444884832075838)) (node (node (lf 1745049) (lf 14228774996) (lf 1745049) (lf 1745049)) (lf 1423205656265465900) (lf 105785658228184424664121374) (lf 3277083)) (node (lf 53330676293663) (lf 55531042021381) (lf 843849) (lf 3162463)) (node (lf 26940786647049) (lf 663631) (lf 7449976913) (lf 16912449543))) (node (node (node (lf 110512261177481) (lf 138550679928886) (lf 110512261177481) (lf 110512261177481)) (lf 3691405331) (lf 1794139) (lf 141304359002305)) (node (node (lf 117659959230615) (lf 123159530176596) (lf 117659959230615) (lf 117659959230615)) (lf 69823216672815) (lf 53332690051105) (lf 3522861)) (node (lf 123708011454621) (lf 1646665) (lf 7315742763) (lf 3285391)) (node (lf 12550774955) (lf 123709085524113) (lf 2056419) (lf 126454038577176))) (node (node (node (lf 647215) (lf 109964048269376) (lf 647215) (lf 647215)) (lf 12416639145) (lf 53332555817045) (lf 3285391)) (node (node (lf 119857371906203) (lf 139653010145376) (lf 119857371906203) (lf 119857371906203)) (lf 140200551833775) (lf 15772459235) (lf 3408193)) (node (lf 11611218085) (lf 647245) (lf 68726792478821) (lf 3506553)) (node (lf 130303739125901) (lf 186922681647172) (lf 8389615675) (lf 15302099044))) (node (node (node (lf 3288604689) (lf 15301640259) (lf 3288604689) (lf 3288604689)) (lf 9150449853405433495704) (lf 139103322218701) (lf 3260687)) (node (lf 4228112407) (lf 1441187619047604256) (lf 56631493189671) (lf 3178833)) (node (lf 12282306727) (lf 5436448781) (lf 1067481769849749676) (lf 3506559)) (node (lf 7449468967) (lf 119311441748167) (lf 68726792364093) (lf 125355600674856)))) (node (node (node (node (lf 4630814725) (lf 102266795671606) (lf 4630814725) (lf 4630814725)) (lf 4362477585) (lf 136903762026697) (lf 141304358985919)) (node (node (lf 30238247673875) (lf 15034081376) (lf 30238247673875) (lf 30238247673875)) (lf 35738356244511) (lf 140202833862875) (lf 3227943)) (node (lf 53330676293649) (lf 125908377215173) (lf 6912811049) (lf 3293535)) (node (lf 6789194545579406164104) (lf 1712335) (lf 893009) (lf 94568200896536))) (node (node (node (lf 109962438312073) (lf 109963645616186) (lf 109962438312073) (lf 109962438312073)) (lf 34638307680279) (lf 104576584825608357357961242) (lf 141304224751841)) (node (node (lf 153933775577110) (lf 138552693194836) (lf 153933775577110) (lf 153933775577110)) (lf 106115691405487) (lf 1585320401323032608) (lf 3506487)) (node (lf 1368229) (lf 5436416069) (lf 109412288176133265261609002) (lf 3457393)) (node (lf 129205167055019) (lf 5839167571) (lf 2039929) (lf 11275567144))) (node (node (node (lf 1695889) (lf 117660629778496) (lf 1695889) (lf 1695889)) (lf 101717107875993) (lf 68725987057749) (lf 3449251)) (node (node (lf 14832345243) (lf 139653278580836) (lf 14832345243) (lf 14832345243)) (lf 9371810785588751548574) (lf 1925347) (lf 3522881)) (node (lf 15369347237) (lf 876635) (lf 8389500973) (lf 3375485)) (node (lf 1062946280693907620) (lf 14295916741) (lf 8255266875) (lf 17046929534))) (node (node (node (lf 9731940489) (lf 17046683715) (lf 9731940489) (lf 9731940489)) (lf 94905178124557991190806554) (lf 139103053717661) (lf 3358995)) (node (lf 12819112095) (lf 1153027620231119024) (lf 127008828350631) (lf 3391829)) (node (lf 127005875314855) (lf 7315628109) (lf 8523735147) (lf 11274616839)) (node (lf 12819243183) (lf 118211661586583) (lf 1711436585126035516) (lf 139649252048936)))) (node (node (node (node (lf 581639) (lf 12214460470) (lf 581639) (lf 581639)) (lf 97318390276241) (lf 123709622395033) (lf 140203773386943)) (node (node (lf 47832447000599) (lf 15436734566) (lf 47832447000599) (lf 47832447000599)) (lf 69823350956087) (lf 140202699612375) (lf 3424553)) (node (lf 88521357631641) (lf 125358554316997) (lf 8120999977) (lf 3408225)) (node (lf 828759099802173576) (lf 1712209) (lf 1657385143260282928) (lf 10201096216))) (node (node (node (lf 112710479126669) (lf 117660227125306) (lf 112710479126669) (lf 112710479126669)) (lf 1396146124410372118) (lf 14832853147) (lf 1157564759124410560)) (node (node (lf 14563877015) (lf 126458199326806) (lf 14563877015) (lf 14563877015)) (lf 140200686117047) (lf 8302034753247350751392) (lf 3522875)) (node (lf 1859751) (lf 119310502125705) (lf 15906726059) (lf 3424627)) (node (lf 59926672416811) (lf 5839151123) (lf 17181909176) (lf 12886179904))) (node (node (node (lf 113261375897744) (lf 136352327729216) (lf 113261375897744) (lf 113261375897744)) (lf 12953526425) (lf 12839492374438441861196) (lf 3227913)) (node (node (lf 990879889489084556) (lf 138555109113976) (lf 990879889489084556) (lf 990879889489084556)) (lf 1581121) (lf 129757741859012) (lf 3211591)) (node (lf 15369314469) (lf 1925325) (lf 130307900350637) (lf 3473789)) (node (lf 1433647) (lf 1761367) (lf 16980599003) (lf 105564391079976))) (node (node (node (lf 11879456905) (lf 117661166649416) (lf 11879456905) (lf 11879456905)) (lf 137451705688218) (lf 53332690034775) (lf 3326231)) (node (lf 14966579355) (lf 581699) (lf 127008761233574) (lf 3408215)) (node (lf 1035927981531660455) (lf 15906513101) (lf 69826438324327) (lf 12885426183)) (node (lf 12819226791) (lf 999917878962077846) (lf 1153060609606910172) (lf 11543273516)))) (node (node (node (node (lf 22541666230281) (lf 123157516910646) (lf 22541666230281) (lf 22541666230281)) (lf 797232803100295312) (lf 8265118743802991411352) (lf 1153061708313116862)) (node (node (lf 118209782161559) (lf 16913129596) (lf 118209782161559) (lf 118209782161559)) (lf 34638576148511) (lf 9371954918371161129118) (lf 3309867)) (node (lf 123708011454623) (lf 127008023060679) (lf 598057) (lf 3539297)) (node (lf 1342130966160048171) (lf 6510223377) (lf 811091) (lf 116558433779736))) (node (node (node (lf 253969) (lf 136351925076026) (lf 253969) (lf 253969)) (lf 101167352037526) (lf 14698569883) (lf 3187075)) (node (node (lf 1270064574955216914) (lf 125359358771296) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 105015911309471) (lf 9445746396616225063072) (lf 3277119)) (node (lf 24741763391493) (lf 936859236700815496) (lf 9224444023324234498218) (lf 3408249)) (node (lf 90673421238059478307651596) (lf 119861130461395) (lf 2056315) (lf 1695900))) (node (node (node (lf 5435957261) (lf 1695811) (lf 5435957261) (lf 5435957261)) (lf 16711622809) (lf 139103053766869) (lf 3326221)) (node (lf 4228128799) (lf 11806208975238779502624) (lf 129757741613220) (lf 3195211)) (node (lf 56628540153895) (lf 128657491869900) (lf 130307497500845) (lf 3383707)) (node (lf 7449485359) (lf 1540282755446358038) (lf 17114816699) (lf 13892911144))) (node (node (node (lf 7674638256168252833928) (lf 136352864600136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570860077) (lf 69825498701855) (lf 3490073)) (node (lf 8191210140627843104918) (lf 46734412161093) (lf 8121016421) (lf 3359067)) (node (lf 2751782949) (lf 13758931085) (lf 140203773452463) (lf 14362001415)) (node (lf 35737416622125) (lf 136903762043093) (lf 140754468831452) (lf 116559775957036))))) (node (node (node (node (node (lf 2483101701) (lf 136350985551916) (lf 2483101701) (lf 2483101701)) (lf 4362477613) (lf 136903762043033) (lf 1720444884831944766)) (node (node (lf 1745053) (lf 14362001487) (lf 1745053) (lf 1745053)) (lf 1564735) (lf 105785658228184424395685918) (lf 3326235)) (node (lf 35736342700049) (lf 97926681079912863791333380) (lf 843817) (lf 3211615)) (node (lf 10920688686960707141640) (lf 647239) (lf 909393) (lf 17046683655))) (node (node (node (lf 110512261243017) (lf 139650191573046) (lf 110512261243017) (lf 110512261243017)) (lf 1515685) (lf 6376104027) (lf 141304358969569)) (node (node (lf 1253401) (lf 125358553464916) (lf 1253401) (lf 1253401)) (lf 69823216672799) (lf 1585320401457348688) (lf 3359031)) (node (lf 123705863905425) (lf 44535120453701) (lf 7449960547) (lf 3375473)) (node (lf 15772000427) (lf 941365585509941392) (lf 2056403) (lf 136349643374616))) (node (node (node (lf 9961593105864873607174) (lf 12885549120) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12416639129) (lf 68725987057755) (lf 3326211)) (node (node (lf 119859250970779) (lf 126459138850916) (lf 119859250970779) (lf 119859250970779)) (lf 140200551833759) (lf 1876195) (lf 3440961)) (node (lf 1384613) (lf 745549) (lf 68726792478765) (lf 3539321)) (node (lf 130304007577765) (lf 1531274456545771588) (lf 8523833451) (lf 15436316774))) (node (node (node (lf 5436088337) (lf 15435874371) (lf 5436088337) (lf 5436088337)) (lf 1531963) (lf 123709890863261) (lf 3293455)) (node (lf 6375596055) (lf 1441187618913386528) (lf 61029808136231) (lf 3211601)) (node (lf 15503532199) (lf 6241755205) (lf 1135037413930401964) (lf 3539327)) (node (lf 7449600047) (lf 122610110881943) (lf 1711436586065690716) (lf 126455112319016)))) (node (node (node (node (lf 73735) (lf 105565330604086) (lf 73735) (lf 73735)) (lf 97318524526761) (lf 119311307448473) (lf 141304358887647)) (node (node (lf 47830433718291) (lf 15301640271) (lf 47830433718291) (lf 47830433718291)) (lf 69823350956091) (lf 140202833862871) (lf 3260711)) (node (lf 10625612834976808763408) (lf 125908377247941) (lf 991333) (lf 3318163)) (node (lf 828759099802173604) (lf 1695943) (lf 892977) (lf 100065759117336))) (node (node (node (lf 1155085) (lf 12482895930) (lf 1155085) (lf 1155085)) (lf 34638307581975) (lf 14967087323) (lf 141304224751809)) (node (node (lf 153933305790472) (lf 139652204838996) (lf 153933305790472) (lf 153933305790472)) (lf 106115691405471) (lf 141302345490653) (lf 3522871)) (node (lf 1400997) (lf 114912455614661) (lf 16040960235) (lf 3482023)) (node (lf 15772115115) (lf 6107603027) (lf 3080313) (lf 11544002604))) (node (node (node (lf 1433759) (lf 123158187999296) (lf 1433759) (lf 1433759)) (lf 136901614297257) (lf 68725987057741) (lf 3547567)) (node (node (lf 10805813389) (lf 136354877866086) (lf 10805813389) (lf 10805813389)) (lf 9371810785588751483038) (lf 1876069) (lf 3547567)) (node (lf 1876133) (lf 12175328519692063703106) (lf 68726792429613) (lf 3391869)) (node (lf 1062946280693907596) (lf 14832836821) (lf 8255135803) (lf 94569274638376))) (node (node (node (lf 11879456909) (lf 13422420040) (lf 11879456909) (lf 11879456909)) (lf 105015911211163) (lf 139103053652125) (lf 3211543)) (node (lf 14966595743) (lf 1153027620231119008) (lf 131407143297191) (lf 3424597)) (node (lf 15503581351) (lf 6241755149) (lf 7449960495) (lf 11543085063)) (node (lf 16040468655) (lf 999917878962176198) (lf 141304224768237) (lf 100067101294636)))) (node (node (node (node (lf 1122313) (lf 13893025846) (lf 1122313) (lf 1122313)) (lf 106114751766673) (lf 136904298930329) (lf 1153061709118554334)) (node (node (lf 47832447049751) (lf 16643981391) (lf 47832447049751) (lf 47832447049751)) (lf 69823350956079) (lf 140202699612319) (lf 3522857)) (node (lf 106113677910173) (lf 1630279) (lf 6778593321) (lf 3440993)) (node (lf 1400875) (lf 6510223437) (lf 1007715) (lf 109961363914776))) (node (node (node (lf 112711552868493) (lf 123157785346106) (lf 112711552868493) (lf 112711552868493)) (lf 1396149973036613654) (lf 14967070931) (lf 1157564759124213952)) (node (node (lf 119307280507017) (lf 136353804124246) (lf 119307280507017) (lf 119307280507017)) (lf 140200686117039) (lf 9445746397716005191840) (lf 3195197)) (node (lf 1859755) (lf 119310502109321) (lf 16040943843) (lf 3539315)) (node (lf 33538393350181) (lf 14430150867) (lf 140754200232120) (lf 1278019))) (node (node (node (lf 1187857) (lf 138551351017536) (lf 1187857) (lf 1187857)) (lf 16711688377) (lf 123709890978005) (lf 3178765)) (node (node (lf 1302559) (lf 139654620758136) (lf 1302559) (lf 1302559)) (lf 35738356260913) (lf 129757741858980) (lf 3227975)) (node (lf 15369347237) (lf 1794255) (lf 139104127639725) (lf 3506557)) (node (lf 3288719403) (lf 52232641470487) (lf 16980598971) (lf 11274838056))) (node (node (node (lf 14026940553) (lf 123158724870216) (lf 14026940553) (lf 14026940553)) (lf 137451504222362) (lf 69825498701915) (lf 3375385)) (node (lf 12819095703) (lf 680003) (lf 130857387475110) (lf 3424599)) (node (lf 1384489) (lf 14027432077) (lf 69826438324271) (lf 13422362631)) (node (lf 16040452263) (lf 999917328870719638) (lf 140754468946156) (lf 109962706092076)))) (node (node (node (node (lf 40133852274697) (lf 125356540198966) (lf 40133852274697) (lf 40133852274697)) (lf 864788446912512144) (lf 9150593986187843240088) (lf 1148555359906676926)) (node (node (lf 118209782210711) (lf 17046683727) (lf 118209782210711) (lf 118209782210711)) (lf 69823216705591) (lf 9371950412022486253726) (lf 3375405)) (node (lf 88521223381137) (lf 117661570236615) (lf 8120770601) (lf 3391845)) (node (lf 1342130966965370923) (lf 101553310987325458780586000) (lf 811059) (lf 117657945423896))) (node (node (node (lf 385041) (lf 138550948364346) (lf 385041) (lf 385041)) (lf 855785096552431766) (lf 16846119067) (lf 3195139)) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866551) (lf 1859683) (lf 3326271)) (node (lf 55528357437477) (lf 972888033719779464) (lf 1941613) (lf 3424633)) (node (lf 90673421238057828838834188) (lf 1744981) (lf 8523849851) (lf 14228357204))) (node (node (node (lf 2214731785) (lf 14227767363) (lf 2214731785) (lf 2214731785)) (lf 136902151184553) (lf 139103053766813) (lf 3162383)) (node (lf 6375612447) (lf 1441187619047702576) (lf 1892455) (lf 3244363)) (node (lf 56628540203047) (lf 1679437) (lf 139104127393965) (lf 3408255)) (node (lf 3154468903) (lf 1540278906820018198) (lf 16846250171) (lf 116559507521576))) (node (node (node (lf 1812127763) (lf 138551887888456) (lf 1812127763) (lf 1812127763)) (lf 68723839311917) (lf 69825364451415) (lf 3522841)) (node (lf 1318945) (lf 55531042054213) (lf 6913040457) (lf 3490139)) (node (lf 26940786663433) (lf 15906611405) (lf 1076488969238724782) (lf 15033171975)) (node (lf 35737416622121) (lf 123709622509769) (lf 2089087) (lf 117659287601196))))) (node (node (node (node (node (lf 4630585349) (lf 138550008840236) (lf 4630585349) (lf 4630585349)) (lf 35737416572945) (lf 123709622493385) (lf 1720444884026638398)) (node (node (lf 14228357272) (lf 14362992726) (lf 14228357272) (lf 14228357272)) (lf 35738356244535) (lf 105785658223678075989245982) (lf 3178785)) (node (lf 53328528744465) (lf 117111747322053) (lf 8121016393) (lf 3244383)) (node (lf 101716705222823) (lf 778319) (lf 909361) (lf 10470227992))) (node (node (node (lf 92369178460297) (lf 105565599039546) (lf 92369178460297) (lf 92369178460297)) (lf 1507492) (lf 6241869851) (lf 141304358969537)) (node (node (lf 18143619768329) (lf 126458065109076) (lf 18143619768329) (lf 18143619768329)) (lf 96114251522628260181950494) (lf 1585320401457348640) (lf 3408183)) (node (lf 123708011454609) (lf 4899528773) (lf 7449960491) (lf 3408241)) (node (lf 129205167038635) (lf 1008921229322190992) (lf 1859795) (lf 138548666662936))) (node (node (node (lf 1302673) (lf 13893107776) (lf 1302673) (lf 1302673)) (lf 16711622839) (lf 68725718605909) (lf 3350935)) (node (node (lf 10805813403) (lf 136354743648356) (lf 10805813403) (lf 10805813403)) (lf 7084410014100092207262) (lf 15772475619) (lf 3473729)) (node (lf 15369314469) (lf 745551) (lf 8389501029) (lf 3187075)) (node (lf 130303739076749) (lf 186923151433796) (lf 8523833435) (lf 16644276344))) (node (node (node (lf 5436219409) (lf 16643981379) (lf 5436219409) (lf 5436219409)) (lf 94905178124558541550665770) (lf 139103322218653) (lf 3326223)) (node (lf 6375858207) (lf 106115691389105) (lf 13208364209366475784230) (lf 3342673)) (node (lf 100617059377319) (lf 7315497029) (lf 1135037413527748780) (lf 10200743943)) (node (lf 11879702699) (lf 119311441649815) (lf 1711436586065690684) (lf 136350717116456)))) (node (node (node (node (lf 188423) (lf 12214362166) (lf 188423) (lf 188423)) (lf 106114751783085) (lf 136903762026649) (lf 141304358887615)) (node (node (lf 30238650343447) (lf 15302516836) (lf 30238650343447) (lf 30238650343447)) (lf 35738356211759) (lf 123710025162911) (lf 3309863)) (node (lf 10625756950164884619280) (lf 116561924391109) (lf 827465) (lf 3342687)) (node (lf 792726454291169416) (lf 1827023) (lf 7315529777) (lf 102264782405656))) (node (node (node (lf 1207006482650996740) (lf 13893058618) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1396149973036711974) (lf 14832853203) (lf 141304224555201)) (node (node (lf 1261025489527685128) (lf 123159664394326) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 140200686117051) (lf 141302345490641) (lf 3359035)) (node (lf 1859749) (lf 119310502125765) (lf 15906726115) (lf 3359091)) (node (lf 1053944579064430763) (lf 5704933395) (lf 141303956054201) (lf 12215091254))) (node (node (node (lf 1695903) (lf 125357211287616) (lf 1695903) (lf 1695903)) (lf 136901614297241) (lf 68725718556749) (lf 3383707)) (node (node (lf 14832378013) (lf 138553901154406) (lf 14832378013) (lf 14832378013)) (lf 9371810785588483047582) (lf 6778560549) (lf 3178821)) (node (lf 11611218085) (lf 1695949) (lf 68726792233005) (lf 3416479)) (node (lf 1062944631225090188) (lf 14832804037) (lf 17114833147) (lf 100066832859176))) (node (node (node (lf 14026940557) (lf 13893173320) (lf 14026940557) (lf 14026940557)) (lf 104466155389082) (lf 8265136760400524181660) (lf 3227927)) (node (lf 10671579287) (lf 1153027619828400288) (lf 130857387704518) (lf 3539285)) (node (lf 15503646887) (lf 14027432133) (lf 8523735143) (lf 12214255623)) (node (lf 12819226795) (lf 999917878962176150) (lf 141304224768221) (lf 102266124582956)))) (node (node (node (node (lf 22541666164741) (lf 116560447045686) (lf 22541666164741) (lf 22541666164741)) (lf 106114751733905) (lf 136903761928345) (lf 1153061709118554302)) (node (node (lf 84023517438318590189256710) (lf 16644694136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823350956063) (lf 140202699579551) (lf 3195179)) (node (lf 123705863954589) (lf 56630687899719) (lf 991305) (lf 3490145)) (node (lf 58827831877675) (lf 6510223433) (lf 1007699) (lf 10201194520))) (node (node (node (lf 112711552966797) (lf 125356808634426) (lf 112711552966797) (lf 112711552966797)) (lf 104465954168998) (lf 16846151899) (lf 1157564758855778496)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 140200686117023) (lf 9445746397716005126304) (lf 3277117)) (node (lf 124256223805604) (lf 972891882211819716) (lf 16040943787) (lf 3252619)) (node (lf 90673421238059478307651620) (lf 14698586323) (lf 16711876792) (lf 13423050824))) (node (node (node (lf 1140957193) (lf 139650862661696) (lf 1140957193) (lf 1140957193)) (lf 12416524441) (lf 139103322218715) (lf 3195149)) (node (node (lf 2214846491) (lf 139654889193596) (lf 2214846491) (lf 2214846491)) (lf 35738356260897) (lf 125909249589412) (lf 3342663)) (node (lf 1368103) (lf 1925327) (lf 139104127590605) (lf 3539325)) (node (lf 3288719399) (lf 47834326425623) (lf 17114816747) (lf 109962437656616))) (node (node (node (lf 11879587985) (lf 125357748158536) (lf 11879587985) (lf 11879587985)) (lf 35738222026797) (lf 69825498701911) (lf 3408153)) (node (lf 14966579351) (lf 811075) (lf 1071983720075411622) (lf 3490135)) (node (lf 26940786663461) (lf 14832738501) (lf 140203773485287) (lf 1695751)) (node (lf 16040583343) (lf 123709622509781) (lf 140754468946140) (lf 11543371820)))) (node (node (node (node (lf 40134926082057) (lf 126456051843126) (lf 40134926082057) (lf 40134926082057)) (lf 864788446778294416) (lf 9150562459341049888920) (lf 141304359002361)) (node (node (lf 100066162573463) (lf 17047347326) (lf 100066162573463) (lf 100066162573463)) (lf 69823216705583) (lf 1843297) (lf 3391789)) (node (lf 106113677893777) (lf 126457663258823) (lf 1925227) (lf 3359079)) (node (lf 11745468587) (lf 123709085556937) (lf 679987) (lf 123155503644696))) (node (node (node (lf 647185) (lf 139650460008506) (lf 647185) (lf 647185)) (lf 104465886920854) (lf 9224371956933029675162) (lf 3227907)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 140200551866543) (lf 6913040483) (lf 3350935)) (node (lf 55528357404677) (lf 972891882211819656) (lf 8389501035) (lf 3449251)) (node (lf 90673421238059478307602444) (lf 1531274456545771588) (lf 8389615723) (lf 14362574934))) (node (node (node (lf 3288473609) (lf 14362001475) (lf 3288473609) (lf 3288473609)) (lf 136902151184537) (lf 123709890928845) (lf 3211535)) (node (lf 2080595991) (lf 1441187619047702560) (lf 7449927751) (lf 3260747)) (node (lf 10846928735012546469894) (lf 5436448837) (lf 1135037413930598604) (lf 3441023)) (node (lf 4228243499) (lf 1540282755446259734) (lf 16846119099) (lf 117659019165736))) (node (node (node (lf 10109185075051814371347) (lf 139651399532616) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1423172670715281452) (lf 69825364418591) (lf 3195163)) (node (lf 35736342749209) (lf 55531042086981) (lf 6913040425) (lf 3178845)) (node (lf 3288670247) (lf 15906480269) (lf 1144045712696787118) (lf 15301640199)) (node (lf 4362477615) (lf 136904298930391) (lf 69826438225983) (lf 123156845821996))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x165c1e04a4f811e022c47f49ef84f227ba524c9cd078128fe1ff85b49463058c07a4a2f812608c2516c215041e014a33ec5470bcd19e639f86788c9b193433e465f8cbe0112500c8ad11df02143e5464b8b9e227c4d585d1147e1fac3e588e50c9617ec2ab8a468d4b03cc062464b8b9e29243e585d5107e28c442b8a2f11aa089c1238825050e088412d87a9147e1fac516887f0bda1a94500864b0d8222e4327c64f012623ba526c6c50d5227ca525c037039d280652482270b9e28c442b889f1356175441f86a5140129262e78a3f0fd60534523c511119528be2e78a3f0fd628b443f889f1356168c2898a2f1195291602286e30e8e197251fc5cf147e290e51188d4947f173c44f89ab147e290628688ca947f155c0a98a0a947b1ce42d64a3b82d608da518c5cf14621fac51cc251130528de31685b29463173c51888cb0b9e144c46a8a358c5a28ce12a85b286e30dcc1b885fa9463173c516887f113e26ac2d18a2f8aae281a516c5cf113e26ac28788cb0aae282c0a9851b0fd51a4e39f86929457054c128822694530dec26c4a27929212aa512c62b1185288e12c898294430e5c25546dd8dba0d3250fc7a9143b02043e5492981621bae49486ea9437105c2db4a19821202aa50bc4050b6d285617e897e94270bf41e34a1185f20f1a507c4110b61283600f80b09417168c26a4a09816e03f40694a078612134a502c471096d280e2ab84d493f7058c11b46a58ba2227c4728225010217ec3d489fb10ae18b435249fb8ba2227c47285fb0212230c31586a58d4a23524fcc27705b91b7e3808643869a190c36f46a58b4614344fc464b8ba2227c47285fb0baa20fc4d585a513f6235412382550b5e209442b8221050e280436086c50c9e192c352867913e602ac4688089132127ee2d189fa94030b7c171827703f220244ffc03703a127f62d2830707f20f424fdc51313f3135446549f781561d0c33dc7190cf523ee2d184c311f617ca480c9010cf127d6260831b09e527ce0ad822e93e308142a589ef8b860a1c2f389ed92260b724f5c00f002208ca495c599125527a6084894d0bcd1bc63ad86f093cf10cc06146bb808a0a9c33187230d752796260898a93c712241dc83ec93c3020c3de46d985260b7231dc63b0db20d324efc56f08ee181a4eec5bd0bcd276e296857f03ee07c413849d9863626442d384f293af017c02e82e293ab03cc21c849a93a70eac1ed49d18b92099a4e7c5990c0927363a886ed8e7e1bb24e5c29d046127262cc85e885730ae402982bb817a0aec13942b983420ae21e2c3ad088e0f124e3c31b07e927163cd89c3810a1e1a4e0c4c509a91b6e36d834c85730ae413849bf8c3e17da4dec277107926ee460827d0ffd263e4c785ac85830afc1608052937318844dbc48d0c3126d614e88569367068c13a49b18baa176c46b4673859e09ca323c673069a191c37042ad85560ab24d1c4770c0903ae139827501d6268a4d7c20d00a526b63d580810f1125ee4bd86ec935717442e9835a93530ad415b8052934f112c25549a58c3e16c24d1c1ef00a5268626084d2933f05544cec55909a9266e0a482269333130426b499786f20ddc2f9499582d606424c9c153044d264618d83f0931f240c172454d8b7a15342f3498d8b2e17a24c5c30b09ad26260b1823a855b0ab4029498783d603ac029498587160e3419f42118422014a38ec74f0e39260e0a282269303192c38a497f87560f0a4bec66d0cff1d2433f469f8e9e1a7a4bdc73f0d4125064a086ea92f315642fa497782a2063a34bc7490d2d25d618484d892e723f439d49718c5616e24b7c62d0b7125b620b840d11511a6634187230d3125ae12982570fa525a645188ad0c4a22a24b3c25b04ae1f9a4b2c25702a60642346c7230d1924ae49582dc92c7091c2da49618c02257e49f871092bb03cc061495b87f616d24acc29d0c09255e352875b0ce92556022834d0cbe1d2436d40f5846e08ec07a80a092a7169c1e484d692a311ac2fb494f8b9e17d24a6c91305c9252e25389498d921c5e38c8716928f096c4a2c40f0b6d250e253874d8e9a25063a787129257180c3acc92b0eb11ab632686ac927f1d6c3ac493d8baa16a239ec73f0e7924ee26084f0927303bc04f49378ebe1aa639f86a8926b05ac11b84f309ea131c0fb857e9267091c2db49318ebe24be39f86f4876f0edc2d4492d82120b8a495c75b0d8124a63a786768e5f1cbc2d04927808a008432e87470ca1249605e82729247024c0554921888217aa48fc14f0062074248ec6d70ccf011432386669237055426a491982120b7a0e6c1d1025a073248ac1091229245e48982de922b0b7c2f489138d8624463a7874c921f02143db490d848e16ca485c2590b651c7e3ad871e92131b04483c75b0d49241616f89038e7a240639f86c491ff0004022863d0e92197a320c0010c7f190431f46cb8c9a1b2a47ec74f0dd523ee22b88f988c60d6a47bc04700920b1a47ac001069a18fc39b86dc91e7179c324c74d0c921cec2d648f18b86179a322c0010c8e1912477c6a5046123b60a7822691d7048408b805291d320ac41b883105fa0efa473c09307b9239622e846d06b5025604a847905220f6c2cf823091c7140440f48e186160f4246fc50d0a02231246ec50d1039236e41d880511b309dc143820505b9) (ReplayFast.packedGroup 6 0x80413b8221050e0b743608907127e2af43cf85b10c3e25f63d485c91396181457080e508ee11d403e80bb12fa025a55dc5b10c56187c55d87ef106a20fc100810905260b8c36086c5120e24fc33c8505107228344158ab90b32273c3018471151a15a4576c31b09de2bae2d383ec957328bc1178231157220ca55dc221050e2b9436086c30d8a1b1c483893f11fa19e451789f315762b9c45688b9118623440848a5495cf0a1c11089f3145e17244e589eb045e180c30280890116023c0ab815900d21ff44ec880280d30e242e4820115c202dc21480d3017600b4341867f0cc61c1400d810500d20e6c2404abb850e2b9436089071576146c43f4ae593f21ffc571c10904120b8a55dc2870442272c517822f0112055c57187fd157622ba571c5c915ca16941f784710c0a1d9436589f915c52b962fc853d15ce169c5728533026e04e45718ae9840209dc57082dd016e1b0c069869f005a06fa573c3f113020c7a572c3b906b60dfc06980b715c22b8e28d87f495c3080413b82dd04d22b7e35886c2957709dc55d49f9840227e210dc22904352b7614e822113962b541174adb880221f256cc7c70f0e2b643d8433986360ce256cc221050e1f2456b862b0c3e1f043e5810904120b8c3608907145e27cc4e5822f0f7e1f14044815713b22b2a56bc5f70bf617442e9855d06b5295618d80b101560054044833d13220be44b7c3a90785086e3d587ad0f5e25bc3c38a5504361f1a56ac159149d2b4628d887a84371f24568821b0f652b0641382d11079086e12a821a85330a643ad4a558f8e08045668ac1082210043d887c10f7e042452a4ac184022b343d88221050e0b743608907145e1efc1ff87c11577042456042cb84421724134860508520b2a4b7cabb12dd2b4e316862b10992b4631687b2957f006c00b8907157d25be3e387b312de1f22567c6ab0dee0f7252cc67914b12aee3d78abb159b1eb413b87b095772b343d687b10f8e1e1c3d587c90402088414382dd0d82241c51789f30f7e1f142d8861f15761f2a566c7ab1597146c3db4ac989822b1e26b84d5158b0de41874ac195820a1c3f7882b0402007c1728ac3920202c2560c2df0d821b144838679015602c400b801f00362164436882b157f1d6c5274abd8c5616c2168c2550c5a086e2fb82ed05de173c0f582d1008e086a55dc9cb045e2ae6044815713b11d6e1108159045d1d3e2bb84ee8e9322ec28987e08e8f1f643ea88fe8e7f2184444877d11fd1cde0ff87358a7e2552399c6670e1d1cc625d861109651cb60d1868106b51cae2ef843e8e43130c2d44719857a176c138470b841e0854385470d8a8e1f8a385c2ad00a602f413747038866177c13a46bf83ee2ae2190c38d06410c761c6831c863f0e3418f4319870a0bcc18c46bd8d7e1af235cc6bf0d711a4635f86908d0b1afc342465b8d7e196a022c70d00891bf6386870a8d171cdc34546898e6e1a22337c7370cdd1b5639b86d48db71d2436d40018e92000235ac7490d69195e3a486568cbb1d1c32e46cd8e8e1c0a34ac6cd0d291a8e36686a28cd71cfc33546698e9e19a2358c74f0d61199638c86648def1c6437b40698e5a01a237dc72d0e5514ae3ad852a88571d6c215407f8eb601fa2d0c7350b4119ae39985a08cd31cc42d0452b8e4214aa215c6fb0855199637e842a80ff19ac03f40698cd201a2022c6650089197632e80448cc319840224ab98c1e14b42bf4935848624d2527c00f149d276e1c889da93e309f44f84927801a249a4ecc40113b1272e11089ca92cb00944b2415f8022057a0b0c01102c10c161788304890f0e1c2434481870e1202241c3870905008600680208633004c18c439d87060e72242c387090902660078098812f003c04b4aaf857a2aba1d2c38b07490e9e1c583a68afb0e442be449b871e126a2bfc3910afd12761c7849c89330e3c24c49e78196279a4eac38f13a92ade1fa8886956b123425a4ab3863613ba558c3ab01260f6a331c66300892abe2ed861c8c7b0c6c41940018c7a0002556c1a503952a9e2258aa68d671b3435946af8eb61aba4c3c077130d2aae2628136955316f4553c6490bc91cbe3ad872e954b068c13846818bba09c231fc1a5026d0b2e05d80010c7e1a02164c2cb009a0b22551c3a309652a8649f8738953f10c42168618953b123430e4a49949217a254dc5dd034e09c254cc47f08fa255254aca9500890c96252832507b12a5e2b484f6821b01140868a958cba1d1c3434a938b7a17a2548c157045d1c8e18d83f28cc71c8c3314a8f886210cc1394a8d906a20fc23b883294df0eac53785ac89b70be426d4a8b87560f02544c391071a13d2283c1ad04e9085e10b851d0a0e1f9210bc7d70a1221e2108c21704212a1e3788738950b17a4541c597077d2a061d583dc94ff05a42bd84f094fb13042774a7b8b7a29e632485e894ef022423883ee94eb050c0d181c894e7068c09b4473876211cc1ec4a718b7a1812368c7370da1194e39b865294df25cc1df4981899216a237ac4a70dc3260437a434d8dc20d32536ca2f12120b7a535c2590b6d29a631a85b494cf091c11c4a65815e24041724a638a7a17e24b7c25512dd29861f7833307e9297e52b89cd0bd1297613c88f094b7169c27b4a598e2a12aa52bc44b07812956143822105b6294e4848a2e94a3)) (q (ReplayFast.packedGroup 6 0x8842e48aff145e146c57b4aff8d521d7c3028471096a10445704af98c9617da52acabf14a92bde42585b10802210a52ac5f714aa192a55fc62d15a6187c42b8a558442172457b86a90ebe181430184770ad215bc42588510a361444421884f136b0c6c53e421b838a086c316861f1369086e0d881c50c5a086c42441c58bf6295412a82ef038a089a52ac5f70ba617ec165c55d0aaa0a0e423835a843718b4569861f10ae0a0c16582210b92086c42288410ee62bdc2e482210d4e1aac3548abf0d6219ec3af868304d21814070842915fd0b2e11085c9043621143b98101020e011434d8af70b921a9c35486b10ebe2744165860285070884316861f10ae172410d8ad3108a1dcc52a82830442172410d884510821dcc35b8abf15ef28bc4f989cb045e212c428808902ae2764570c51b10852afe35586a90e2e1d7c302860308f611d42b586630c860e6c22484aa94ab040408382830d6a197a10dc1590ae208bc49b860280d308a43c8862d05a21e6456b404b809620ec3d288d314aa20143e3828713f21b1433c86c1127e241c363889510ce086c03488d50c4222fc084828714322afc0584a55809608a4169826313351a664178ad6874f02ec34c819a8097012c41e83a7100e1e9c143822113f21b044838a2f116e1b1433c8a5508020ffc43e89eb118129563d385b1050e08844fc86c1120e28bc49f8a551182189446b85c913962b84302808b011e10a405d84810d0a1c3a52ac28713f21b0448386c50cf21b0c47e810915ee088451789f3119e22dc52a88aa89d70fcc1f8860d09d52b6620085b0874f22ac14382210f4e0e9c57c8a2f116e100456c4b0195860b8a57cc7a70d5619ec57c88c107fe104445b887d01262bf600f80ac95f31aac33d87a702122be40498a1895f319ec45b840115ed0e9e1d385b095ef283443e43a795ee06c414382210f4e0e9c51789f3116e233c57c88d70c4a2304084820905c61b0c36288fd0cf2283452a887c95f30a1c1108ae793e6233c51788b7139608bc044815713b22b6628d887c957317f4169897d893e18d21d3c2870f4e241c36083a711ae189457188c0874f1aa43af89070d821aac37b86a70d620a1c3d388990f061724301860515f21aa43af82870b92181430189070d821aac33d86a70d6208843d388990f06042423d847505c6081c0fe80450cc61a6c3418aff04d60b2e293819a8097012c16583a7105e1e3c56b862b0c3e20d441f81090526082417186c10d8a241c49f86790a0a283441c882b157216644e7860308e22a342b4840115d913ae2d384ee874f25f43cd879915ae2bdc104861f0f521724315879f0f321e5c3b38793050e08841148ad90d4e241c35486b111fa1b043af82e30c06181408581030ad215c42b7856b08e211dc23a84a30cce1e8c1a6879d06ba2bf41d380b7127209ac1f983ef15ce065427585a50aaa14ea1d3c35d01a600c41e38027074e0be417d83410f292bf630f87a90c0615bc3d1856915f713242784ad98412187c3d485c90c561e7c3cb8767050e08844f989cb045e1e8c044815702b22b643b287630d961bdc171810b0206199c36b8afd075611dc57d83d895fb02243ce89d915e7146c3ca4ad98c3e1ea4315879f0c0618142b4847108ee2b643ce497d92fa2bcc57bc5af13352bce30f862b050e08840d88af7145e2bcc443838f071a227c1f9808913952bde14386a70d56241c35486b10dee1b043af8af715fa2b8c4614afd850e1724301860515c62bf257fc0bb011602aa57ec3890b920a1c3be8af9841215c42b7856b05c603fc08280450cc6199c34d87090dae2be424083ab01260f7457dc51b06312be61108429033609aa57bcae311452bce30f8af30c9617e42ac8a4695e70a1c11089f3145e18ac2e489cb045e02240ab8af315c60884143822f02ae272c04489f3145e2bd645788bd13b2146c43a4af38d8224fc30186050ad211c457985f90b4616941f784f111652bce2aa855d0ab22b9c577c51111612ba61ca895495cf0fbc1dc835a95b30fbc55dc5a709e12ade28d887092fb17dc2fd85a50ba2174c325855d06b60a1c110838f07160e3425b82091116042417186c1120e272c5178089156d0b2e02587bb15b1086e14389f90d8224fc48386c70bee01a4325404b84360b2c1a7804b009e0d5401c875b818a034a165cabb05961fbc3c7875b052620fc32589be8eb708043ad862b0c3e20d441f810905c61b043628907127e19e42828a0d107220ac2008ab9151a273a3adc2010bee17ec2dd85cf0ba2174c325835b06e60dfc06980c501e612dc41a81090a360b8c41586c1080224fc546860485970884143875b0f161e4c3b389f90d82241c49f82cb0c56187c4be879e85970a1c4fc86c1127e1abc4838277044217dc2fd85bb0c9614f457089cb15d201f406f813b05951d6e55d828704422bbc315861f15ca1b0436286c7120e24fc33c8a2f0eb62b9c03487f50ffe27ae0848a0c8eb722e446184010212283443f4069850e1d6c1108a2f0b92272c4f586030c0a022c047806895df0a1c2fb85fb0b7617442e9864b15de241c35486c10ebe1814238835b06e612dc5724aef850e088451789cb13d608bc045808f02b22bbc3fe83ff0ffe04242008ae50fea2bc6362867914192bbe4fc86c10d8e24fc30180690c092aee55d878b0f1e) (ReplayFast.packedGroup 6 0x3940554adb875a10941e0442b875a110c23a842a8d9f197432f86cf00020ebc1e083c306ca0c1206dc0db01ba1812088ca9502210dc61c483870c010cf617a82f70e5d0a862e4847b05410a7e2e4829f038b15c430140f387860c0c000402d805a1f443ee87e90fce2b6c3e7833d038a2be43e7833d0f1217f407985fb0bee17442e98b390aba1f3413b868c81e704243f087ab0bf617dc2e885d316720dc41bf84bb096e034c1ff80f309392ce63ed835a838b1f443ee8adb0f9e0cf40e287d2867b1e24316862b0c3e1f4c3f087eb02121a3459c82770b5e1f345b287e30f122c9454b87df01120cf45b7c50f0fad2dae2b484f0867b0cf41d4899109f21f925b2c15516c31564505ca0b0bf12a5e4e5866b92ae286219ec5c9050e088419e87e5097e012c335875e867b0c6c03a82f907861ba4483893f0e5e08bc30184bd02ae2a5a03ac33d066e01d40134b3996d61a32592c09308ee2ce2346c5c9050e088416f86c1120e1abc49f89cb045e09a402586050c06022c04781e3085202ec0b0868d0d052b6e3ee890d048e1f44316862b0c3e1f4c3f087eb16c22d943eb82470b6e18b43e9862b0fc2187c3f58b610fbe143c3f18b67048e2c9456d4b6d848e2dae13b8b6993361f325b3c5030fc92d9636687de96c71f9427c87e296c3091c1d58b4308ee1d8c37b83db01122d6611d812b1641012e1468b28805b012c0168b5911a52bc60848af105bd2d665ac882293d7082408489eb05c92d7e20885b696bb09dc5908b5b8292201a5acc511164e2322168c28514cd00b602582d100592d5e2b7860096ab12a42c4860696a702240554b51875a110c1e042a185421812016c02d0bee174444b85d306b617ec2ab821a805b2084016885304822d3e113814d043500b6410802d0435013602680470439079e14282e2805b0b4c41d81e7005a20125a5c01501610dee2e885510bf100b63d28b4b0272082413b837b0d861a7c01685ed8a0a2332016c8970982135c26a83790a7a17b42a885a906b610ec04380d302de00b409b819503752d2e28d887b112e2d2c2fc85a30ba2174c269830906b52d2e104837b0d861a7c13b88970a7a17b42ab8551037e0d6c5a58b4d898a16a25a5c02d0876034c3e3437b84ee27e4172828d0212235431088be83cf225c0aa85590bf2168c2e885d309b20d6c1bd81cf03a2079c10e8047018a034c04342d180960b4440b88310f362434123862d0c56187c42488a3115a0424146820905c61b0449f8b4311421b3455b4b49801e0034056409d813a0fc25a3c315142715a42774a05852a0a5c330475991fa284a168c75900962814486880d038b07141684a05940a2d16486880a940b24345024b438b920a344d14b418a5a15f259fc1090f81281659f88190bf617dc2dd85d10ba6192c59e828d0aba0dc43f689f90d8224fc59b8605140a206a59fc5fb0bee17442e98b3d0aae207456c850f10212cf640a835a9677082408489eb05c51d66025875910161444593883696730eac50c8b3387b62bfe378867495a7141441c47598c5a012c3ac880d14aa1724569862d0a0a214204ec09d09360fb2569c24715a629543168aff10962ce459989a2967329545698477048e1d8c37b89d3163b02245914aff8c5a091c3668ae08eb32bfc3ac8b1c966f17244d14ae5898213523acc7590c3e2c9c572828d148d2b9630f862b15ca1b0449f8aef148e17244d18b358a2222ea599c285166305bc11b4b27829a2c823accb27048e146c36687589653172403447598c3e21e443f856f0b920a34301875915c927ae362867913d52c9e593851b16512cbe0448a1896532cac5944ae58c562b94596c24713352cae12386cc9653144443b4b27848e2b6c2db8b2587ce2c8e0b7823a9643091c1134b1f82aa089a58ec2090c3e18ac40d88250212172414682e30d821b1449f867900d2283440f8811163a268c40c4b1d8c3e2c5c58dc51110392c6627784f303ea15fa58bc31b098227d427781f50afe14b409584d4962b1804589c93107b12c462e4828d161f0b743ac806895ff1e341238aff0b652c361c984b695ff1e34123878f0c5a18ac30f87910f3e1ea42e4828d15fe1e7423b86050ec61bdc4e9808904762c1e095822695ff091c3668af295b71304560c16f09e51b3620085b680d315bc301404b809601a43d3883d11a62b0456d468781260eac35386ab11fa19ec37b83c1015a02ac55884250036037408884830d9a1a1a573c6610daa0c6256dca3310a92b06469885504aa088431388d7053a172431888c115ce1aa43af860508ee22dc28d8adb0b6d01a6025822900d2209c41d862d0d322b02034c04b00d2214c57f829d11aa192c31185f695ff2c1c57f8af89617174c2fb4aff8f4a2bfc45f85c9112e08842fb85fb0ba2174c1ad8373096e12ec2388ad10c0a0ff43af88b50d5228ba56bc89715ad2c2602286630d361a0c0cd80bb04d52c1e3d288530c5e22fc3118aff11a92c1623a847b12a92c0e00d810701612bfe11085c90a22231c57f87650d5a28bc4f9822f116a23340ab89f515a12bfe302860308ee15a42b788b5119a130457bc51b09de0c6c43d4a5b94b60fd210dc511118d01a6025821b00d101fe1d7808b00fd2afe1d783c08437086c14e8af914ab18b430f88568437086c11482d1157e2be452a884d157e))) (q (q (ReplayFast.packedGroup 6 0x20b436d8c8b151a10143c78109191a323c582857103fe31ec64486c6991f0424105801d160132361428293101605ac11e83e709e5322e41b84c10ee220b4645865f0216082c25487110e36241c49f86cb18fe0b8c279828505260c7440583e70479322e41b82950ae207fc303876119131bec2c9853d02a62b924a0c44905f61c044a083be990b32144aa83190b8a15ac58a491d90561004419840b1062105c3c78771105a320c4e9831901222472643c39710561004419840b1062105c3c7839507361dc4414882d0de224fc64189d30122321418c856f13be305414a8c778b8a31da642c6d70daa199c50285710c0d320e200840b106620c4640c3ab07b131fe0ab816b10160a4c4e7822e98fb05445724c7b852a07fc1714c79876a0f4263bc5c712a931d632f86b5050131ce3c780810f6131c626385a895d30e6c5744c6f812631b6517859f07b531ae0c180b098d30f6c2cb89a298cf242411a4c658b3e2b52631c20511da1fba630c94905c5315e62b890b0fa1317e20585b098af315c3d846eb8dd6286262bcc5718bb144441b46998d321fba62bcc570bee17ec2e98c3c98af20bc22e846d187a0d6c2e885f4988b20c45a2c40f0f1d23e647e86f289fb18ac47c84fd18ae20c227ec62b168a18ac2d88411105610543c78c0d1066024c27e883705fa18ac60685b1082220ac20a878f0b6620cc1d582590fa2007c60544fd8c56303427e88390b62104418e83bd158913f662e8411105618ac27e8c45106d317631585b90a0a316262bc40908c2315a62dc2e318830a4c6204c5984b21f4262bc5f7105e16942e985d107a20de41ad4c5584b61e3a47cc62b11f123a61d583bd11d123e641785f50bf6174c2e888f898a708241498a4d0db1314620485b4989f020c4184aff87b62bfc0554a31848628c2626c831189702143d84c4993e624241714c478c3e185a622c82f188a174c2e88c3d06b6118c2fd4c458bee17d422b8c3c9887118431585f69883091c4054c3f8c3e16d261ec82f187715442ab835a987313042794c3782060b7a60bc279182d30d637d86c69867244c2f34c31920e08ba617c25911d928fe3128a3e980b28bc6028ab0985b1b5436e4a778cf61c5c0558a77094d30ae0fa857c985316643014c27848a08ea612c1ad026d308e048808d11fd30861118000983f17942df85c106991bd637a8ab0983b25342f54c1b8126302a10ac2550429306633c8714982f09f44cd87ee982b11dc30049e98a8e27a25a3c6f1127e0f645a3860098270f1c5a882fb12a930463a88c0f8dda2fea606c3ff0b61302e1e18c098dd602b2342cb2d0ffd123e134807d04ce09a429180bb0d0a0d32013c3fd063612cc4f1833f091e009c3ad4ab58c4a0ffc55a4c07882224ca602c6f70d552b1626084f302562b9456284d698070ea452b496192c21292600c625141d2fce2258bf30bc92ffe1cd8107134d2ff62258bf497f70eac52b4bf9853a088459b8937145d2fde31385b2922b112c48a4b2984420a744f9893716512fd62e18279021208244a685e893d3170c13c820913d12fce3a886ed078d2fc62d6873b17df23f44bf4bc391122f0a5f6c875063622ba5f5c5c314f3112c53c402780d6009a5f4c73d0b592f9e0ef81ba97cb20dc4fa882a9543098c113421585da0bbc10a89a881cb2a8430240d981b2039425340d78516035c16f4be382aa136206bc0d704d10a6e110808f05352f8647e864d175d2f7e3b487b512a92ea62468ba897bb112c53d4bdb811e02aa5ecca510bc92f5e1008bd582120b925e9c4c917a305bc2784bcf803e0c125e6c22113e52f2e14e860297930a741354bc7899614ea5e2c78510d625525e1c77d10c225525e0c207177f041417246df8ad6180a228c6df08a1037e06f8268977b113c2a485e4977705341134bb987060e1c2524bb785ea0bc41df4bb582aa1fb25d9c3ad07812ec629e85e3142213625d7cb4916ee25525d6c7f70eda1fcc4aa4b9b911a218c3bf8954805b00b45d187d10fba1e243f48b9b0a1a1f8c5d5c5f70bf60dec2e985571671240e2d6890305b92ea61fe84b497371fa45cd87d30c4618bc3f085170a1a14042d687d70fc61f9439c86f1127e1fac2e48b170fbe268c23b89d3050a0a7404487cf048208e25cdc7e90a1a1f8c169876b0fb216ac5d485fd0b920a342d686370e721d1439d849f127e1b2c47e829f0c0a180c2c382e31736041437f4ba98fd6192c31087e1021217e42ac87cd040a09dc4c74ba7877216a25d2c5d316712e8e28c802c9743088414e822f145e055c4fa88b693ef27dc2d64ad5845e2b541184b9f820a19822e6c4c509b1172e2cb85cb0b9a0d941a64b9d920616b25cdc28b01fe0b8a14dc29b04612e6644d835a972f15a45594b9591060d6a5c9c5d10ba60a0a5c8c2a50546197a5c7c241044d2e3600d8105016126ae3cc89aa971705244ff835a97132b6c1e0845386ca114a2b6c0010c82197c2b686dc970f0a344fc433d867a08844074b858886129a5c1c00f001a02ba5c0c67b0e8616b25bfc36106be0f1a5bec383070e12a25bdc3650db51c061ca844909490d961e083650785114e321870108a51bfe56d865d0cc61bfc3848481075625fc1e0836508a52de656d848096ef0bd417883c296eb03fc14582de96e715642fc4b71840e04141714b6581fe) (ReplayFast.packedGroup 6 0x1b0436186c90de224fc47e89110e2e0984647882717ee09840f3883d0b6e101420a840f192620cc41a883108960eac6464c8f84c2058c40581e7107a323c41f829314e216dc649c405082a2a32647c1e7107a098460b8c4f9906079c41e8625106a23a462785ea91d3079c474883c991720d40f3883d080a103c546883108961292641c2610b65314e3c7825b18a5316647e83be98a71e3c6298a171065314e285883906460f4c18e8c530a1e20da629c4c10b6e13cc207812b158d24ae1498c530ade08244954a5992221bca370c6e10949058e0b1890c849f29640584163849e20d40b18c071055058e28d87d102c6325a5abc409126523a62a38c8b106d093e64788e90fa205ac41c824d049e20c428185b7081620aa3a6c53f0e992ae60ff873712aa1d362df85e6849f1d3424f83d3049e1e3c0f3883d0756112c52b86e90dde1bb449f86cb0e2a2ffc55c88270c4e20fc54685bd16ad2ae63a6824f0f1e08a40f3883d0ee220b462c810905be0b9425381ff190523a6127878f03ce20f4474883f0c4e209c1048c5902120b9436186c511fa19e405880ab003e022441585051072144441b84c114ce24cc305840b0b52300c41848e99572209c4748c93191d23a63a6847703ce20f42de86010eba23f45fd883111d2092464ec40b0b6d326e2b8856b12a92ae60f38ab8991f091c6474943928617a264cc93f14e1325e1268c8e992715bc0b78838991f093c3a68c4187a603d23a6c8330e9a209c1248c9310623104366882a988331040f3883d0e9a209c31888350c4e20fc2de8c8f106e09242db8503107213040b584f3192b0f9c11d4c9390661d34413824919230fec2db4c8f8a8e0bf45f94c8b83ce20f42a587ef0a7a323a607c8330b6e1004474c51b10551d363a688e910691d363a6883703ce20f462c824f0f1e24cc08481e7107a10041fd882b10620e5c22589eb134e1f4438988fd122217ac2f4853d0a96165c3f783bf02a2136a3a6c1e7107a3164127878f0a8e23a441a8109126610041fd882b10620e5c22589a70e9a17aa474c3ff1265093e12788e912c310542db48e983ce20f441a8c8b082e1014207882b106620c422583ab181e209c313883f151a16f41cb84a512c21c44389856f11fa20e447484c1168d303e0f3883d106a322c20788310896101441984171056316460787510bd614f42a3854b106e1fbc647c50310722b940a88c4094bf0eac2258a5e991b0c941df4c8b849e16da370c6e107b1313e2258c4e942701a43018a13107132260848c8784120b92642c25b1435316e62d8a70990711dc23c86ba98b724c41ef4c59848e305a62bc8fd14ad315613e82dc988b05bc11f4a0b861e155c1bb8a0a89a7131426b84d50aae0c3a0f3c1e709a60964620c51b0fa113f61f88c8307d9134e0f38c591056315c30f85050a2220e441b84d3162e28d4413820903ce13f441a8c410eca1b2c622810918a9311662b81e70c3e20fc51a8c5b104d310627e8a35104e315c30f883f03ce2a34620860689a7315c28288390a2220dc260882b03ce187c41f8a35104e13f441a8771105220b42b485710b0a13bc18a831b10662a34622855909a60be4185883107560f6437986f1125e23f4388875f077e12a438084430206042c6424c8381ee027a63fc58915d217143014c698d561aa437b875f18d131163f7820518aa042462d8949929212a261ec4c106a615445a2c30f09a5150632e8655005d0b461cb84a883cf315c30f883f146a209c27e88350b6e0b442a081e7052e11ec0818b450952164464386c105c52d16388871b127e1b2c303858705c5150662b85b709fa28d4413861f107e20d41ca8541151a101420083fb0f1e20ac41881090a1e140c28d8449106e20e43e884ab098231f438d8c8d0fde2506365820505c5150627e8835072a16dc51a88270a821c04254883102122d122a0cc570b6e28d4413861f107e1c44483893f0a8220c41fd840b10560c7428785030a3620dc41c87d1098231fc27945418e2623f4388893f18ae16dc27e8a35104e187c41f88350a8220cc1d583648a831004415850f0a06146c4a0883710721f442cb84c1191a1812168cc570b6e13f451a88270c3e20fc41a842308ea0b4462287110e26150447e883308020fec41588310a1e140c22183ad106e20e41df84c1187a0be42694c45895212940848443188915061d884750b8e1bc449f83db1346022414282930472202a168c475072e321c4158711082e102c3c7883102122e120f3c5b709fa28d44138c570c3e20fc41a85411056105c200840b0f1e20cc54688310212320c2b782d10b8a30543b287630d961bdc38b89d3156212a4044880b0b22079c11c42d182121dc4414882d1916274c5588089101632242548711127e0b444ef4c898ee220a44168c8715d21b0463d4c839056102c418840110660eac20b878f02121dc4414882d19121b7436a83191906322e37c86f10d961c4463d8ae9095132262e2856b182a2c543b2876306321b2c38b86d518f612a41cd86608a83315c2db84fd146a209c30f883f106a0e5c28785030a3620dc41c87d1098232242e2856b0a8231f43f782050b261c9449f8c1510661014646878f021230d263ec55918f930d61718c350b25150629e854115ca05443f74c89907220dc2608835072e0c8c41f87711052)) (q (ReplayFast.packedGroup 6 0x8da273c54b13b9057e25f871f12aa19842b9868b02be139a62ec5690b25314e26b82f912fd31362ea827298970de41894c3b900e187c4044c1f909208143fd4c11909218b44554c0f8c3e16ca601c5470f412f965c8865f08f618125d8c5c314bd2e9e1c8838f0c292cce4248ad3810a1eca54cc44b18221792546c817145302143d7493595d2162429543e781de02820c6c18d00e6064208fc16b192a13d205ac5b70b6605ac544823b046e02d41f384f50c1e24d205ac16b047616dc07a80b5028a047a4d3c7bb06b503962d6829301c9265644b8c3a931b16b439d891111fa112c52b8bd90b2e2ec453c49478baa177c5cc41ef83de07cc09b49298bb22e9a41bc37f145120ae2cc85e6823f092c4ca4115823e045239bc0271076146439b816b0fa11bd6013883b0dea20da20ec31b08391bd637a873b11fa009c41d882b123b14643e8482b804e20ec28088390982145c415815309ae279417c883112fe05944fa8832906f143441b4737804e20ec28b850d17c9045608a80528deb009c2d6883a817f02fc21f4027804e1f4412c8227004e05143e841638522058c22289468b0716fc2a285e682c717a42f585c102c512be1ff8c5288f3244447e844b131a295a1d8cc630df1079e10581638a921cda080c10108f22ccc057402782c6202c2c189a707a6009c41381e7107a09542db85b317ee18c454688350a3620ac1d8840b020e20c422586f48763058c4058583004e209c12a85b30c62269c5fb883f193e0a941518771105a198436a83b1106a16dc25781e7107a20ac2058831089624a21d8c1631016160c01388270a0a09542d98631134e2fdc41f8c9f054a0a8c41a83d3151a16dc04981e7107a1dc4414882d0d560ec437b801f0036247247fc15911fd0ec62de86ab0d5219ec37b87170ebe02bc1ed8c15020e0ec42b58c9b15d2113425249a7804e209c12a8c0e895f009c4138255181e009c4138255095e18c42d948e785fa302a257c1631016160c04983d30b3e1dc4414882d095e20fc54683db193e1be432680ad002e006c6108b90895f009c41383f184aa2fda19bc255044d009e6268771105a058c405802705220a3c25786670dae20a40f3883d0b06146c4158293107e300441a81090cbe0cdc1f8844b11ce24a6049823302b60c6454088f91515239e3b8882d02c6202c0138291051e12bc33381e7107a160c28d882b052620fc6008835106610042d888e7143202242588ad291cf1c3c33b867911fa1c54509863d96a2121a258c31b09d512be2c181630a3620ac4058027052620fc60088350212079c41e801b17fe1c6c32680af0a0a022404988391066100418d84eb15b10fc62c181630a3620ac4058027052620fc600883505220a3c0f3883d0ee220a441686ab0e2e2ffc084844b0d561c5c25586a71222199c1ca858b183d0cde2cf8c21002e24a452b4027989620c401383150a3620ac2c18163101608241f8883f180220d449683370d8210043788833095b0eac47343f1989620c401383150a3620ac2c181631016079c41e8771105220b41f8850510720c6c41985bd01262a0411a86f90de624bc0ac86cb12221d7c5b88bbd0c0629c42b58a9887e3079c41e85bd189620c4013851b1056160c3b88829105a1a9c48386a912221b043af8bbd16e2180c53880690ad615c441c8a990c790cde1048583125a1b0c47e8c4b1062079c41e8c03189620c42c181e7107a0424225892d0d861b2447e8a77151620ca013c583014a058c6508833191a058c4058337107e079c41e85bd194220cc28d882b0802009c1f683f108e2022430287650d5a08d40ad8839162e3172013c831066e20fc0f3883d0b7a05d465088330b06029428d882b080216c44d384710c0a1d8c38b8a13106a12b425784b10a0a20e401387b09427042465149a7994220cc2d381e7107a0cdc41f85bd02c6146c415840110160fcc0448a1319061d9441c86ad09e6055c11a4337994220cc2c1851b105610040f3883d180220d4084820905c61b0c36488fd0e2e32a4418844b134e328c1c98471066e0fb417c83a9077d32a60b18583014a1004653c3b509f9328e22584a69943146c4158583194220fc65189070d82300457188349947058c4058583012608d40ab815b194620e2652cc210cbd32860b1880b0b06024c0f3883d0b7a320c41c8ca1046a055c651c4f309823172650c1630b06079c41e85bd1016024c64188390d521d7c2648a129907056c6418068993f079c41e85bd0bfa058c405858301260f4c41a8a8d18db268c3b287630d5a1bdc6364c978212268c0578c938c9a1d92647c59f07b9257e302895f094d32361da83fb09f9322e00f86770161320e49b823498c719340564c538c4a16c2627c44712a923a661082328153006c05445838f1e160c642882a8b071e3c62987d1191a160c13088e917ee209a474c1e7107a23a41308c17189e160a4a3c44d157123a60f3883d04c2305c2c187530eaa1bec38b8c830c4a20d41cb88e918c6251c16c8c8a928f079c41e8947134e20c2645c3970646143c2c98503106e15a42db8839080a130418e84ee98c7318c16e458384c216dc647840f1062079c41e8415106a112c41f8c930b7a1ba4376893f0ea21c5430085e50b06322a647c4051066103c41883ab03ce20f420a8a57106932363c78c530fa2) (ReplayFast.packedGroup 6 0x68c0e38cf9010a0aa403c835d028613244d78cff1a0a084c2d583130fa61f543b587dd0f9e05240e481cf026e089c0fc853d18960dcc0ab896719de1e2402a807306721fac14980db046a024c68987de86731f8c2ed898107760ce45b743138a22050c67f89b30346071c67c877f109d084e0a18d0519fe26bc0a480811541050e03c89b30346071c67c870b0e5a29d44c383130286084c0e780bd1a1929d653a8b628e5b1c2c4d981a3038e33e413780bd04262d8a385c175062726cc0d181c71a0d05ce0f4817280f3068c0e38d01038e068c0a481c90e16068c4d9835b0996052409b872d038e07240f78b05017a084c55a85dd19f20214189884f19de01cc03c8d0f02e6089c68a898107760ce428788429a2b02041314d0f82de13e44284ab593660d6c29681c703462c1405e82130bba132c67c8085156a343c5b14d1386723442687cd0f0fc5344667a87d69a1f143c3eb8ab30776260255acab513660d6c0e381a3160a02f41098d0799f233ca677c1c9026e07a410e4ab58a221dfe6828cff135e132415480851366068c0e38cf910c61dfc452881d029207240e7813703f214f4625815703d2013410e805500ee01cc03c8ab519de232c64c872d06ba089c040826301b6341c11a40db8b7a1a9c48386a912221b043af85e505c6180c22380db1935341e3d0809311620ce46764ab5834605240e78c4b156a14644634ab58346176c138828504ea26bc4d989810102279c1dd8ab50672341a682c1a3099205bc0a4813694e7177429685a909ee0c6c1dd42a98346071c6828a72849309241544d059366068c0e38cf91a0a316c68587e9042602f41378275130e251c686c37d01a5342e28888c89a1307b42bf4d078f4221dc45d8b3b0fc50ce620083389a0b068c0e38d009a07132409b4d018292073a67fc1a3038e1c2c539c1490391071e4d98037038e1cb24d7c16514e5084e53a8213135d33f6463854711a533ee0c3813699f3052c15c81ce99ef08243f04cf599da143c3f142b98aa633d20e3c1a3136600dc018835b055a0b042658b050bba03c415c82cf03de07dc0e3853a98b715742aa835a862f1f843eb87df0fd21f3c3f2878908ee0c5c0498c5a99eb156c1ad4b6796ce1f5a679cb6319e3144428288c499df068c0f781c90e160b3a676c51119d7146c43b4ce9880a105c18e4ce78c3e173c672c5f506fa17da671c8050c4a2022670c7850c4a1df266fc29d045d337622d84691679336e2ac8cd98ba617e24d9c0c10bbe26ca66bc5a709a933562ea837b0bf2155c59e4cd397b21cea668cbbb103a260c28887ce95f3119c57c4189898a051c0c48136999f06b45824ccb8182034a155c44b078d02a608380a88357177415581ab04e12f8e261898a97b323f44888bd8960b177413a4a8d8bbe030413946818a661a024fec45d0bed057e149828d1016175441189fd0526057c23b8109094e1c4c47e87af1516021440b49fd88962a320afc293051a202c2ea88230bba177c59e85fd05a6168c24f8ccb13fa057c40e83090c6a2b644108a7b155209f429e8be30fd9057e149828d101617742ef8b3d0baa208c2fe8ccb13fa04241ae876f101e0a540af88210b5a2aa43a287430a86193438b84a709562c14664c0610161057e149828d1016175441185dd0bbe2cf44fe81090b761694200815f04fa1ebc3f68a770eaa068c0a485e50a7a292a0afc40105260a3440585d5104617742ef8b3d13fa04241ae88130ede203c14b82950bfa16ec2d285e912861d2c3ab875508e211d4365871707da12ac18a831b199213fc0af806717a927f6220844b13fa205a666c6630ce20262665c8b905262062664c8d10526207a64cc8cb0526207254ac91919321b02087ca95021d331e301856b0acd330647388c898ff0a1414386190bb620ea539c4c9028629ca612c0af12ae08d25b5c15716d51cae060872a97130e0c63f456796ee2e222b0c4cb18490d4e2ed85d70bb23302192c44b0b7a17a43a5893f182a1bc41d5847707b21d4437683bf0eaa1c5c19289a303ca274c0718389001e129c25280650cc21b542b78318843f15841a9856684330864024821e9573082c55c46cf96ee1b3a49ac3831269058e16a816298272edc60946ff870e1bfa5c4c387171115b61c4856c9417282c1884c9b8712326a574c38315d123fe00888fe98cb0bd46324c23801e308a582c387160908563138214978b22745e24bdf8f722f7a5d1c17517451d1e3b5874695ef146457b411f849a047a03fc22300fd2ab62a98aac998b09342db40b5849a02d2215c5c70855281e2608a0696bb09e45ae474f898e1d3a661c7f906b53306417835a997f225c1ad49478bba251a41dc02710752ab60a58aac994b02b45c68017194932f651785a18d5a168265dc1a704e932e62aa85f488bf2404055445588aa117c1ad4cb7913e0d6a49ac58f126932d636282e2996715542fd449b81f210d424d4cb1825a09d2657c477180932b603280630b2532ae0b58c3885530aa411b4ca98aa217d25a2c4c109de2c641a9852d16890636264816509e100a60c68028823f047c2db43998732042c2554ca188ee268c2cb83d8805300a40c846018b7a180264fc2ef05d60ad408a4c95877616a207bc0f70141320e22c843e950b23f44888a8492432444490471f810a1f0a0b3c1670586)))) (q (q (q (ReplayFast.packedGroup 6 0x1ca0a1c04f02851dfe027877e8423013c108482f809e316a15cc04f057120560278c9e88ab013c22a47f9809e33e2154c04f055104560278114842b013c10a47db809e2e2a3ddc04f14590d6e027835a8f33013c4c342c1809e0b023bbc04f13511d8e02788fa81d7013c07542ad809e0ab2029c04f00a51cb602788ea8c3711742aa8cb6897b176c4c0414787722652014c147005111ae4e68a5688d307c42bf4437886e16a21fcc3f911c1116e22c839187721caa1c6c5d119710e2e46988c107fe22da1abc5d50bf10d5646688b510f627d4463433f8ff62dcc45242e1919e276443e42cd894e0d84254426f88021c8a028c46b08b611a44d3404f80a2340430d889b009e222c31582e0809f1f6c1c68391009e224c0b284f4813f11dc634404f813e09bc42382cd0fb60e341c5850310de0d543cc8109009e220c205833f198a005440a8093052602bc64989de809f09bc42382cd013e140c43783550f32042423b804f13be1d943b186cb0e2e0b8c2c884a8809f0b341378847013e140c43783550f320d5c40a87db049a0f4c0278285014208e21abc47705262ac449889de86ab1f6c20b8984813f1f6c443809f069f098450b409f910e1f6c170834f049a16bc04f434f910e1b344378503112633fc287888e85c316cc12c87da84df186c1ab889a80a3186c44d87db04de225c1aa882f097a224c694805104ba28da028c61b069e251c16685fd11361f6c028804f059e09641708d150bf112f613788970fb609641378897097a140c50d886e897b09bc44b82cd097a211c2b7861b11361d0c38b87450d961ce449f86f110b61ddc3cc872d0c56222c08485b70a0621bc2008c9d110e220c63d8477182a277c4e984a90b8a171c0718ae88e5b09bc2d98896897b186c51b889a86ab09bc44b861b11360d5442383578c5a1f6c12e85b286ab09bc44b82cd0e7224fc483838d0722012c4498d2909ea205419cc15719bd0b3630d889b113e173c19c426f8e7201440278a75108e09bc166881506aa0b1c30d889b105e0d5c68e43d584ee0e3a1abc907050e088411781570462022449f838d0722012c2e488930c0a296c44383d50e5e12f427b4355859a186c44d834f128e17e42fb835516e634c21aac7db05c2095c3cc861b11360d3c4a388470e8a1b2c3fc820506aa227c310888b02120b8c1428d3486ab186c1a7894700a2013c2fe82cf04e204c454442e18fb60d5c1a788ed05c10b3630d889b0fb60d5c1a7824311da0b3441789470bf20b8611381530ac50b3642387db0486186c44d88ed0ff208143a286cb0e7224fc1328277059a0b8444f85cf174e18844d9426f94ea211c3a286cb0fb609bc41783550ff2081413b838f102a19ce1218982859b20bc4238051009e17f402582cd18c6224a1c7c28705b90d5653a826f105e211c39c893f120e186c44d87db06aa192c69b88ed0096090c44988151a1a088454843558fb629d4137882f1a5e220c22088470e7623f439c893f120e014402788ed048620541638a8b050e08844438231045e34d40448157113e296c025889284df1d143658d2f0c36226c42387db00a2013c1c7834f0722251c1aa87f911da09bc12185f113ce09cc30a82ce86ab0814396426f8c36226c1a789470bea1f6c1aa8051009e23b4137824308de279c31086728e5b186c44d834f128e345414282e30f76119c44581090e5934be30d889b08d61eea170c61b113634bc1704d378c36226c2e785d5113e0a344174d35871e0e4430e4d338216082c1724d2f850a0a3468ecd1d113d2a262808a89112534ae00289269a3704c41384c6394761f6a30dc61b108e29d651c87da8c3734bc69588151a66225c63185bd05a6186c69a87f9040a346c53a4c639a5e346c44785470bce1d5c3658d350ff208146978d2b18c6205269ac7db1a6630bc44b4d339a3634c6286888e9a5f346c1ab834f0bc2157c169827904fa20bc3fc87bb04df1f6c0a781a304de34b606481ce8b1b163416e4d1b9a361f6c4c9c2591325346e696889698c71b6416e8c63113d1f6e68d87da9a5b0e341c8850114fa224a695cd2b111e346c3ed8243132534ae69484f9112534a668d87db02d62a22693c5490bd5349610482dc9a47152c2f34a5b871a0e3c1c88a5a9a4314f40dc4d1f88ee274a4d9c9b3111534761c783910b9e187253aca75111d346e68d8cff0a0a224a53ac54706aa0d5c1a78b05113e318c31282dd11161b0c4888a750bd5346e288888e9a3324b436089070de231ba4e6c9cd0bc9027e1c6804f071e027a68bc0fd0059186e30d889e813f027c1f9461b80a2013c1c783910c362e9c2ed82c6952b0a4c54a4c63871e0d3c1c88c629a2b013c4f38272936704244d94d1395d613da687c15b046934361c683910b4613da66fc22119bd26ce3cc835506ae0d3c4d9426f80a2013c13a826f0bb60b3c683c24311d9261601289849a0b080c4aa4d018b5a225a67fc38d072229f2648c28505b9318e142828706a61872625c109120b24142d64b6f8486089a5b1c64913b92c1636c891313b92ad612a8bba94eb112c53a4aa18446022c1194a75910602144d349b38102269a396c0810f311c2e0498c628a9b18ac23385f686730e441c7889f0c3e1852189cc91193a0c72109c41107fe0c720e3c27d0896307203cc27d18aa244c2a640739366) (ReplayFast.packedGroup 6 0x129c2558abf08ee0e6c502866f013202aa5aac2e304162d521c8c45d072117be2f78ba296270f041d48a0b826a24f24dac0b3136a288c3c480b30f3e26d450584411abe26ae6d7837b1776053426282470f1a14143d18ae51aea2b242ab831b13560d6c3ce85a908ee0eac589843b02ae04c413a8d6c9b5f0a14149878d1b5b091c6d5cb07046d282e4da80b31416288c3c44d7185f635c2505c0b31416357e28887a0941702cc3cf814d0a0a1e8c6ba84c1062a135c17c83c714161ba458b86f11a3a1e724dac0b30f3e1d9c3c986370f4a16b439c8745127e1b2c6d589b50882112422185f70bf616ec4d58d9b0aba357c3c54dab850a0a343c785d5189a17d42fb8ce508661a041ad49b58f4a16b43a187170e7623f43a286cb0e7224fc3b387930ce22d441e083c70b2e0eac30180691b361e742b487a305fe0bec3d089b50f2936a62ab85f88c8b022c3224da78baa17da6cdc6031b361812682c5831a0936962238bc29b4715d436e4da1802e02c26cfc3ad075e02ea6cec5f719ca3672665c45d19953676547846e872b11241ca84aa8943326c6b88d6903fe128461a4b5598f60b8c6b8847b16a9366e23d8c9a9b33130c26a4d9788da15742fc45738ae605826cac5d51a01364e5c486029b23165c2e285669aff15646bf40b3816628726c7c6d3063126a626189a89b1b078c63b4d8b920a1f1a6c4c81f0a06204204bc44b15261d5438b81030ea21bb4149874b127e1d5c36589071ab619c404b859f14ad361e04087ac9b0b09f45ee4d83852616b439c893f120e356c3a187170e7623f43a286cb0ce2040c04bc22f012e08c2081c47b02052e2617184ab03b62e22338c10b05c6019c25540b39afa02ca04bcd810782165c04b86030ce2078c3314d8187120e1c3034d7f8c6e17ea6bec257130533e6104854716092e1e4268b870f8220d42ea8cf89adb35b401340c384e2030c13a4d5999860dec400499193220c6c6ac4d7b9aae2e1c41e4d79900e09e43f74d77844623fa6bac4c11aaa2c642a88ae4962713c42798569062a2c4c3034d7382b22b9a6b8cc9b18ee180a6b4c6070c0a171c64d409787560ebc04b40c381e2030a059cd690166096c2db4d6f8d9a2b2a6b6c5c919be24dc3024abb84b616d21f9c9cb19be02240ab83f307de2aec18f4d6b863a2b126b4c0810f56359e28c87c69acb144c3e14d63888234026b0c0470071357e085820305c5357649f890706361c8c6acc0891a6f08d411881570b32273c30184710ad2344a24dc7231322275424d4c6181021eba20cc061095502ce059840d077a020420c49df8412318416844199a6e35643d540b3810202cc3e044038982267a059c0810f6602043d58081016633a420b87b70a161f1456285150f8502ce04087c7010202cc149840307a6106419189df0f79100e04084030f7d356e00780110469100e2018d598a3a1eda059c0b30f5d29be100807893bf16b44ef8a6e86bf0d7c1df4217842e2334285887a9aaf080462a4cf99a0211b422e8cf89aab04ac2794cf999f20d6a6a1c0631a8534562b4815709e929be1e985ad0e721bc449f8d151a3a268c1c283190b8a171c53786d308921b6a17ec80105fa1fd26a9c821102e2f744114d5185260a344054d4f840a263a059ca1d023a02ca6a6c0cb04e9352e2fb85f50d0226ca58ec4c30a7502ce58e80b3126535261d483d89a8b08245884b1d963a34f268fc195026d2c7658e8c9e964710ec1dd4b1d9a8a091404080830f8a2c8c2d687390de22c7468f4b2381362c8a6a3c4771165126e24d82729a8b327c04085090f55350e03384a89a8301443de4b8588ea2e1269ac4771a69047612589828227044c08e49d393a62a1e54385ac94b329645404d3f81021eca69ec0810f8134ee04087bc93c302044f04d3981021f22609c5731825309e04087be8167091411380b30256309a69ac325089634d269bc7c7081e1ef269aca7105ae129a17ac2f305ea217c23b83d89a63003c00983de93bf1ce449f89de9a5f15642e64d299a3608fa68fc7bd1a3e1efa5f5c27917d530de14b8c369a3b11dc6404ae7870a2b9a68ac93f0de20bcc650885e9a1b003c0098a810ef529be3a187170e7224fc37884771346328453784a50b8a171c18c835f1859340631b85f699ff22dc5a1883c99f3154465cc6370be9040e08184a6993f02043e34c938baa17d2634c0851151318e3ef83250fb9123e36582dc81bf037c2474c5b848e29a2560c4c91581311e2eb85d906b50b0e2bd82c30c392e9e2ec84930c392e2e4d987c6933b05444ce4aeb8ab6154c65f4a89932a2b9253ac28f03fe0b7208ec11d00a5225e3d588970f99296e3ff855506b50fb62d3860d07d928b62e78c468c3717dc67285f50f96186c4044a258b9e188430a4a1787fa0c6c57584f2939b11742368b3c936711742368cbe9353154426c498784d606540e44985857a08fa4a8c5170a1a21da4a4c5d9061a135a1fbc3f718f20c36186835a91f705bc07a48eb8bb616a2235c44b08d52396325895091c3228c23387bc913f230c23387ca913717dc2aa845d1729225e22e85551671224e260815109ad223e4478a2511ad223e30f86251181222e456861f1155221e1028bd4910707744aa486f8212252416f485b8b9e2542423c31b0e9d0fe61da83f8809f013c4724073809e)) (q (ReplayFast.packedGroup 6 0x93c23dc1050dfd093e3be80b113ae1bfa0c9c0610ffe03bc41a828d00c21ffc07788351a0e1f843e088bf136a02cc2d687450d9617840c982e301fa2e8c22e846d06b617442aa8cb8832722fc2d68739127e172430287ff1a0e1f8439d88fd0e8a19343be85e1040e07f45b286fe81df01cc3e0406180c226d41278193050a0a4c14680270baa09c462680ef0b221ebc51180c10f9e335458d41938212064c013827705be1b1433c86b9048e11ec59046b9821209dc16f86c90e2e2e1436286790b921b0449f86030542360436188fd053e0e544c38ad70d1a07ae51187ce83272d6459282290baa042410282e30d861b1434f8679016202ac00a808916da0bc41cd8ad7003a015c22086b90bf214f461a81b90ade065413a80f1059e07cc0f58b8904b2064a5c4c7df0fae2a6c3f24b598212081417186c50cf202ac04484a115ae288c5ac87ce89430424362867901561b2438b8395170a2e0c360893f16fe288c2ea84410bf214f40448d8102122d6440787cf0a0a128459d881f0122204454d881896b3091c5ac4b7f8d921c5c084886296db042436286790156023c3648717072a2e14360893f1b021b0c47e871d0baa218c22085f90a7a2ddc2504b379b022b540de859917c9093e030824f050a0a4c14680270ca717541388591154a1fb22c8c12d164103be06589e70f5e03bc533424f80c226d41278653152e164256bc1091606081c33c8cb4952f1724084820b05c61b04362893f0cf22cdc025860508e202c40558b03003a022451187d70fca09bc3ef4591804e11042ea85f90a7a0424105839b05c630d436086c50d9215bc33c8717095211c423b859101622c0c00e8a230fca1f3c3ef87d708023572329c0b3136a018412784430892110432986838b921a0c36086c30d8a24fc47e86791b020a84301829f130f15ac5d746838212178448c82e318f607e41048ad714461724132802d0ed61f3c3d587cd0faa1f640668221152e023c0458d9b0cc61d9434181490d6602ec4c34ad794462db2329c441004e17542fc853d0212164433782e30d821b1449f8679170602ac32980891b02110c22481091676289c592808f0a0a1284432885f10b22a6e200849a944f1fb43a3c0730f5d19be01382090ca7288c20c4591848e2c84511841904120b8c362867908f702ac044812b047510663d580730f99093e084824f05f6275c56b867085f71b1436486790e2e106405842f184160e6c51382e2849f0424127876d0e3a2cb43b7424f849e009c084859105c617244af847b08ea0e1c33787110e361c4c49f864d11fa180c05883c703b61984329802185e2001c1048c9b05f60082337ca230212093c01385910bc21d1c08482e3123217244af8475070e08241ca87cf0faa2e2454b87650eba022c32688fd0cde28160588007078d1d1e084859105c624641048b6c8cdf0b8c2e4895f08f607fc10487468b231b2438b8862849f04243378a0515361644033805f049d2b5e60c80b095371db461782090ed5281623d810312be1c4c47e8a508b2319bc08485910e221c6c389893f0d96193447e8d81123202c41e38a5105e2001c4af860308ea28140ed8d71124d164608485910955281613285e103fa31d2431c4ab170a1b0436186c5127e23f433c81be8e3b003c006801118491a6610487ce8cdf042417185418d821b0c36286c9127e23f433c8717095633242558b85037f2e0c1e38a5116fe0bc46cd41bd98422b52030c1bf051a0a144da81091702018433786990892110414a8297051a0a1408485ad0e8a1d0c32686a30e2e2df438e82d50406080405880030a82175413885f9032a14f40de471d8b5a1d14351864d08820a3414281090e3a2c0c05880570d7215062a08d508e3b04242d687430e2e2df43a286a30c9a11242208295052e0a3414280b100061ae437a45418ce61f42001c0030a811ae62ea82710bf20654690466f936a06fc14682850cde1a6641d85d50f8e18dc6a5466f82122e042d687450e86193438b84ab199219ba030c1bf051a018422086370cdb17dc2ea869880c326d40848b81037e0a3414285e100c220ec4028a9b0baa2e2c6804061821216b43a18717094e11dc255873b11fa2afc3a2864d052e0a34149866f00c2019c057898f01320a0435a866c8cdf04242d687430e2e129c23b8b7d0e7623f455f87450c9a0a5c14984d1940a19bc43141bf837e13443e3458998621ba2268c1bf136a04242f085ad17021ce43a28743127e1b2c38b82e30b122e146c084490f6a2d520dfc9b50c6e13444338781071a2014102810905c61b0436186c50d9224fc34f86790e2e2e141ca86b9088217dc6d385fb0b7620ec29e8d9b04ee06fa35cc1090d921c5c1ca8b850d8623f4360893f09560e6c5288d9a871b2b5c1c689b289a318dc08485ad17021ce43a2873b0e8624fc365871d0e2e0b8c5c286b9088211242fd82050a7a36045aa82f70fe635fc26846b9821216b43a286cb05c617842c4c20506bf16b43a18717021212ac39d88fd0e8a1b2c1718739127e3604482835f0b12180a1afcbb70b2e0d7c35c4863813228620dfc1bf00ae02c2268c2f109a2218a6d9c9d7016136c62cb83649713040c5c486030d7317242e285c705021ae41a644c3898626ca5c0c78117022e0a6b6c297052604242d687450e861c5c39d88fd0c9a) (ReplayFast.packedGroup 6 0x1b1449f867919fe02c408f801f10f906fe2fe82d3077a018403380b30f4e02e4084889910d21e0c0df844308921f245838ad70552201c100892d08be081c044823b104506fe2fe82d3077a018403380b30f4e02e408481bf0e361b2c1718201038b2d6c11341bf8bfa0b4c1de806106be019c05987a7017204245c284ab094e11dc45b811f10fa07144038201037e24b20e2cb1f11921d6464540b9850a0a4c6d58822801f003c666409784fa305c4c1841880cf17f416983bd06be02cc04b82850526019c537878d013309646d540678bfa0b4c1de835f0b56025c146883b052e0a4c22585bd00c2042405c8099142612ac23b81db00ce0e644cd81c50ffa047c3fa41db942611dc225810916fa0a5c14985bd03b609f42f487570ea219343768b83157e13420edca1308ee0424225899b0ffa1b3451087f4823f10045344099889616f4388871b0e2624fc32688fd12220dc45db8abf1526179413e8227029a2d445458a19078e218c04c83670a86191a05cc2930896096412387cf023e1c4438d87130c9a23f44888abf16060a4c22585bd0bca204c407876f052e0a54146865f0cfe02e42158bbd0e69047e14982470212112c50984ab08ee047c40c41c584fa17a44898bd4823f0a4c2fe82d3072e18d465a4097889616f42fe82d3077a0d7c059871d0ece29bc3cb8259038a0c942f4879d0e961d5c3a887550d9a24fc36586ed0e2e025c3ca86030ce20b7461b878d0ad2076c08f8c130f451c7622585bd0bfa0b4c1de835f0b5624545c3827910761c744c18cc9883232e656b8b7f15c5218e3e1807310011c762fe82d3077a0d7c2d585bd122a09e441d8b8704b2106408485fd05a60ef4030835f04b232e438e844b10c61c4c63a88fd176d218e22588629973091c3e78635021216f4225895f08ee206459d8cb595b2204259bc35f00c2091c53787e9104632bc45b8b3716762b6443e486382120824178886305c532be23b8caf156224c649889ce98eb0424388871b120e24fc365864d125a36840fe4b3780c218d258dc29b126e0a82103c6c10d8a2c6c33c8da083fb081c0fe8b36963724fc4838ad5166e166411186030c82368a0dfc6c50cf21b0c47e86c1127e042456b81be94df0d7c05987891b5e29ba0e2c1c50f0d29be030835f01661e9c5748a6e838b09f40e28c1694df089c0a4814d0f1629bc3d04ae9848e02cc3c687a70f0e025c13e82790f1626d60398026930f2c6c402435f816601844c3835f050a0a4c4da8c2515d2112c13e8a930eae1b2c4434ae991a6208c2d687450c9a090c5978238936b0a3414989b502122e0463a8ae9100a341c4104c75851a201c41e80730f9126d64da878a86bf0d7c6128109170e234c4a0c5ad12821d12612c7a71b0a1e921afcc2502122e041af85bd0896245461ec279020630c62d68be4963701cc3e3410392be11d439c87450e761d0c49f86cb11fa1c5c5db810286bf04245c088691132234c1af85ad0892110c39c874516361d0a612c7a718331e943c58beb136b1e3c0398786930f02cc03089b5130e306461287e91b0a1f9a612c10904022f74225827d129a2a4a60cc28d183210643e84c1982122e041468bdd15d22f963e3880500e620ea574c44b0b7a042414a82970b5a2a9c39d874311fa1c5c5db8b85095614fc5744bdd8a32234a4c3c28d0f4e261c3d24add838a1e1a4dac0b300c22b744da4b878b7a09f448a4b3584f220ea56ec10917022b743f487e70faa1f642de844b0b5a2a9c4af87390e8a1d0c2a48475163724fc365871716a92b760848b810a32082443388d3125a16f422586c10d86257c178893f122211d45de8d9a936b1e9c3d28beb130f2f7437ec7870f1e09f40e2c0730f15040e0818d9283271bf434740618326018434a8a2303891a561428293051a206c2c4c0270baa0c062c88270838b01840c989b50166261c58d881b0fc208043e0877d10c222242f081c501fa041407f8589106a00b42e4827713f20884220845d08da1b04361835b120e1abc49f88fd0a3e0a6456e82690c0a0f1c333842906020d322c4c7e10402206c3e081c5020a03fc2f08505117a2cd40ac85710b121d943568695046a029c0c245898c06181c2cc85891b212cd63f0877d1112197c59a85d510361f843be8861111235d42608315127a2d645c388af01262c9454080170df21ab40de4b87962e0ee461e835a96b311b46d44b2581262bd61d88a80838b218444482e30d821b14483893f0cf21a4c57a801b002e2b54592859903892bd605781850112024c0ab815b15e92c96360893f120e1df4430888915aa06f44e7865f149e11fc68788af0a3622f443a8bed080234da58dcb21029a22ec28887e088bf117c17149878fc21ffc28288bd08062cd235cc7330901064e03088bf136a16b439d88fd0e7224fc483877d10c222242f081930d72206c14980e581ca041407f8575930e180c30286ff03c615d4117859f0acd261e2cc85971b2208bc1b28d8d0c0d039640d82930b5a1cec47e87450c9a1b2c3be88611112178417181fb040602c4055808f149e1bfc00380e50b2e0f0a35cc673117e16b43a286cb0fc22e1c3a444538b2e17142e3845314a1064e03088bf136a16b439d88fd0e8a19343658739127e241c3be85e10ffe064c40d8293049f03bc41a85c90536337c301860503c6))) (q (q (ReplayFast.packedGroup 6 0x1f2057c5fd05a60ef4002800b00c223042de8103004e09e40bc80af1af505ee110817a82f300143ff85fd05a60ef403088c10206009c13c80b30f3e002c2de88610efa22240a48b21103601f6110807d1526179c227844702f21b0448386af02f7037c4e5417984f205d467b82dc80fb088413c85bd0e961d5c48386af127e1b2c4e58299053627441348a710c062f0403e81778a4e10a4584410385a617f4002800b077a018446085bd003a355c13e80af8d86019e4888d22804305344e0401d800a1f04007c0730ffd002e00785fd05a6001414688350526206c14b8295050a02cc3cf8dad117e16b43a2873b0d96193447e8911003a1ffc005813b0baa34042208b8d157e1cfa00ec005051a03bc41a400f800a0a4c40d8285001e36b445f400f800a17f416983bd00c20a3441a80b30f3e16b43e087450e761b2c48880730017230414b829513761ffc53d8bc10b06113c6d24005815e00740058109170200142d687390e7624fc47e8d8116ee040a002c5fd05a6019c00780af003a002c010817702122e0443388950fce1f1c4c18243104205e4402817b0d821b140c1893f0cf2110c22480ab0162022c00286410dba06d62e286de830704242a0417b821224640da82e282f318dc1c6417782122e04434889911a616b4081c1090e861c5c5c287450d961ce449f810308922d52081c73b11fa29440814021815e0074005810917022b5c65c84430892008457186c10d8a24fc39e85ad10ce20ec2e48d9a8043019c057801d00160b4c2fe800f004232e42208d948043042446985ad0e8a1b2c3268c6b1259002e16985fd016602bc00e87a5001e1e9c00587890b5a1d0c38b873b11fa1d143658739127e1e5c3c9876713062d44121878d004211042248d950f1e172430284a316a900862d6873b11fa0f042cf8d8280170b4c2fe80b3003a003c3c3800b00421e3a005c2d30bfa02cc033800f0f4e007405787a50f0e16b43a187170e7623f43a286cb0e7224fc2e482a113f21814301878b001611042518d0105c617442e981f9105e1f6a005cb510f2e1e4c3b381390ce20f1c1e082f900160ebc69780010c821e8432f82ff1b4500863d385d51a02032c283804e803b05dc0ed825902f6007401382470f9e2c6c2e487d90faa1dac00787e9021202bc03382d30bfa02cc1de868d004209dc329401d83b605ec057824704b205dc3e78caf001e1fa408485fd0baa1064102845f05c602243628b6d0cf20bec1cd80b1088200742fc8b890a7a15bc61a402182120bc45bf8c7b0cba1944171895f08ea05e4388871b0e2624fc32688fd0c0602c401083c682f304241788b7f18f628841ca8b550eca193469580b082ef05ec0ed8177004e17240848247015e019c0c18ae30d821b14483867919be05e4058418395ae1dbc4078209125a1b045bf893f088611246cd417782ee05ec057806715ae060c5b68265123224b40da866e830705ec0ed80af15ae05dc12382590bfa128434c892c82ef05ec0ed8247015e003c033878310d222644118543004e042463a8b8515ae07f42248207125a060c0bb80b112ae337a2a1c00f03b605ec057824710460424434878318ea2e1444c806715ae07f422487c9040e01cc48c892d036a201a0fecad70212150c5bf80b1125a19d433b8907127e23f40fe800b078d05ee16985fd0166076c123878d04b21e2400780af00ce1e1c34180270f4e082409c83bd02f60b8c4fc80fd0f162e8c367c0d108ba013c41781a5039d05ee360890702f6337a341c2d30bfa02cc0ed82590f12003c3d387870a0a1e8c0338139077a0aa43c5813d0f422b942a8804f1355194e2208a970886112434140b98cf22862057c00f00ce17f416980b3051a02e4057878f107635443b882430d9e1f42057c2d30bfa019c00780af01720a4c142865302122e0438e87350baa29bc121881314d22082537c5d502122e042fe82d30fce1f64534cd631ad91d660608b388e6b208c12187e88e3b17f4033800f050a02bc329810917021c743678c4d0baa0b4c3e380cb1a011b3e08485ad0d9e1d0c38b8b7c8e3b04245c0889911a61b3e08485ad0e8a19346d0873b11fa0a5c14a828d141a2c0c058865f03061ad44c786cf027a0a02329c2d301661e9c3d285d50b5a09c439d88fd1ac62c4a268c5ad0e8a0c963268a18815f0a4c14685fd004e02e412c824710461f3c3d78285189a0304065865319aa04f464c400f889616f403381db09a204241928b81001e24545c38c3c801f019c0ed84d1064a02bc13e8293051a003c32387d104863542323c4190486289a007c28d18620a5c14a8293089616f439c87450e761d0c49f864d11fa1c5c69a8b0314322afc1b8800e815f0a5c14a8293064a112c2f083bd14f6354c44a8243015e1f9a192c44b0b7a09641238325122a2e1c13c8cc9004d0c961498295052e354440987cf015e09f451340af8212112c1928a930eae1d44365864d0dda2f045ea8abf0306003c05744d18bc217f416980b309a2076c2f082d30bfa2ba22a1cad703062dfc49644d1984a3062215c27d06bf09e45f241db80ce02e609c822680cf17f416983bd00c20d7c03380b904b2091c59b8293104502e62fe82d3077a018403380b9037f260c3f440b98bfa0b4c05983bd00c20d7c03387a7037e071401380b9021217f416989f90d82) (ReplayFast.packedGroup 6 0xe2c3e143f3959a19c435c85f707e617d235cc5d10ba6269a338c4630aba17ea322c2851aa2175462682710bee17d467284330a662cf2109c2130b610fce2aa83f28a8717d42fb8ce50aa20fce22b89a6878b30346b5438b88ce369a19cc9371395050e1d58c1a81b71f140a1880280f303fc5cf401d81b600743f480790b56001424f85fd077a0f1419c88230a86232433886c1120e1bc449f86b90c8a009c2e482211742180c3028a2f1ad615a4238838b07e51ae626088230fd2355428d831510fa2c5c25688b68ce317f4464866f014a1fa410482e301fa1f243388d7b005a201c22c846502aa2e642a98ae48ce30894322c7c9119213043f48ae509ae0de44a38ac90efe16a458b856506b20eea2a1c01d0a221fa2251c073100d0ce61de8338878b17f41de829310460ce6123866f16be33b206dc01d0f4e34e400ec079003a036c19c827d09450ce600283c509ba17f41de85430cde091c3e783390a7a152c57281550f990ce626085bd0bce2c143a58205120e24fc3018569083213c419c80268a871f643b585bd0e1a179c3a58757120e24fc365860305ba0b7c2b88205041603fc5b48045048e1a3c3e78419004e058466f43c58bfa0ef414987cf048e19bc5af8d1081b716f403c820901b60e0c1c483710eba1d8428889110df62234127859309821fdc29e891a81b7007403c80050bfa0ef4322854304fa09e401386710dbe19bc06d853d044a2b9206dc3bd0bfa001426085bd0412127c28d873f05c603f407f810501b6055457284d70ab6154c17c830f1632104458b832d078a179422084b308e229c43ae88fd12fe1c721e2c5bd0e961d4449f86ed0c0629c41e2897f0ae21dec35c40db820a03fc28d82090b7a17f43f687f30eda1fd458b87fd0126224433a874b177a036c38d8a2f02b23292448c7ed0fea2c5c3fe80930eda137448386f10e3635cc540473f898216f42fe83bd0d821b0c483893f11fa180c2b484f102ae1c6c0aa8ae509ae156c17c897f061e2c5c38ec0730f7d1c6e3f687f5046a2c5c04987fc8dbf144443146718c8a19c234ccb2d100119c62a18279004e09f4002824716be146c3db80730fe9191600e8079051a0a4c013867104fa1914513468380e61fb2338c2930a22191440e86710a7a152c5da8ae48ce30a4c002849f0a222074260876f052e0a5410485bd0bfa179c3a587570ea21d4c36586ed0df62f0433386e70a36204458b881907562d1c2ff859306ca0e72337c5b716be084e1098b448c8b0a141238b30803b007414cc2990f1103762de874b0eae24fc365860314e20b7416f857101ba082c0874299800a16ac12d8298803b0074322854304fa194e04087ad0ca3096c4cd46458a8609f413c878b136a1e1a2a1c2090b7a0b7436086c3127e244430184e78b022772224cc610f190076149817b003a1e320bdc247050a36aa03cc44900f205ec27387e48a830e742c944e78fb21f543b585bd04b6091c3c487cf052601a43b2875d0d96244412784a1094709e420c8026894316f45de82930db229d416f85e90e9a082c07f8c4e88eb111c1d68a4882f701e41238505103e1f140bd827d04f2200c0a1802682f70a4c4328891041216f436c8b050d821b0c2a4854b120e1abc48888030bd2111c23a817b004d11d60a187c480f301e4224c7e9075f14144674079875e16f403c87cf0fca0a4c034875d1222093c5b44079875e141440f807908872eec46244258a962c1203cc7c50526082403c8cf91006050c60b43af875e1f940028c070a061f5a1d7c505119e08241cacb21029a052409588c5100608dc142807885ff082458742fb993e1e92150c50311990a664b087e6849f09f42734207889e1b6a0fec16b198a0ffc07a41e7888e17a2059c0b311a503963c787a701671754030c12d04e100761498c60801705140a487cc800b001416985fd01661e7c00e81e7077a07f446080610272002c3f08207117e16b439d88fd0e7224fc48388610efa2224113824301ca206a103c259044d07f60f3801d000a002c3f085fd05a602cc3cf88610efa222413e8a23117e16b453d87450e76113c22386cb1222315416f81fb01fe34120f3c00500161f84149867310350076002800b0fc217f416980b30f3e1df43ff81fd117e16b439c87450e76241c49f86cb0c9a23f4103801d1a0e093c40d401d800a17f4169800b0fc21ffc0fe88bf01661e7c2d6873b1222081c3a286cb10c21df444485bd003a20d413c8b7514f6179c16e844703cd081e1498d07103507f6002800b02f3288c3f04103820a197a057c0cb199d002e002800b00fb146445f400b800a02bc03e813d117604ec2fe81391642206c00581031182141445e8ae5098215442ab835b02f2009c2e481db93f21b040c1c907127e337c5b5860282f3174c49e89db087613c409882748207080400582d30bfa02cc002879f10c21df4444827d18aa2c1436086c30a7a15142a78907127e24445728a71152622f42128d0f0c8a0d3203ec103000a01f446087ff0bfa0b4c1de80af02722c8440d800b01661e7c0ba802704421f0467b8505117a1b3c5d180fd05c61b0436289070cf2272c66f8a2f141a02240ab88af13b221d2081c00500fa1ffc15480050f8101f616985fd016600143cf800b0f8216f43ff80af02722c8440d88610efa2224039802704f2)) (q (ReplayFast.packedGroup 6 0x19cc3f34589850a0a342c4410b8a32042a030c2851aa21754030822682170074059810b014a05d4169856784c62d3a0b8c14d1511042e28c8665000a007405982090016178405283bd0bda042c41d85c90ace1f1c2338ba301fa1cb417181710d821b1449f86790c0a180c23885690d2a283443d469586360ff4689456790761724002849f0166082400585e1014a0ef445a83ab0f8e119c5d180fd05c61b04361893f0c0a180c2b588fd0acd042e2f6801d000a002c2fe85d502161f1c23385f913b605bc39f410b801617542f6801d000a17f43e384670bf2261c4ed810b09822f42085c1b10baa17e41de851b10f613240b7810b127a158c1a883ba8bdb00742f64665851a1a543328285000a007400585fd0e6e14642ea82710f8e119c2fc89db02621cfe28d887b0636132427b47378cca002c14280b3014a31341f38c448ccb0a3433286958a3220ea332c285000a0074678851900161f1c2ea8467151a2d641bd8cbe816702cc362873d0b5a246a059c9470d2a020400580b3128e199400e86950e6e1e943c4878b0a0214343d18c7d0f411cde10282dd04ee02043c746958f0e1a366be87aa8ccb1a3404086648d1b251c3d58d7d0ccb002c3c3800508ce251c3c485fd003a0bec2ea85f913b6140428685170f461e843ca84c102a62acc26b879d05f22fc21d6c3ad0cc9123e3f38d7d0f49114e104848e85e307ec346410b898e114a006c10b05e1000e00680028d1b09f4682445386b229ca20bc5bd08a5040634a88c2812302440804057882e29aa001c05700050df61be88968027004c573464788ba336a10bc175042d17fe1918cf48aeb1e94224c5190f11047624484b281670a4c059844881cb35f43e740b38166002c142828d023a0392059c28d18e602cc142800b049e0012273cd5916b220021afc7c316e61eb2127c5d50a3214343d587e308ce09cc5ac837b0eb1091639b8838831714643b540e584861784072822681670a4c146800b003a1e9441d8821050a178412280b3044d05de3028b6509cd002e00e800b11a605dc44c88690f060d7c127818b0476208a250cc21046108ee2d687450d960a543268005093e08ec07f8bda847716b439d88fd0e7224fc483857483170d7c0058177049e007446985ad0e8a193405282430942233c0b5823b0112062c620801d11a616b43a286cb05c603fc14a873b11fa1ce449f88690f0600142ff86051b6235a22ffc8b7119e11c450b85718a2e21f20c5c1f9040a201c0a7818b002a02b2250c00b003a1404469424f82ea0a4c39a898282ef1dfc005c5bd0016093c0bb85ad0e721d1439d893f0d96193447e891106e229c43018bbd0ad615c414a829796ca2b6c5d74295820a082c17141778016093c2c6835f02ea00744338781112a20140a78295107609e45b788210d1a03fc08281770d821d2c2504177844216f448386af127e272c13489d114e2180c14f808b02ed0a56127858d003a261a127c35f051a17fc2d6873b1222093c14a8d511a0e1fba14ac35f001617fc2d6873b1222093c1498295144e05d41218096852b16f42d6873b12222ef41278739127e0dc414b8295052605d453d84470e7e191c476473f8b5a1cec488874d0eda1fcc5d68ab901bb04144c7400b86be002c06e873f0b1b09f42c6473f84ae020447687ac8b1b08144f6824e81bb001424f800b0b7a1d9c3cb873f0f1e09e406e858d0bcd1cfe1af801d05f6140428685170f461e843ca84c102a62b9426b830902ca26bc2b0856480170d7c14682930bfe16b439d8911049e1124639817515ba092c00582268bff0a4c00e8673104116362c686c1127e1604301435f803a0d7c5ee87e889cf180c30285710dfd0d7e2de801d12ae0d7c3b587d50fce16b439c87450e7624fc36588fd1222093c5de84190fa20a3413c860515b61cfa1afc9570ec6224428c85bd04120074002849f0bfe0d7c36086c3127e2444301824f17ca09e4273435f9aae0d7c16e45ff919a13042de87c7112a1e041048285051a0a5414b883b17ca09f4127854b151a1d2c3ab87530d961bec5e086670dce17fc1ae8cbf0d02053426a45ff8a361e04433839d0b2615a42ff8c9b15ee0eb45a388b492af26b44a3c519123524de06d8838923700743d2801d193d224628c8890918b11045864891803a086a3bfcd390f4d1d8e00e85050a021f9a3aec4dd19e51cfe16f860301fe041464d43398672012a38ecbef0eb919c61ff8a6a8ab30ffc2db429991da1ff2126c8ed0fd907f612681fc84271044662410381fe040a00eca2305321c7400e8005077a18ac507862b0ce2009c2fe871b042615643f246718baa2eac2fa8ce508ae154459c4559962208142ac87cc85331c74002801d0c561cfc013829904ee1eac3e684670a9a19c46598ba48533001400e862b0e3a1cfc0138299077a1dfc3b187cf014a17843d5868d08ce345a3bfc4111a211cfe2ea838b0efe17d42fb8ce508ae1cfa14cc71d05311dfe2ea8c930ce215542fb845716711c7600e80050c56283c38e4763848e25c239fc5630a66030a38ec005003a33b4386c3bd0e1a1c6e31585590a86009c566827708ce15341bd85fb0ba6155c661470d877a17f431582130a86009c38684670a9a0dec2fd85d30aae0d6a2acc55902aa19c43b1830f09b1150e2ea838b0a851c366a287c48d73) (q (ReplayFast.packedGroup 6 0x21cc43a84770e7e082468c881088d3258418e85fd1aea11a24b0c62b18861c342fb8ce50bea115c2a88b9492a71bc46a44947810a007c59f8209160112fe25f808519da1eaa48dc50b0f891d8e00e88a287ef00743ee83f71141191600e88708b1311dc68c4539810a2cfa234cb670ec614140848d4713bd0fde451810908ee277a04ec3b507f6175449e84c1063e027423083f680c3042c17f828d107602942348293050a17f42c48c4d0a72018449c862b0b5e275400e83ef076a205a29cc2930b121912234c31d0baa0a4c14285fd0b1209c40988d8909e613d429c846891230fd449c843e90cb001445445458a9e15141a642ff85fe207e002876191521cde04287c68e43007445542ff85fe1bf600e83cb91b622aa17fc6fd13260bfa18bc47718d90bfe1e582ff062d076e146881b0fc2076c3ff43178bfa0b4c18b409d876a0c7c04e85df16990c5e31a85b085ff0f2c17f86fd02160fec18b883b0eb209e414687250212246436086c5127e19e45a18a0d10e50c5e1fd831d0e421cdc0528761062e1c842de889107f61c8a3b1c8750a1622f23b0c3fb063a0a4c3e788110a16207c39bc4c109de3554572895309ae14b42d485df06191c861fd866f814a1cfa2b7c409194d0fde1da89e30e420fda20bc5030a0a1f5a1e5c2ff0ec60f2a1e7c093082d0f2e17f83cb107619bc3ac82790412146c11d881087970bfc37e866f079e09f41e580db0a0a10621e5c40909820f2c212c0850f59105e48386f110c90f3e204856f09820f2c1e787cd0f9e081421243cf881213041e582090e6e08ec3f643cb82aa135c1e583cf082e16a239bc7610b1915be2de87370fca1f3c2b782930c061d9436586d9040a106239bc5050a3621e2337cb5705ff1bf44c982ff0dfa042c337883b051a09e400e887111462bc43ee466f8cde007443888a30fba007c0848957048e2c7c3fd8ac31aad19be1428293003a21c445187dd102e007c1238a6702122c7c04487fb04fa0804532439584fa1fb217fc6fd02160e5441d828d04f219bc17f801d0fba251c40b42ff803a0bfc3ee4395872a19be2fe801d10e209643378736872b0e5448d895712bf00743ee4957803a205c4a3827d0b421fea4a3c2090475246e00287dd000a0bfc123827d163e1fea17fc5bd0bfa091c17f866f114d0e561498395003a205a1cac0a5072a07f400e88710e6f140c4534395872a00143ee43958bfa0824123866f0a0a0e5237ec7370dfa236e04287c88e6f1cdc38f86fc90cb323c51747378e6e09e441d8865112f09f404b82590831219643286fc912302143d787b70f82007c38e48658a2a243a39fc247164204ac07a47378dfa1cfc39b83fb14d61d6239bc7370e7e1bf4085886514461f843ef87cf08ee2a52432c7590ec710245354761852628a239bc73f0dfa13e439b80b50eb302143d5473f8dfa146c4874737810a1f12392c0850f811c8e04287be8e3b0a4c0498c968dfb0074438850f11491bde04989070d2a345411a45ff9062168603987bc897f00742ff8870882f16942ee85df049f0c341e8423b8b7a0a4c36c86c1127e180c2c08b0482ef12fc2d089f2823b055c278410b8216020c48d8d3b0217246c4e240b384f21bf2002c11d0166042c00286731aa1042e059811d02161f4414680048167047411d8005816616b439d88fd0e8a19345a48b77016616b43a286cb052a1ce449f8d810e7623f43268005093e002c2f0841702ed08ee11d800b023a00141428293049e18143d78467151a199666a88dc8c0b090c51d423d87fa1c8a11dc00b023a02cc2d68739127e241c002810b0bc2029411e8d810c0a260c12188e31ab61404432823a8c0b14043f2423d850a0a4c626824f0ce624e411e433984e231345918a0a828f17540a38270853f090c11c423d8baa09c44718147848604c411e411d8bfa002c332801d02161f9c4108005053e04743e38737028e20ec23386050eca1b2c35688db19be31f40ab88c70dee15542ae8cbf0912285c19c46f78bf206342e885d31a121f6a302c5fd0016199400e810b0fce2084002829f023a1cdc0a3883b0b920a4c301856903190ce6287887a828f1f1c23385d5130e17e40d889db028e048406380ea828f089423385d50bf2051c2648165127a13dc2b083e907c6158c1b984b2854335744c884710b4e2e5c30341478982054c49e814709a90476005810b0cca00743e38821000a119c46687e7023a20ec02587650d96236c15084f9118d0a860a78b60823b002c332801d104200143e38467119a15bc14f82930baa17e429e8987040a0ce43b287610d961bec171859301fa0a8427c839310f6231c1fe811d13290ce63e3856f0c0e13e423888c70722265214fc665003a2084002849f052602cc08587e7001622d4049833909ba1f1c2338605107608844e58c050d56241c354847f0dee1b043af8a81052a236c14f8c7d0026143c46346058bc217f42ea85f913b622d404983ab112a219c0b284f5062a0f74379892f11fa1d7c20b8cc70c090ce6332801d104202cc45a8093119a0c8438e833910751c760058665003a208400280b301260a4c466856f0d2a19d43e384670baa17e429e87250dd2127c44a8867130e105c056820500d200542c9871d05420e4c17c833b10f51cde4c187e68d2b241c49f8c29145d199600e810b0bdb) (ReplayFast.packedGroup 6 0xdc415387b5101e028437e42a783be07941a6863b0c86196c3718709068a120c34e869f0de21c9c1ec8593065200f2004c1df03ca152c3ab87510ea61a8c37686fb037606dc2c9800906c600bc32b86e5054e25fa1a5c7810ede02643b54141850a0fe42a5826507a215bc35d81df0282079c2c183710bce1b6c31d85970dca19541a286a10d3e1bb439382a707850d160dd81b7001200ba0a0c1df03ca152c3ab87530d461bec0dd81b70b2600241b1802f0cb2195c34486e5007a143c0a04079838e0b64084810501fe0a141478079052e079c2c1837105e61be45f086f2852f0f4c1478109020a03fc002874b0de22ac468686630e12120c1a2834b051e04143a587570ea21bc432686ed052e2ac203cc00507f204241e88079075a040a1fcc5db14861faa1d6c3d10a9615bc1398271016e0654103432b8a8a079c1d68754840f0cac0f38583040e17aa195c74b0eae01fc3518641037600240db403d807a07942a042a7807a07942c9832b0739071e1fc8005014a18d42c682e50d821b0c378869f1222079c2c182a70a96071c2f385bb0d7a0f4c179803b84ca0a14139827107ce065437e81bb036e0d34004803a85e700141488ab10126120c540870505e61b6a35ec0050d7915be43388610ade21aa35ec2e50d861a7c1428271032a06ec0db800904ca1c4c36c86df0e3a0d3401dc65b0d7a00ec017471d90ce12bc42f471385ca1b0c34f82850d8a19e414782910e251c6e45f8a9d11691c4e13881950e1b06ec00180b0854f113c2a78c1c807700f401d82a68dfb219c533880e8dbf20942c888d48db322fc6d6881a8d2b199c387863c8cdf153c2f54635931e163610283f88a731ffc3fe8ce3136d11a6234841887f30a141fc81d9051e263c2348419130e36b42c687ec87f30fe423484190a72038c31a458d8b1a055436f4635815619e43628c868b1b2c843a3458988f21c4c651456f90be15ae31289b6875b170422383ac8a730fe4234853908310d9623a836512a914e622a820905ca1b0c36288fd122219e40f384bf8e9a0dc45d744699446261a1fcc3f901c627da22acb8d12022f021fcc98f0b5a1d1439d864d11fa24445c18b7707ef079c1b88ab887a31e043c2877d19c20f443bd43679222079c47e85e90bd62a145db85bf06ce190a1e8c5db136d0dc62278d2683cf17040f342cf86e216f444c41ef83de0b3a04ec5dd01390c7e2ee8cba860f35e413e89bc85ff278c59e40b381661e9a150c50d0215093e2d6810a82fb34ec3cd415f907218143e8411d841208143f38d071009042e00e881e820328c43f34061812611dc127401d94460184080801d02fa042c3668ad907f208942f889c08217042c00e8061020204740528c8d063633ca08ec01d00c2102c499410180c200742058307021624cc17f82a109ba3274080811d02be1634104858915dd057e085810900c20c8c40c8813101e11dc104892d0d821b24378893f0e2e328430389a3059a0c642b585c7185904760858061003a102c499830705fe0a8408088af19ee206c08e853905c5047604986c10a22241c34a88bb046a15a4260811c82030074183817d00c2042c2fe8285052604046a8815f04e204c418f8cdd098e14dc278431f89920d5c4ed84f085ff1f843ef87cf08ee0bfa150c10b014a018400e832119e201d62058074813f141445e401d87a20c1c030809f0802042c4af801d063e228c40b8293041224b43608907127e0a821e8c0611656027e085895f060e1d8c337801d1142027c40b430782fa01842088abc84770f44183835a82fb1bf411d806102fa17f4169863515b10c5e18d84fc847701840be810b014a08ec13c827d10760c5c04287ab1656141406d831b0add0c5e11d800504f220ec13e87dd0ff62cb44ab423b80c205f4200810b014a08ec18b831b126615ba18bc06102fa08ec67986cd07f211541128be284770074030817d080217f43ee823b114e24cc40b8b1708d108ee4958c07102d028615d80a082fb018408585fd05a608ec20583f718b60c5c46087e9116e208c04fc09308ee0a4c04f8235046205f42cc871c862f042c2de872314520a4c04983170e4905f60be8d1887ef018411d83f716be12fc2c6c22513c912fe25f858d0fd209e413e84191075163625f823b11b609e413e86df107512fe1fb8061180e08ec3ac8d0b0412042c514829319f21b6445886c10126241c34a82350ad2055c57d43f782160294030823b08160c846798075861601d211dc72107ee007440b87dd041208ec4ab8b3488d300743ee8209052622942c685470ff627bc2d0883a87ef19bc08543cd8142299a18fc01d0e350bfe1498093049f027c517893118dd0186127806110c9093e030873683b70f342fb40619446018204ec53304e9018638683f7097e0bfc234810b00c202942fe8085049e027441d85c9121e323418f84c1133e076c56689190d82060c28d8810921f0fec499409d876a027449e8c8d09820c7a127c3fb0c56118412785f688d3146c234471b8a0a229a234c00510e10fde03082ff021612fc234883b07ee1c3600e86458eb21f72127c5a50ba2174c12743f78e1a0fdc487870d128e0fde1fb86448e1b1c3418e85fd0e3602146ba88799236141443c471b863a17f45a2871b1a8a229a234c5fd08d20c746ba8b6688d31754052896108d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda6142828706d2170c13c881b0212112c2f487570d960b941028bfd0fda30bc3e74369814a15ac312861909220f341b2c62512160c163e7851b180220420b3c2010a960c12080c83b0b8609e42f082d3020222fc084844b014e250a080c8211076170c13c80a502ce0bcc45a810106c6179c3a886ed0a0a144446688c7098205546294363912a1e0443385490a7e115423a8954869714444638aeb0041059e44a878110ce170c13c880502ce22d41d583278a960814182c5e703ca25320b3c805093e22543c085e107a61c6c2b4854b040a179c3ab87530d961bec2c981670fce2f0452285050a22146c46688c7073a15dc0a68ae506ba15920b3c6050486059c466857d09f214b401088c683cb170c13c85e70ea21bb43ab86a3020a040c32b8197037607941a241978b86065c1b242f387a6071c28285110a3623340b78354838f1f9c09ec24313f500261428009038e22541798889000a22742ed8349068e0d0c0218041007e04f4084838704fa1622179c005113a176c1de856b06521ee20e3c009050a071a0f0c88903a704245be8be90e29071e002889d0bb60d241a383430086010401f8389070600f409ecaa5175900f6102854b0b262fa4394403b950e3202017c43912b90026002800904fa00f4004827d050a001401d8009005e04f2053c471014d04f613e87ad050a2a92053c6390c3100be1428aa5050a0024139827104fa029401787ed025a04c409a8d29164208dc1f3880500f3090c3e688eb0a120fac5608802805f0a140048273017a02dc138802f04fa0b5c147829100f21fcc3b6844b026a014c02a865f027a16b4053413d8e721d1439d807f0c9a23f45028000814f1fcc3b684690b520ea452b86e90dde01fc3268da1000101e60d48270805f002413e8005007a002413e8285000a00ec142800904e209cc13e8005014a00bc05387ad0f5e1f040d381a100f20d2c1f381311309029e13e80a7154a1ffa053c27d0bc202945528273014e0f4c1f38362814f1fb4546827104e60b4c05387fd060a12340f88aae805f00240178285014a09cc114893904fa1eb43e08271034e06840e387bf01260b5c09e41c78ad6123430e87c70afa08f428b87b6805f0a1413980c7005d029e4dd87fd091a18740f8872c805f0a140048291051e0b5c0178aa5014d04f64fb80930756261c3128c7f08e22bfa053c3d304fa0ef4053402f84e602f454680b704e209f42f08005005e16b439c874500fe19345528b8313761fcc3fe848d0c3a07c429b8cc308ca014c02a83a10cc212cc32083fd016200643fa4009850a001409e803d00760a1400281c7027a00f41398009020a03fc13280a503c20bcc35d81d3064e0f4c1f3803d154a0d8e69487ec864f03f40848005007a09c416980a5064e2cfc3d687af0f7e069c1a5c48d155e15f4302832b8a321eaa193c03d04e209cc5468305007a2a92182c0bd0ffe1ff43f6848d0c3a014c0988537046e330c1218465074200cc10c802b896601ec1fe802a85e72a943b641e18012071c14781df8b5a1cec48881e711fa1d14326810501fe12fa09ec009027a16ec033c5ad00ce1cea09ec009038e0b64084810501fe09941428005027a0f4c2d687390e761bc44888d0d03ce160c0a082f30d76077c0828273014a0f4c1f38d290b5a1cec48881410b06079c3a286a3101e078209ec009038e0b640828285000a09c40ca813d10d60c1209ec28504e2065409e8009038e0b64084810501fa0c9c3da8304864f0a1413980a5064e20641f38d28864f0a141388195052e2184182c5ad0e8a1cec351891103ce160c0a081e0852f09cc05e8a8d04e20ef4246861d03e214dc096813506b6014c23283a109660ff40db41e1869a196c2a58344836f2b1c4a8413d8012071c084810501fe0a14002828f0b5a1d1439d864d11fa24440f3858302822f0c5ef8bc5030a2a3409e8270830b217c3bd89548283113c337413d891a187429b835b06ba2eba004c005050a002401e803b077a0a140e38009000a042401e802f07a62a94053c3290f5901e6138827304521b6436f89870ad60f9c533403d8bb6202403987ca805f00bc01dcaa5101100be55285388013071c16c8109020a03fc002800900f200f42a58285014a0f4c0a0827307ce1bf413283bd06561aec0ef81e1075600bc0f385830bd6113c36d86dd00761c14368869d0d42120c37886930dda0f6c1ec80a712fe0614267832702760c12017c3ab0eae1d4432686a30dda06ec0db813d027600bc0f2c44f06d20efa017c02f0cb21b44320808d12fe2f3c056403d850a050413283d1007a1aea0a0c5db104a36b446a403d83be0794142856f0a9605040f3858306e21b6c1a686e50cb60d1434f87270a3600f20a0c7530df61d5c35181bb0b26146c1b1839d068a196c37340798012071c16c8109020a03fc1328285000a0ef4147807907a60a5c0a0832b8ed21e14194c5db054f2a3413883bb040f04d42d441418b06079c33180450cba1c2434d865509062ac437c86f30c9a1a8c47e81410a9e2eba0a0c5830bd6113c0ce834480f30f4433186610cce197c384848500f2176c45c80a18a22141428d88cb11a22c5c43f407987a215bc1398271016e065419582068013071c16c8109020a03fc1328285000a02941fc80790a9605041e983ab06961aec00481e70b06) (ReplayFast.packedGroup 6 0xdec46e438996b22372168c0c7087d0a7e14f808913ed05ee002864b05a205ec3e380050c9605ec4dc88bf023a2f5436286790ce61f9c4f5887b02121b0c47e8b5302f608fc1c4835909262e9c1dc89c718550e263f3821b16b2265465f85f908820da60a68a1113510b46002864b1042187c51686190926339c2fa852d167905ee30f8388827b00d41438009050a208c0bd88d3027a07920f0c4651181066628c86730fd102e605c86c48317124c1c840358012039c1428035107a20cc41d89b903160914405418b907620d408485190ee220b4002828f052216b439c87450e761d0c365864d11fa1c5c699888717aa0406022869b03320b4201ac009050a029401a8101116e31341f3814714ce1f7c28c88b48203040400480e7050a07840c586730c3e0eb40848368875b002407381e1050a062c30f867306d20e6428c87ab151a140428b850d0fca1f5c3f1831b16b21d3c59c43998012039c08e8bd50d8a19e414280ab011234a21b4c8bf05b314643f041e180120a14138859105a6234c31c85190c2e1fa429b81f10c0a15f201ac1010012039c1428035116e22bc40c828f052209c40ca81e1116a187c5168ce70bee14dc547835a83c30424442877b000a14641b44035820200240738285006a3134138818b0c3e0784082810905b22cfc444877d103622fc546828f020616b432b87450d46065415480cb035a0d6c3ff8a6306ba0d120f0c035050a0024073818b0c3e09c416980a503c20c9e131812d044d078601a82850012039c0c5861f02020784142818b0c3e09c40ca8c4d064e0e643d7839d951a02f44f38664873305d4002828f0522047c0af8369931e16b410587390e8a1cec3a1864d11fa1c5c168c6630e122d440588b77090e12a41688927000e0f0c2cb859b12690c9e3e0898f0517081400741e1850a22fc410828f052222540ba8271032a31343e38469151a02f4443820513ce1b0c36281ad06b6298c34f867906ba1c3201ac1010012039c00488c102120a14052827104e624e401a8a2302621fa44f5887d13b20eba01ac8c105a6234c31c85190c32185c4c785ad0fd211c424984970a6e07c40fc82050e862e64029857d100e1c5c01a814f05a212a40e8887d07260de4011831b0675040600480e7050a04042b589b7091a0784310861d11a60936138853703e215f430281e4820322dc3108ce50bea17dc138853302010786142800901ce26dc310848d014a09cc49c861d04e214dc0f8857d047a15ac0f088d283cb14643f441e1801215c20c5c2710c32185c6728493030b14dc1ad415f83c2225208fc77d02122e02080c45706b5039e2e785db1079038e07180e713a5029e2e085bf06d1026644281848013001400480990b76029c41f828905160a1c4128101073a2352080c005107e09e408f8247000a20fc13c886b113a1e142ac88b90756266c1938808814f029c142810102be09e4144828b077e16b428c816783161f643ea839882bf0a1408080a70012057a080c0a70132175c2ec85a302020a1c2868b3d103a059c3f681550ab61352053c00910760a1c1458289013216ec142824d014e0eb413c80050fc21f643b581090896250c2f487510eaa1bb438b8bff0cc61c240f28a5f0fbd07961e9863c814f029c0f283638c4a24320f2c009013220ec144828b049a0f3413c85d70bb216ec4338781112a32fc45a87e7075608241b185e70a0a1d5c288851b119a1b2c463887b05ca281c0f28aeb10090f36004883b04f20a241458099014e0d9412687e70bb2175c65f85bb0f8e1194104848d06c6179c3ab87530d961bec17280fd0a0a0f342b48609161a164a1e6c8cd0b462bda1b2c247147d0936142813d014f002441d82871042029c40d824d17fa1f3a126c0990b7609e414380a71036112c2f487570d960964443824c814f0a1c1b240998012001404c80a7107e0a24145839d8b5a001441f827910d622743c28398814f0264053839d05120a2c2e1827907a2041428685ad0e8a1cec32688fd1222079c2f3874d06e22e6c2a58bad0a320f321e8c279131e170c13c85ad0e8a1cec32688fd1222079c2f485e7089e082c28c82050a1a14fc5cd8bad079b055411382430fb22eba1dfc60504862eec46f42458a0209121cec009014e0a1404c815f8a3214040af40a781320e74053828717d6206a053c39d013216ac00485e1050a0b4c41a85ad0e861c5c0538a12873b02641ce85ad0e721bc468683bf04f2170c144828b050e0cf44098398877f02641ce85ad0e721bc468687450c9a00244168829101620cc147829101260e6416b80aa873b0264142848d0c3a0404143850d103a059c3f6851905fe1f3a1ccc7450e761b2c48881e70e9a0dc41b4c95515722efa17fc8e30a2e15dc449881106120ff418d82fe82cf170c13c80668203002437a40dd8b5a1cec48883710b5a1cec48881e70e9a2ae406e895481330024142883b05120a2c1438101000a209446a883b0b8609e404c811f9186042422585e912861d443aa86ed0e2e047c52f88b8823f230c2258247113a1e142f082d307a6047c43f83990d290266002882511aa091c435889d0f0a20ec2e182790ab222e41d5899b101202640b387ea8133209404c88d48203002441d828705160a241428101073a0da21d6cbfd0db10e766d681008713299c30c83e512c5)) (q (ReplayFast.packedGroup 6 0xa1405c807f03520a14002864b04e2140428b850d0f8a1edc3e1813113e906a6002864b077a20ec6ce80f78c3e1f1a03fc035011a01fc1328277050e00143258009050a03dc12281a8849b341c0e3424581ee19cc0e3c5010a3214343f287e308061f320d4c24d0c3e0ef405288b5100a19cc0b8c1490d9e17e401682d1105d04fe1a585110c8e231a07bc0050c961fb4126861f1042038e471851911ba13044ce87ce80ff01fc0718833048a20ea071c005050a023432583bd067201fc002808d0c96038c002864b01e719cc28085190a1a1f9419987e3029a2b92071c285049a187c54681c70a0a14444668171118d01fe37a8005050a00d404680b90c960b5c16a824d0c3e038c0018285073a3132001c08d050a0014325824d0c3e313405e80b7006a2a3413882d705aa00241478291023e057c2d687390e8a1cec03f864d11fa03dc30e849904e22a3462685ad0e8a19340018271189a02f405b85ad0e7201fc3a2864d0e7623f407980f78a6e07c42be898100a60ea402a865f16ee03da079c5ad0e861c5c1388a8d0c3a11c425384410bf21a041ad8b59026204d449e83e909ee237a001c195017a218415480cb0ffe06a409a81ad14c6014c49e835b00aa0ea41ae8b59000622ea071c0a5050a0014325827105a62084147829101c605d419340e38f02219c44a864b04e2065462680bd016e2a3423480cb035204d40d685f914c6014c49e835b132a01541d4835d118e197c00186750cee01fc47e80f2800702c40558003149e04fc18181b912f60f0a05cc64b0c4226e457c87be811b00d4004808d0bb6039c183828701720a64469408d811a00d407182e0857710d415d42e18012234c1e982d7050a02941cc822905c208fe138827307ce04c411f43998012234c2d687450c9a248c41140e3811a0f4c0048035050a0ef405c883d054e1f22046c035011a038c00480e7050e176c170c30705330a644cd428982aa25d2071c0090f92023401a82d700120664004886911320a144118287051e20f42d6827104e61d1439d80bd0c9a23f405580b1035204d402985a900aa0ea40718a4e81ef000405880e3800e0f0a046c0350012234c04680e701732d741438822811b002446988b7014a1f241428dad050a208c143883d04e2288c13987e9026224e405c808d119102e654680210d0204b41ad813506f2135a046c4ff0a360b8201ac03501720a1407b808d01c60a2459f8519131e0e4610282d98f5a341c3d54289800a192c31081d98c2e17dc54f811d99ca04742fa40e3811a0a1400280f70c960f4c1de81ed0b5a038c39c87450e761bc43268d0d075a07644e9833914320f3441a41d9875a16b43a187170e7623f43a2864d0d96038c002864b050a022411c824305b204244438bd516fa14643e681d901622a2c4bf8007124e110450a8b730fc5093630b85f719ca17d422e811d8a5a0d6a046c0f707a6047431085ad01c61ce43a2873b0de21b2c32688fd1a1a0eb404683ad07a616b439c86f11a1a1d14326873b01c600241478093156228641c841c592461eba046c813103604245ea81d90cbe07140468a18838b203c058897f000e000208ec0f7000a192c14286190c2e11c408e81338126274a08ec0050c96071207bc0050c960f4c14280a5049a03dc08e83bb0c4222fc0848bd50d8a19e405580a5077a0a141e980050c96093407b83bb0c4222fc084811d17aa1b1433c8009011208e412187e71b420e6441d82890f8e022411c8243047e1b1c37d80a507a603dc45f8109023a219c44a83e508ba17e429e81330c3a15a42c9839b184504ce21a81330b510f963f386c90e2e22fc15d861d07ca14d464a43e5997e0f465ac821a873304241328398857711c424c84a701da0aec2208ba287770934052828507a6001432580f70c2e1f1c14fc5f70bea14b44d9424d800a192c142824d053e187c3108821117e0a1c1478291107609c40ca87c7151a06b43e38109112a26cc65f835706ba365c29e8805110e08143618a650d3e000c0dd429f800a192c14286190c2e0a7c41d828703890a7e6268271087233940c2424d800a192c14280931042187c51681c58f5e17dc2fa852d139904f609985a9086a0eea05cc03500120a1405c813d045216b439d80e3053e274c1268109038909361d6847100121e0c14283cd01ce093430e43cd80120a241c843ad820a082c4c7439191fa1bfa126c24d1079071628c898f0e6a08140e2429f8452022411c82998a321cd20bdc133192904f6004882301260a441478783027a127c2d687450e76274c32688fd08f602aa09ec0091046024c26888c0817300d409e800911a6091c142800514ce02240bd899b100e02e4443417b911e243209ec00910460024143883d07a60a141de83290f9100d601a8287050a04f40bd88190f7e0294002864b01ee22d40f688af021214644c787df040a090c14c41ed8c422be207bc61f14ce03dc30c417b827a00d414280050c9626e4143817b03da0a7c1c4c1090ce60b6214fc28503da0a7c28c8d4f0f9a140428687e508061f8a168c49307720b42199c5010a1a1f943f18b590aa21304494835a83db001432583bd0f5e07b44e685171022211c47141ed937214643e785ab014a0e241c88b3d09262e9c1dc8929087e24e40a283ef07ea108427483330afa04cc0f6818e8723) (ReplayFast.packedGroup 6 0x3620d9c0230442170c00181b30442175c2ec85a30b860ef43e38cbf13e21194402803701aa179c29e8cfd02aa03661448ac681ab1d2c3ab86af0d9609a450482de80ff008c132800305a601fc06c88191042203c3b78813091a18540fb82c701aa16b43a2873b0d9624441fb82dc838f0ee464140d98442170c00180d9036716b439c87450e76241c35786cb12220a6c118822f04d2099c16e81e70bce022c0eb8523032f06cc1d340d984ca0b4c45a848d0c2a07dc16380d5091a18543c08867112a08842e1800301b204140ef81c70a7a14b42f3874b0ea21abc376826904ce06540ea865f0cfe367c0cb88050afa08243f3814f02ca340a0efc2210b860b744f786c10d86241c357891104ce079c2f48523089e255406f81dd0469071e3c08867112a000c1fb80e783f21e0443388950b861d2c3a886af0dda09a4133819503aa197c33f8d9f032e20140a481ca81b3170c00182df0d821b0c36286af122219e40f385e70bd20dac06f80aa80ff170c00189b7110a217c45a8819007b16b411087390e76241c35789110462079c2f385e906d6037a011c0030046176c0738353107620a43b8882d06ba16b43a280d90e75008e00181c700fe00f429e80230f92234c2d687450d960b7410284a28047000c011882105ae1eba011c2d1000616b439c87450e76241c365864d11fa244416f82dd03ce17ac2f380ff020a07e422785990b7e0814117815703ae2ebc5d685190a2e1434160841910da218c0118976838f000c41e883b10521dc441685ad0e8a1cec365891101bb0b7c16e80ff07ed00f603f8003007a03743e488d3058216b43a286cb05ba07e414c40dd800603740e381df167e362a0e3c003038e20820efc003023e057c0d388bf10c216b43a2873b0d96244416f82dd01fe0a5a0d3c003000a077a06ec003034e1ebc3e387b50ed21ee42d68d8b0e8a03fc3658a7501b9069e00181a710420b5e34182d5840a240a0d3c61100060b442d687450e761b2c48882df05ba079c07f810503f2081453a83710e9a08240b38099175a053c22d89ff0396069c1ad42d1800622544338781058201544c382050a960b7436086c3120e1a7c48881e706e21d342f3834d0b32196c118822f068a06160478882807b0afc00181851046208401e81c79896206a01ec8190f5e1cb424686150ad21a0c102854b007a0b741c986c3124212da0c2c1c7000616b439c87450e76241c36589111ab60b7c16e80ff030a1f243da87b907ed061600181c70b5a1d1436582dd03f206141608299840a0824403891f0831061600181c70b5a1d1436582dd05be042407f8739120e356c39d8911030a057c43082978012003a0c2c0030e8a1b2c16e82df01fe1ce44838d5b0e7624440c2888510be002403987fc830b1cec48881e700061d1436582dd03f20b7c08280ff091a185422d820506e229d43a6820902ce2eb40a789ff030a072a0e3c2bf11a622540018005038e22fc0efc1090896245416f85990b821b0436186c9120e0d9c38b82310e12284c0478486838f22d43e3848d0e5a18542b48987040a152c16e86c30d8e244437d85eb118a164a03fc07f00061f243e387b90b5a362c3a286cb05ba07fc0ef407f800601fc40c8821189609c440d848d0c3a07c4396829680ff09cc05e8271154a01fa06cc6cb12220b7c16e81e701fe2ae203fc00300fe0b7c16e80ff01b216b439c873b120e24446ad8205100e1fcc3fb83f681b30814402407f8006001436086c30d8a1b24483869f12221cf438b85ad11a6225443388050282079c2c186db069a1c1432d807f0896284c4e4848701b208c203fc1950e3607c4102854b00a601541a240098282079c1784003838e01fc1e980050012000c1428dad11ae192c14283bd104a0a1c19c883e827f16b44b98a8a80ff01fc00280090006235c09f88b9038e18ac0028003050a1f2c6d680050012000c46b864b050a02944128287107e31345468681127232dc5ac88cb14461fac28d84ff10fe2a6c46841c7800a000c3e58005000604fc0e386730fd6000c002851911a9071e001800511aa002446b864b050a2094143883f151a1a0465b8b59148106a628c87ea827f0a140d48dad027d06a603f82d3000606a40e2c49f0c6d06a600180050012235c325889f0bf104fe00180050012235c1428825050e20fc626835701961f2a03fc005000601fc09f890d11a9051e13b861a827f0014001807f0a3219cc3f5408d95f21f2a03fc00500062094143883f0012235c3258285077a02346268d9d0182339403f85f4811b00140018825050e20fc00488d707161f2a03fc681196d00d64cb85571341000e046807f000a192c01a82850172000c3e3813f04ca09dc0d4824d159904fe14282d70f8e16b43a2864d07a602943d88c4d07ce07140a3832a81ef18841f94003806a023403f8005050a192c07b83d3077a0ce4001813f04ee0efc0e3413f877a0a1432583d306721bd2001c035011a000c13b828701c61fb2001c80b000a02340f680030de903de002808d006a0a1432580b901ee20ec13b8287100a2084683813f0fcd03de0028285011a192c03f83d3077a0ce205cc61f03b101fe05c808d00fe03dc339832a81ef0a14002864b01ee0762122c5050a22233420188c6817301fc05c81a9850e1eba05cc07f0f6201fc3df808d000a))) (q (q (ReplayFast.packedGroup 6 0x1432585f70bea339422e81bf037a242c2888441000a192c3f08b3906fa042429681b3110d06f6002864b0bee11742208ce50bea000c0ea88bb06b6042429681bc83ab001432585f708ba33942fa855106b506fe002864b0bee110400188bf053e04240dec2df03671b2438b84a708e2185206dc4f91199003e00280090c422be400787c7015300143108af901521eac28d8a0f0f6d03663d58c01078a21e2054c6211215003e00280090c422be400185ad0e8a1b2c007851907220b72007c0050012188457c87690c9617843d780d90bee1efc22b848d023a2892004c003014a002400780a9048e266c40380db04020d8c460810905b61b1433c80b1003e21f41d786cd11f5069e001845e8153003c43488990012000c41180d51182042406d820916760b7c43e86c10d8a241c37886791b4214144678095116e100456c831b09d6022411a818114c902560498a2f012a08d40548d76832f100456c831b09d6022449c823504e6055c30784f482cf19ac51740db801e002451187e881ab288c31284af116e3004411809307561fa41de887d0a16007c46783c51981003e0048167001e16ac0018363013e20ec2e189150d0a152c61989f8813f176c15e8300801f059c001809f001e1ed43b487b90f5e024c69286c10d861b1448389110cf228bc11a874d06e2079c11181590dba1b6c32081031b41003e04f81670012000c06d8197000a000c06a803d004e071c00740db813e059c0ba8009060a189424f8003000a00f401380db141e137400181b310b221b43ba8d25034e1b0400b801b120e0f3c0de8d8e8367007c0d3c0930006349436286790159036e04980db1a1e241c0cdc6c11a49036e0e380da830b0ec4558409f8012027c3dc87af0f7e12bc0d9409f82ce00240c281a70006027c0cbc81b0412066c16e409f82ea000c0cb8cf7013e0b7436089070a3621d45f6840115b213ac044823502ae13cc1f684f4834f221440c81a7115d065e00181a707060e1c437418582ce002400183bd0c4a065c40c820905ba1b0436189070d3e24441b881e7030a170c110867d13e622c44598c010789061642f88850e9a18ec32a877b004e01cc19487fd0582152c02a85e7068a16641178185046100f62e1803c8367069c3e04167801202940df816707a61cfa0b3c00302ce0d940d980e0837f00240ea81be807b0eac04982210462301465e86a7070e0bdc01e41d583aa05e406a81ea83ab16ac001862503aa20ec48587cf0ed61f543ec82210c9e077a0eac6250006242c3e78419038f08142a582dd0d821b0c4838911105628ba0dfc00902ce000c0cb81790367042416f819b88f21b0a0cbc4af0011059e51187de8047245c2f340098012008c0cc88d281cf1cd40df40238012008c28c80030b5a1d1436582df020a03fc16e873b1222079c102874d06e207fc5d68d0702cd038633987e081bb114c3ab4023801217b4052802307a6037441d85c30006082416e86c311fa24442f3853d0a9633f4402815509b625fa06ec5db057a08fa011c8b5001217b4001820905ba1b0c48880231076170c2f38cfd0006082416e86c31222170c2f3853d0041008e15e82f28013008c004878311a6208c06cc093000616b44e987390e8a1cec48386cb11fa08d416f82dd03ae03fc08281090dfd00f635888fd04d2099c21480e10a52120c5bd87048013008c1e98003000a00242d687390e8a1cec37886cb1222343416f82dd03ce03fc0828109007a203c40983f6807b0f4c3788d0d120e024c1e78ab1046a0e1424181d70e65002601183ab000622544338781104200242e18221145e32f435389070d622444360826703ce17a416f82dd16ea0754294844f020a2552004c78110ce2254001883b00122ac406c803d0b3228bc353890712221b0406e403d807a179a06cc54b17c900f606a80030eae00f4365829481ab000c084891505be1664529403d8126000c002874b0eae241c365823505be0b7407f81d70cce1c3c23a848280131e04433889500061be437986cb12220b7c16e80ff0012261a011c02301b2008c00182d3014a170c48a803d01aa206440d848d0a1a0b5440e87ed02aa089c13182ff0a2e238c40883fd15d903562e18003044216b439c87450e76241c357833d0d9624446ad8231045e0a6c134826700fe0b740f385e7011607741a48196807b000c01185c3122a00f444a88670f021f1c41088b5117e088424689f1100a03540ef86af04d2099c05b819501ce182c30781c7197e147c0cd86c31222179c29e8b1d19f9066e3c0889505be29d408186970335039e01188210442000c2e1889510ce1e0448a81df0d5e09a405b87c7117e27c440280d5116a12340d9861d038e039c65f41df80061b043a582dd16ea0fda073c9f1100a1f1c2e182d30a5a14dc29a857901ce179c67e81550396073c018821d19f62eea073c22100061d2c3ab89070d960a6c16e829501cd03562e18465006e03542f3853d19fa05544ff8a4b03f2065416e8adf04cd00f6011803d01b31e0c44c886911a6208c03fc221000616b439c87450e76241c35786cb11fa08c4117829b05be0b7404581d7020a040c333867f0b9609a405d8d9f084e0f0201ec0230006170c48a807f103622fc4308889007901fe03f85d70bb2168c00183bd0366208459e850d05aa20743f681550ab6) (ReplayFast.packedGroup 6 0x2c8c2d4400d811a025c002801f0c960024006861f001e2b344bc87ab015314443e1408d812e001400f864b001a02e415e80a901aa30043e08097001e1eac3d787bf0412023206ac61f15b102a6002801f0c96003404b83bd014a0354054841b134902a600f80a90019035630f85f719ce12bc2378433125204d413a4097803e0034002864b0012187c2fb845d0a9a17d42208ce7001e000c04b883b04ee0df452d810904120b8c3648717094e11c408e8614812f007c006861f000a192c2fb845d0bea339c1ad80cb013900363e3800f0fce219c44a8005003e192c0048003077a07b445f810904120b8c36086c5120e1bc433c8da1001a22d404a882100fe20ec13b8245100901fe15e8338801b001400f80090bc2192c00783bd014a003441d827702e22012006c01f031600140f688bf0212003c3f3864b0006082417186c50cf2368436487170d8623f4360890707a20d6c03f8441001a129c23880970e3214dc55740978fce22544108c65078101fe1bd821a801f007c007861f1215003e3e3801f02ea001400181ed0bda22fc4108109001e22d4049807f130e20ec110816680ff024c001820508bd003e0ba801f0bda01fc002864b05a6029404b8805130e053c1c68d97001e184406a85f10aaa32fc1dc843f127203c453082c703e6036206ac14f03a9003e6cb814f02ea17b406a89b3197e17e41dc8493001e2e9c21f831b12722d0453081f501b308340c740d5829e15540ea4097800a007c00481ed117e192c08481750bda208403f800304ee081441d82e303161b0436286791696025c463823f03d60d5a04bc153132a06fa03fc01f10f60ef428788c702a6134a00fc009003e234c03f8b5d013e20ea03fc01f11a6000c411807f1076088451187e90412025c45b8093145e1aac483867b0d822bf443e8c01125a230204bc7e90412208c00184af1182042459d82e3189221f436288cf080219e456c8b2f096101fe41188691132000c05285db01aa23040848a230fd2082459d892d10fa1b0436289070de219e46d08505012a233c0cb88b6803f002413c883b0856027c0048279107609f406c801f144e025c3e0807f0f7d025e039800904fa26ec3fe807f889601fa00fc0d9001209e441d842b012e09f420c8a27003e176c00180a501de1f04104892d0d82241c0cb85050f8903be039800904fa000c4dd87f70212112c104800d125a1b0436186c5120e23f433c8da118ca295a06cc00904f220ec2158c01003f03bc06c8625003d036610980d904d21f0206cc00904fa01cc0de401f8012025c13c827d077a289c20c81a70f7e1edc06c83ab0126007c14441a7944e106403981a68513239c43141a7877a1ff43fa81a70756024c00f89371ad60bf460540ef801209f42578213037a03bc039826980062cec3db4213912e00220dec009000626ec59d87f4812f05d412c8096834f1fd428587cc811b024c08481a680ff024c3758a8a80130014004807f0fd61464046407f8ce60014004808d10d622743c28003104a16b43a286cb0f9601fc16e883f040a02860398808811b0024002808d118602843f589eb10fe235405281bd03fb2cac39f41bd800a002404688c301421fac4f5887f0212000c16f86c50cf2368436086f1120e21ac44e88250a0a025446881bd1171075636785f8814300140048a42811b0024002849f11aa0234004800503aa1fac05088b911aa21ac44e80031a4a1b04361891103ce0dc43a686db03fa209428d8c0710fd07f636989070006024c1e7851b1a1e0c620eac009000a127c46a81d5011b235c447808c83ab002400288d504b2028445c80a503aa20940fe821311a20024002850310fd07560048003000a071c47688088143002400288d50ce202843f541bd962e291a0d9c9130bd5038611e887c81b70ff4551400f8772124c44840098012000c00780db167e24143e3861f00062cfc48287c7121a000c59f89050f8e00243d782df0d821b1436489070de219e438b80050f822cfc3dc87b50c96000c2fb844114421edc4858ad90f561efc6d0809481b7003c00180db0366146462580e08367000c625800310c222243be881b00fe16b441a87450d960a2c16e40db8012003c002864b0006036c0d9861f117e17b408482df0d861b2447e87170436187c0de880502aa1b3c5b941bd8c3e0ef40de844106d226ca0dec1b10c3e17b445f85e1014a17e41bd89950a0a233426089290b520aec161814d02de2f4c09b860f067206ba0d9c0050c9617dc2fa8ce503b2110422e82c506b604742aa852f0c2a16a4238849907c2258c45f88050212252c44340db8012003c16980a50366187c06d85670fcd036e001800f0366002430f88bf02120b7c36286790d821bc448380050c96208405281bd118e143c43d81eb0bf22d2c11f8987100a20ec6cb8555044232fc51781d5116a0ee421f8939138e036a11fc8c7077a000c05281b109f2233411f85630a5e1d3c18a83cf0a5a2acc45a423f86e60de41a0841d067507ae4d9800309f223343a7831506360f3c45a41bd80060024002864b0c3e042416f86c50cf21b0437889071042054c0de887b037e17c44ca81d5047e07ac45a423f924620820f5c0a5077210fc49c83f507de0cbc0efc4c509ad0756238849318de22d20dfc5f9098613520dec153077a0c8c26941b38012)) (q (ReplayFast.packedGroup 6 0x1400488d7001b09f405040078012003c00a8007001a03dc59f8009159a06c400187b10ed21ee42d687450a321b2c16c82e3052a01143d7401f839a00c40294019892a02fa00ac00700120054007800d0a32006412686730f9900560078005000e192c00685ab00120b4c05281ed002a042441a82770b5a1ffc39d8d97133623f4131814f0056110422e83c706b60be44d4801e80572dcc00fc50d11750056006800f000e00140f68015003e16b43a1871716fa000c3a286cb05c619345c182950a3200ac02280e28057002400c8033101500560028007001a003c0f680030a3220d440d88890efa005200fc0030012006428c87ed0eda1fdc00a87ee803309dc37a400f800a001c325800f057a00340ec86210712001c002864b001e003400183bd003214644a082d8803303cc03f400f800e00340078019167e18842a1850d0f850066006800300320034132800f003e000c4a0802b0f5e00ce10581ff0a3216ac002811f02be16b439c87450e761d0c32688fd0e2e02ac0478093020100ae00787c1003f001c00686210a86143435c400f800a001c0068003001e03fc08281090c9617840f682a9103616b439d88fd0e721bc4483877d0bc2007c1a88359031611740608a8d115e17dc1ab82750c1e024c5588563026224ec11a80330dfd007e00f802a8067057445e402b8a1a22ec5ac837b06b5007e2368032801f01cc002800703da09942f0800d0006003c00ccb9d05c5003e004820503fe082c3ff876d0fee0a043f686b70b5a198c3a2808f0649001e0068009000e168c2dd85db0bb2175c183800f107a2e640cc87c9006e266c3c188990b56000c16980a51046098c1108175029e16b439c89070d5e08bc0ab8137032a09ac05b801901fa04240f080d28033000c00ac5ad0e8a1b2c14a82e303fe02e2007c0070bb6017a003c00f0f920034004827d0f5a001c683832a800f003400485ad0e861c5c3a286cb0e7609f43d68003002a001c59f801f0f8100562d582d3014a098c3d58b1f1ac9001e00487af002a041407f800d0b5a1cec48888fd0e8a193439c89070f721da43da8003003208d411880ad0b3216742cf8223177a0f041e184470bc6001c47a84a10ada040c0ee852a8033003404480930f7e12340154015801209f43d6814f001a16b43a286cb00060b8c0fc873b11fa193405880ab13ae022404780930f7e12340ff80150032001c3db8079078500563b487b90cbe00542d68739120e1ed4610822f02ae063a015c5010a2e1f1411e87b6801f023400681e50012003c0158d07060d02360048279001e1bd2015c00f001a000c02f889910d220f44118221012e23042d681090e8a1b2c32682e301aa02343f48da10055023641e8783113205d4022c5ad04421ce4483822f03ae0a6c022868f0119035608480031b65025e007805f107a208c110800d000616b439c8907145e08c445b8089091a025a05cc739120e0a6c022868f0442023204bc5010a2e0384467408d8e72241c117850102c101e61d483fd07dd017e00482790de900ae00185ad0e721d1448386cb16e22b5200fc2e3089612ac2c78bd8801f003c039805f001226ec084800d0b560b4c0528079057a0b04131802b00aa089c00f812f01a901e6004800d0b56000c1de82d3014a09c4153812d026a089c13182291a52022403c845f04fa0804073405f801226ec084800d0b56000c0028983048600ac2d6811f02be1ce43a2873b0e86241c365864d11fa1c5c1718a1901622d440fc805f011e005400f83a90b3e16a4117813503ae09c413a866705820324063870f00f60e4c2548093090d00ae1ca8822803f00244dd81090b56000c2d6815f0e8a1cec365864d11fa0b8c50c80b114ae2ddc1e18007100e07ec527400f803e01cc046800d0b560ef416980a500560a9c15e8263044e04b4097800f04e900ae00685ab05a6029424680ef0e5a00ac15e82c104c6036c1138bbb025e16a41d480090b5a1cec47e83c305fa09f443e851b0fd100ae24680ef0e5a116c1388273035a02f4064821906b6014c1d0802a803f01cc00f808d88ca1164019c0af06b5007e1de801f01720514019835902f61582019c009028a003400f83bd0172025c2d6873b11fa0a9c16082bf0e5a02942d586110c1e02341d1803306b61594060872b04ea169c66b813109e2036413e880309f2218a06cc00d119213ec4674033877a00cc0698b2312fe16a417c84c5043e0e02046c41f011a12cc03780d301b203041ad40b9891a02e4077872d01b60b04492805281df0afc13881f10c3902e6246845b01720afc30782c10e5a02341ad80d9861e05140d684cb0a76135c10f408d874200cc069826d028a260c04684c5031204dc0c3807a81ab0ea42d440b9891a116c13882730c3a07c409880bd0a6e1cb4029835b0afa0e8401984bd09660f8c61c808d843e0c441c0401f803e119422c835b011a032c18f408d8012007c0468441001a04fc04b408d88b211941ad848d0c2a14dc6a6401f801a0234039800d0b5600241de80a506520afc15e872d058216b439c86f1003e107c1d184b708e2025c5588a2704fa208a04bc8b704fa1ff200fc2c1057e1cb425a87310916184c1d0806f06b6034c00f826d178d02364db82bf091a185422d83bd0e5a0b0425b8ba907420d6c29a8145036d007e297809d001f) (q (ReplayFast.packedGroup 6 0x1f215dc3ff00f90aa6204807c8247048c03e42a78c4a01f214fc62f00f90a66203807c852f155c0f540518b4a17442e98050852b06fc0cc415182a20792148c41100f90a2e2d5828b00fa1784001844b108a2ee43138711113a24fc167428f870e0e141c1840f080a1054440888500fa112c1d586e0851722543128631113a042c42242898006220205bcc5f016e16c2140c19703e6079e296802083070a740c1417984be25120a2c279071d05060df84fc80fb05e445f807d0a2e21d203ec179117e01f40a681450e9101f60a087e102f201f20a0cd3d0f3e050445d84c51316228c0018a2b109905060bc850d117d037e2d6873b12221ce435789070b7a088413d829d139627740f3814101bd08ee494830c82f305e411d426f8b6e33a410641798e4a228c001817911762ad442641798a2205e2136c1b7076e030a077c189032e087c0ee860901de135a135c175001908ee69e879e80a3014411d4269855a09ca132c093139503a617681e901d201dc02940c3834601cc061424d876a16a2122c221050e312209fc26f027d03de07b813e811f023c09f4095812a04fa01ac035027d08fe26e891a8307060c09f423d8dee04fa0c6c18d027d08c6655813e845331f409f4223933204fa10bc4dd042d087e6aa813e8433100c09f4213968a04fa106cac5027d082e47d813e840724ec09f4201912604fa0ffcac1027d05ce26e817283fb30e409f40b5816a04fa0fdcab3027d07ce58c813e83df12c409f41ed968e04fa0f5ca07027d0796572813e83c32f4c09f41dd8e9e04fa0edcb17027d076653f813e83ab279409f41cd93ea04fa0b6c16d027d05a60b4813e838f13b409f416582ca04fa0b7c16f027d06fe18d813e837b15ec09f41bb8aee04fa0dbc4c9027d05ae0b5813e836713742be41a789ea04fa0cec4f1027d0666279813e832f13bc09f418b898e04fa0c4c4c1027d061e26e832082e3111c5d9416786ea0e92017c5db0c3200bc139415d8b8605720b1c5d50c5a17da0a7c2ad00a602f4626403384fa1104019413f8f8a053c09f415f8b9225620aec27b1a45053e0a78255119a094428c87e4829f110c266850d119a288c67941478bc217ba09fc13f01021e8a09fc85100060214453411f8572173208ec11d10aa0214424844b19a616b208ec855023a152c3f8411d810a212442a8547109e0554262898c804b00940c8410588721a92081c5cf137d04062e48bca81ff156c2a9828281ef13042d883c90b5103ce17c8bf281e311dc1d58ab118ae1bca077c3b70619039e23b83de81c7270c070c0050f35036e11086b30d5a08bc13381571a3d0366156868081ab34fc3c840bf821622b400187a8817317ec2fb85d3105d02de1fd831c81630fec63c40a78216201431687f08143173c2fc4097850e2f3204ac14d13c9023e2eb8c70811b176421f407f848208da033c221050e28ba007c00d0b56000c16988ab00ce18e4001800f001a1fec13e885d0ef222042fe82d3093e307c2a585ad1a9e0eb416a87450e7603fc35189110b06179c2f585c10b86114435d836d17cd003e00680030ff621743bc888105a601e44518c1f001e01fc450400f93e209f40e3898f0b5a0a3c148800e80ff000c4f888310bb6152c13e848d011a01fc30e408d800621743bc88810ad216b43a2873b0e821b2c48886fb14ea0b942f385eb0b2603fc1b080a680cf0234006800311561fec13e8243011e20c42e18066811f176c15e8d1b046d0236006800311561fec13e885d0ef22204169881700f2228c60f89f11062353c07f808d1142071c2d6828f001f1d1439d81030d961a8c4888697001d02362ed827d136e01fe14282d480f309f4084898f0b5a080c3a2873b0d9624440b1891880bf1ef46cb889b0be900360038759001901162a98d988057170c41d400d80061f74003c00d185e001a00ac547114900360018760800f001c3d5800d002a001c00187bd0c3e173c12c81db187d0036003801500560032019c54b0366221a015c0030f7a1f243d6827d0a96081444386c704b21bec64e87b7072e143c2c987c30a0615a41898a7d0f89003600187bd001a1f0200ac0070f8d00262d18948800f000c0038a230011003612c800c801f160c2a585eb0bce029c1b6819d037500363128c50801302143ee400798d2000e00185ab000a001c004800d107e09e446b864b028e0b4c31b8005000e003441f8003001209e446b864b04ee20243e5846716e62902001c005000e0024006883f04f2235c32581470006029446a8a23111e1fac59d887f03fa00140038009001a20fc13c88d70f96288c3f5864b028e223c084800304120b8c36286791b421b043788907167621fc13b880910d622740528825012a141445c88d108020c6c18b85a70772355441781d4801b001c00287cb000a001c00686730fd61464007400d80e6001c002800f0006202400688c302122502006c007000a202400688d71362003c00182d308ce16b410287450d960b8c07e81a90a1a05144658b5906f613141ad8a8d199635840f7400d800a001c0068008801f00140038003014a2354007864b144615343f588c3167621fc0fe8005000e230c08487eb0412000c17186c50cf2368436086f1120e2cec43f886b113a02944128505012a234445c831b08020c5c24d85a71272333c58c400f800e) (ReplayFast.packedGroup 6 0x8e03b8051029202043c880b901fa01cc4138023059603fc42a811d109e170c225846b0a1e214c2f283a90756210c3aa884b080229da05cc0cd00ee1f4c08b812100a6067c3fc80a38a22213a03bc05102920204051884b077202e406780c700ee0bf421f85a301b501de06380cd019e0ee41ac8351018a174c21f80ed025201dc10381c8818b01cc41388550b86008c5f9855f05f2077a05cc0a300a21f4c0398827029202041de80b9005a21542e18bf305f214440ef884e805b01cc367802c81731f4c039808105ee00b442582fd05ee0ee41ac8351029202e42d184c5026a10fc2af8d2c805b178401640b9909624a442b82fd05ee0ee41a88073104e0524040851910a6023459082bb01a620341828031165205041d240a380a21f4c0398827029202043c883d30756035c2628647004221542e1846b05ee036c04680c501a600c40e1813702ae14644298b21101a028c05c8221012603ec11980530d0e2ca40b640db819a045c0908053033e33ba06bc069109d031621a84368173209c406822107560a141648a2f0bfa1a9c62b8686811b10ec21e85a8804703340e88023039d01a628887d280a3052429e805100d20084427854719b22152034c0d1086210bc10381ce80a314f40a483bd0142014442a8547109e1734046806900c60ddc1ad40a1826a132c525835a80d313140398149011a013403180c500d1023655687da80d30d6c41b8a4b0046034a031c63f034a07a40e78031043901463e980730292020436780b90bf217442e9814717261f6c5258023809a01dc046401f804614f400c8a2310a6008400f4023810200643c880991446214c0ba8073104e210401188550b86018c42784c51a0e20342d682210e721cec55388fd02e2014442b80691252212c4bf80a105f20802050c6f1120e0eac049872f07ba138c119406985720082031ca230a1a214a028c03f04420a7455485ad089e1ce439d8907127e23f414d8cdf145e04040af81e316f21c1c382868b0ae61b6a011c08100321e4404c8a2310a605d4039882702921b3c05c8d07101a08842d687390e76241c49f88fd0536008c42b85c90202057c14e8cdf03c628bc03481c502c2064c5bc40238b9e2dcc00fc50d109d00660408099077a000c07087a9029200643d385cf0d9e2dcc08187a10a1a1e9200cc0190a7a020400180730f1e052400f878900462c8428c87a480471e242e182790a7a05243c6805100461a9c48885e680471e34110828713e606dc5488136803f00fc2e1827900061d9c51187a50bce1d2c3ab89070d5e1b2c683878d050e08840a28a79045e008c06b806303ae043a00cc081000601cc3c783bd01c21ea400c80a10f4e007c0fc8d070f1a008460189ee803f007c06d40a182921b3c05040db800602042ba408d833e014a00fc0190102000c0a483bd01c21ea4590801f0f4e173c30f86cf0bed007e00180730f1e1e341438789077a03843d48051039e034400f40518b8609e41108287032a036a00fc0730f1e170c3c682210f12070406480370062007c09b8aab0b4e06dc26587a102ee0d6c1d5808d09261e7200fc17302da087200cc081000601cc3c78149077a03843d481cb03a227fc0ca8131033e069409a80d106b6311c00f8019077217e43d382790b8601443c485190f4a0c443c682870442036e13386af033501462e182791336052400182591a0e1e943c685ad050e014204cc78b00061fc2028c0db0e89010e225854b17b10106170812700f900fe02888950a02014444a803f0a1a223201fc051112a00fc43680410a3a1f62020c03f051206240a98ac6807f08ec3ec8349068e0d0c0218041007e074c04c8165039908ee02885191129074e144888100a20c7c44a405180a2074c2d9405183a60a24440805111320a2c3cb828f0b6d074e144888104aa096c0e9408f876a023c0c4823a851302143dc41ff84aa0aec2da405183fe22540288349068e0d0c0218041007e13e42828b9b13261f620ffc50100a30144144889483a72114001879680a307fc44e805110da187c48581d28513014428b886c83ff0a240ff87d8851301444368517112a042c485862d108907fe028851b10d9074e28d87d880a307fc442831b064222041448317108a0e1c1c280830f2e06dc0e985ad00a21ce44a985a883ff0c5c422828906360c844408299037e0ed404181ff02810c8618b800510890c6e18b884506362204001879706920d1c1a18043008200fc0408bde863f0e1c1c2803a8637020c44e8349068e0d0c0218041007e1e5c18d82c311ca2f7a18dc317108a074c1444299881a0a640e9879685130c5c42288950216227464289a50f2e102c1444317862e28d444a431786920d1c1a18043008200fc28c850d0fb228ac5cd402f865200ba188c24701e90c3613e8bd680a30a6402842c7858e2382094c49f02510c1e24f849880fb12e403e4305896601f2181c4b700f90c0625a807c85ff12ec03e4125824a01f2093c12700f9045e08b807c8233046403e411b823601f217ec48900f90bde22c807c85e7115c03e42f187fa01f2172c41300f90b8e1d0807c85c30e8c03e42df892201f216dc48b00f90b66246807c85af119403e42d588c601f2168c39f00f90486090807c859f119c03e42c788c201f2162c41500f90b0e310807c858318c403e42bf8c52))))) (q (q (q (ReplayFast.packedGroup 6 0x7b2062c10b04d62022055c15d1075026e613809b0496262202dc8f907b50166216830680ab049408c8052807706dc0b28294800311dc02c813300aa00ec000877e80b301541e589e1138a024c2d680010e721bc40734037823a1eca000c4770b5a1ce449f860100b61bc409683d305ea1d0c38b873b12221d1435189070b7a145c151829d05260314032805901561134222800107ae19a4094852506321b5401b40019a620f6c11983b309ca0c6436986d70d6a018c34885270a42179c13f81b902c204ec00040c585460a9426f801280ab146409a805b0526015409c822712d61e44128878880ab04d4280805b05460a94149847707a616b439c87430e821bc449f87170df60bd46988055182a165c2e385c507b20314032851706321b4c03182cd06d632b2062c0c5018d015623b805b0b5a1ce43788d3107a60bd43a18717026a140415182a50526145c02a801308e604f202ac05b053a1bd42d687430e2e11dc02d858500b2015425284410b02161c2868285027e06542ea8270827f175402d87450d460a7414285fd0b5606e41af866d038a17541388a8d029e0684273406580ca129a09ecc9b018b0314166413588ee024c2d687390de20f7c18a890700b604b411981570a0224fc1ed8597182a15a40d3412d8b3e08ac1ed41298b2a138460a40ad8106270a02dca3d08ee241c378893f1346181c4e785970ad208bc1ec8157062a13940d3405980b2016c254406580ca1292055c4771a850176055805d0159049e40485ab0ca223bc05f411b850e0884536411182a6075207ec649023503465008a1d0f52000c51c8856815f0b142db40798112024c09f88a0805f09f413c80fa802b00bc2808015015e00bc03c87bd01fa034409385bb0221034645582d705ee034441885c30221049e09388ad002a02bc017807901fa22ac2de81118ff622ac2a585190fba23cc13e8110824f02bc03c87bd01fa06240178015024e21c428c87dd02a607640f284d706f2159429681dd0c2a0cbc19682df05fe04860908052824f145c01740fd803e03f2089c01f195101e6017810f015e054c113802f015e005428b8871004a1e6c0a981e50312135c1bc87fb0ef221741218251102e212403c88ab003e15440898b94805f02bc00a88a9024e205c0968849183e042c456813504b61e6c09481890b6205140a38ad91142024c017821f03320794111815706f2311c09e8c7f18ce24b2017c8a9025202bc0a38ad9114204b44248127021616c40a2813504b61e6c4568015183e205c18a8151050a0a1c017883082a324b41e786c0828f22a44858ab70fb9051607f8291041904d62d988a8812f0a1c04b890913f104b651988a8825304a428287dc8253242c454412791522c9c057411f803e17d2012c15304ae0594012400f82ea003a089c1130bed046e13d88f0822b0b542f9411388ba1ef2075c2910b7102be03688a9015e28cc42440af80da229408588ad015e1e6c13580ea815f229403688a9157625b405740eb8a221f72057c50f10e101ae1358d7d0f3501260aa81e4802b005445480490a7a01aa027c27904420a1c0754015809214f402788ad129e22ac2d08831002a02bc424827902aa0794590881704420a1c11382590fba03ae5268d24809f16ac027405f8236049c3dd877705d5012608988a9009222b4027c10b00e22122024c1131152013c4248255042a012440a87bc8093083c024404f809e044c4a788ab00be205c00385a101d620c202fc05f0227013c035c5190a1a14043ee81511149013e03588ab0aba15540278b94821b145c438406b821a22a403585a11062170c28c87dd11e609e4088ca2b10910436035890d102e043448587dc821b168441880af109203ae10489ee815f055419b406b80d6212403688a900e309544cd406b914a01ac15088ac80d7168441882790b86179c3ab86cb114a143402f8817050e3494003c7dd000e05f202fcb2d1151013e2e9805e809304543de403981822a342ef8039009203ac6654049807204343fd827d1156012408f80af01a50126455827500920b4c3cc8113024201c42838131009e04b42fb822700d604a2036c50d114901ae2d582bd038900e608687fb04ee20c413e88ab0baa09d40d6810d0ff609dc418827d1156175413a8131009e04b41ab822701020dfc01c806d00d60444094c5ab05a6063c131411f9996034c2368b94821b01cc41882791156266c0a486cf021a0446121810f8a321f72086c1b105a60b242e7850d067d03fe14882bb063903f616385f681f717fc3fd40ed85e60b541ad40e181061ea206fcc8504b609ba00ec2630fa616ac00e40db8a3222a2068c0af1729033e1628aba81430a442d8405d80ba0282066c5190fa500fe01f80de80f300fc03c40c7807e31da062c03f021902e601f88fe814300fc0884077807e2e42031c03f0db5014601f834c809b00fc3334037807e1b72016c16b0405008e28b87d6803f05342d18a030ba617441ad40198102026400c801f0fa601cc413814901020ef40288077004600b442a85c3006e2fcc17c811f014500de0a487d3004601dc28c8853164202e406280a1006e069403181ca806f01cc1ad87db006e0132062c7d301fe028a026c04d0eb502e63e983bd01a20b5c14181a509961fe40e781c9026e213c298852d02e6145442181fb02f5) (ReplayFast.packedGroup 6 0x48441d811b0f7e0ed41fd80b10282023c4f48cea823709e408d414f91b6040e1de861f129e216c081814f1a81017e0bf82a700be005415485b08243176c0bb405f8242017c00187b300be0062090c12104b6017c0acc0190f0d04860bf82a70b6a0b14090805f02fe0a9c00a801902b21e1a09dc13b109d056600187b280bf05fc153825500be05620bfc18102fe16ca0c0c5ab04b6019412a81811092095406d418184aa2b4a0bfc5ab02fe042c50085ab058205fc08580190f9505fe1608d3f0b56036c5698178824f042c093416382c613520bcc0bf1091047608587b281cf06c40734099823a026202fc05f013101ce0398098801f06c4007417784da0262061c0c3013105ce0d88c1e82e3086404c4045808a02620b6c2290131058e15c809882b72a9404c4159842a0262018c0310131055e0e1809882ab06c42b2414f8aaa02620a4c1b10ac5051e0d18098828b06c40d741298ab60262083c149013101de03b823481bf07dc0d940db80321eca059c0db0f4a243430f862d0165036e339844881671ea4048c0e30f21013628787948027266c04c40118a32056c06d804d04aa16dc2d982c101be0b4c00880b30302055c0098ab70a2210040a288a10e161d92009c0db009a09542d982c10b6e28dc00880b30302051c200801311ae22e422581288027056c06d804d04aa051c19185b3058200440c08159029e024c23b83ab01222bfc57a81070025053e06d804d04aa16dc0a384010a222ad4458414781b6013455a8cec828b22944568ab71822062410182950b7a15a460a88a081c305142d840df809a056c06d80b301be0954189813519d9037e02680db04aa3272032c0bf021623ba026c011014a056c059818102ae144428d8065026a0c54026810b108607344258093012a05ca026c85710fe025405f401181660044026816d01c10196465810b109d013606d801102b605e4288851b0f4202543ca401181be056c06d80b302b2055c00885110a3605c40a3804d0f4233b412f8a1a809b080c09a8569009a097c028cce90b6d013609a83150f261e6c3ca81db0f3a0eac0a78d1d08ee1e9c378892f162a1c443af85c90b8a171c3808607107601441528163009a110403241478582051c0aa85b082e3037c0b6c10b01a9037e0ad80db01661ea428880df1195055607f8291055208343ca85150f41053e1d585bd08ee2c520a3c25f0b65050e1d58093159e28ba06dc0db043504f6042814e8253024c6048a8a81b706040ad815702ea133409e835106b2036c2f0851b06aa21ec09481b10aca0082094c0990f8e06240aa84d703aa020417c81431151036e266813d0166235408588530302056c0ab81750a360d5406d88a9025211dc0a8857501260612094c8d3003e042c429829f0251036e46988d502160ef406d87c6827b06040ad8175027a22a428d8157099a0d5443d8147197e05b40104143828615d20b6c1570a5a069c18a87c701022c942ba414783120c240a684d6827b056c28d809510f502ce0ad813d0166146c43d8147012a22a40b0c00305f502ce0a3815b02ae04f40c48199062a06742fe818102fe05840b8861f0c1a05b42db825b00f2000c3d380b30a361e540e6879d02ee14f42a58049809202620bbc44b01ba17ac1168a5880f3056c2db825b02ae06240ce86090c1a06640b085fd030205fc0bb809500f21e6a0bbc189063a093455b4079821202544458079005e29920b6cce90b5e0c4c0b6879b111600bc28d810914ca01e4438417182b604f40ab81890332051c2d880b7002a05b667480030a361e54197814d0445058615380ff0b61052e0a58098828f04f40a383f102c2056c0ab8189033a06ec0cc83150302146c42181cd109605b4141830901aa024c0b8840b02e72bd44244171844608942db416d86a2178418a80d5012605b417c830b065e21242d883ab054e2a042258c590de505b6111802102aa15920b0c15b02ae06240ce81bb07e221542e7861f006a0a0c4fe87b2828f04f442981470f4a05461298bba829f2bd4454414782ae04f4266815b0a360d54049887b0312066418a8147150222a40a6898a828f055c09e84cd02b6146c1aa809303020ec209ec5110279009e0138098827b231c09e83f1109d04f64638ced0e3e22940018c850f4104ee00187a0815b1e7400188a080e3042c3e5402780e204ec013813d010a02b43e4844117e904f609e80710b56020c09fc00d0f1104f62d5807104d602b209dc5db03461c0c061407180e22b4a014c16b005104e60f9852d032d02e622585e480ef0a9403b80b911d104960c4819681bb03742f54121855216d208ec01f059e2dca08bc1170241036e042811d0fba212400a862d01b5047651c8848823317240c1409981320462073c1890aca1362053c4710609026607380990a32029a04cc0a5013228e43e640e9803e17da062c0e905d5029e40280e7014a031405386270239029e05380c5100a04944be82551776200451185110f9904d60c48280818b201406287f104aa16cc40240c581ce03143e6851b01ce201400187fb18be1fd2053c0e7026a1fc42f080a70216029404c87fb11ca1eb209aca35100904a617985f6824b04a44028125025b0b042d94129900a0954092c0e7014a047604c8119884a1fea073cd870f15029e4028807014e30ea063c3ab08ee)) (q (ReplayFast.packedGroup 6 0x33a035c817000e005c02780790a0a08cc04481ef019d012e01c87dd0d860c3428d879b190a21c201cc017009e16ac035400780da005c02780070a22229200bc017010e042a00bc0170d8a1cf412740179156005c41882a1114a0b4c06887dd009602641bd83570aae0d6c05181730012005c41888ab021600e46488a8c818f090c40b40a3802e03ea04cc153002a03b42f88d98809700542fe810b0b560b4c0e240178216005c13b800905a616ac00a88ab00da17f40e28098802f042c14680171896038a00bc8ab0216005c3ee806d051a012c3b286cb05ba0024102809880970b4c14685c90c06012c2b4816d031200b410280a505ba060c36040178bfa005a043c5ab05a600542fe85e10c65021616c804e81030b4c0048085010204ea042c085114901de2d6823d0e71006e0a38274802f146400b821b0036005c06d80a28037003400b8ced00ae013c12a80ff146e1b3428888c9116222942de854b1531005e06d801700362ad4570401b802e085c02b8189029a2b1a00bc0570a32141406381071042004401388210f4a044408481891152013c0438017062a065a00bc0930f02219c540813d0df2006c00b86ad154201da084c10903ea07c40a68aaa8223062419184cd116a0d540fd81f50213079c2bf4107804214140f08505031204e4063851901b6214c0e3852d0afe0ac403f40c78a0a076c06d8ab50a0a212c0638291009e015c06d8849004e1e443b98933020604d40088093062a2a0437c864d0d5a08d415282a300b9031e55a80db1096009c3c88057109214140c48519009e031c42a8bbb048e040c5fc806110760a1449e8b231899031e22585bd08ee031c388874b094a162c05c40ff8582028207bc27b107502be05784d681df0bdc00440eb88ba0022071c02701c5036e02780d18a32042a02fc05f10a9033e4508093102d02fe0b2813681771f4c00187dc816f045c00440b58032210a056c0ad109502c61678008815304a45ca4037806e214a052c80d000a205a041c10b10a501d611084810e0a19fc03180bb0a4e2f22039c0750fa50146028825b0039014602b87dd0b56020c3e9800300e61e2405287e900a232143eb40a581061f4c2d5810b181e013a041c083012b2fdc027408380ae00342d5808310762eec3f18a370fd209ec28787d70d9a16dc63182908107015c3ee8337025e04ac5dd87e304921f3c2d980270f1218b416087e909f2143c07887d7052a1f7a00ec5ab048e095400e87d3027e013a039c7e70216000c02780830f1101463f3850f0fc60e5c225800d00061e24039896700a1023e22585ea80eb000c322407180021f7a027c04f01a206a2032c1230011013e50f80a5009e019442b4057810a0022027c8d504aa03443f58bbb148d00ce16081fe804f0204004c02700121f1c28c87ab00661ef400487c70a1a145c3e181110f6d010e2d680430e7500ce01987b300121f1c28c8a390f5500ce00187870d1a00246b34027801214043e34009804e00242d94027804e1f242d5862d0c3e013a013c00900661f0c02b85b300e2009c3de831301dd009e00485b300e2189c3d980270f56000c3c38c85159501c601987c300ae00242db85b300e20624006854b004e1eac3e585bd00ea1ef405c874b018e35bc3df4075862604d2038c2a705220aa407f821280af009c28287aa809f04743e54033804e14443d5400984b6009c3d580a9006601c43c3804f00121ef400180568013062405b821f03ba088c00480f6809f00cc0388787004e1eac31387b300061ef404a8aca806701c43c380270f56003412a87b300061ef404787c909fe1f0c0278c5f00ea0c2c1538187006602c2027c027009e1eaa047c0270f56187c62f804e80e316ac3e5810b00af09543d940278b56009c130825d0f0e1ecc1358070804f023c3e185ab004e1ecc08587cb04d61e1c28780570f6d020e15380ce804f023c3e18083058203ac0134083811e020c3db850f0f85020e05f80db016a32743d787bd0d9a2fdc50d87cb01061e1a06dc08f09f21f0a05fca370f91023e0478153066d02be17c82aa811f16ac3d9810b0f9609ac3c3834f04c202bc50d8945181e1edc18e87bd0f920e5c225800d00e709f4102854b0bd61d4c28186fb18ba049202fc7a7000622aa00cc795000621c2006c05f1466003402f801500321ecc006805f002a0064006805f002a000c329878680bf0034009825b04aa023c05f861f001a004c123825b04aa040c12c805f0b56036c45588490fba042410480731142024c08d845f10760a142ed815a80e7017c0068013048e095411280bf0c3e036c45582590fba2124104810904b6040c2d587bd00e620ec4f48245114a0624494816281b7004c12a800301b502fe006801304b609542d580bf01b605e2081c80d102e000c3c6408f82b21e6a041c0f10f7d009e28787b6801b003412a8012801b2b4c00685ab024d003604185ab010a05042d5808f0242009c41d8103001a041c0b187c90f0e017c34c89e90f5500360478121001a009e2ed80270b5100362d5813f02060032013c5a501850036013800c828309ac3c341218bb20eda047c00d098a004c12c875c809f08fc3db40278f9220ec02787ae801b00341238083036e05bc1058237049a182c4ad400d829e178402f802700be053c2d580850f5e020c3c38109001a) (ReplayFast.packedGroup 6 0x7c08980cd8bee03ac1ad40718146042a000c05700e20004026c04b000a0332000c057009604240528001000a212c0268517108504fe28c87ce827b013409d4071947204f428c8070827b28e409e804d004504f651c813b0045043e02b810e8213029c084404d836e013209dc1b7037e087c084407180e21f3a085c169021504de05e80d106b5043609b808d02ae0022011c519004500a612180288027043400940398072004a057c0af002504be0b6801282570544009407980f2004a014c02900250386070801281cf039c00941138226004a00fc01f0025047e08f8012809301240094125852e004a085c203002500d601a801282130794009410783fa004a080c1cd0025011602280128043008400940f9958e004a040c08106a903b64c6801281bf2eec00940d7932a004a06ac37b002503462a880128197135c00940c3829a004a05ec557002502e626a80128157136400940a782a6004a045c30900250206266801280ff0a141568a7105c2029a03ec5df018501d6132829b1396057c080808b00e901de085812a802704ec0094073879e0c5403b4059888203ec07780cb199e041a026c1fb02420a540fa80ec80270204009810b0256144400a4037810e0502019c18b018a067200cc42d01bd004e09e813b0026005651c8134802704ec009812b01ae05d4511848e8027004c03989ad00270204289812b01ae0204289805701aa00dc009851b002a022417d40158c96005404085f719ca17d401981490a5e009c00c80d1009e13fc07c81fb00b1004e01b8013004e02ca009c00d004e098c0094037809a035c01b8014809b020428889ac806f01a401b40338bea33942968148802b04bc05e8015006604bc06780b8802b04bc12880148067005409780cf015608441288108802b04ec00a401780fe0314068401580ae04bc0678015002e334412a8820802b04fc0978081002a14443f34015819e00540328255004e00cc09282ed0b6a20ec1428291009a143c43e404d84f60134287803d10e501060428065019e0bc4020807d060202a416880ef01b6050603f8cbe827f00343f3813d8a22020209cc00d05f504be02b8139004e0204025812f0a1a000c3d280c7121504ee286808082730204286812a826b01443f3412f804e04bc039878881af000c06b412f8102144c013812b01ae000c6af412d8c96009404a412b80d2214a094c05d0185049e0518054824b0194067809f05d9048e04f8270824314bc29681fa823b02a406d40bd853e192c04ac0b10bed020604a88c70102213c05e8251023902f604a88c70a32260c3f1405384d202f4029411d8a321f8a04ac081109e095404a812c81730194176409580ae02044278255114a025408e88c914461f8c006854b0102213c12a85bd01721d44376851b10ee1b345fd88b0823b020451a884e8137021406d40178136005a08dc51710fa14643f4850d119214040c4811b12ca054c26b898b00be09440c883310331046e280851902ca1fa2003c003000d045e042804e822302440018aa910a9043626b8335158d042603282ee815302ac0548052820f32fc5548b9881ef03dc46940e98006015c003403180620022061c1470186030413a40d780ae012a034c0691665006e00d85a880d3035c034884e81af2c9c06b8069029a213a034ca2300d1035e51180d7101a042406a83bd03ca088c17c8379061e03a40838315037e212c0498a8117de1bca083c189001a041c0cb8a550a5a0552074c379061e062400685b1065e065c29680e902a904262828a230fa5037e02780df01b503a600f80e919ca044c0758282820f06240cc819703ea079c07640ff862a06fc256884a805f0a8c01740d38a0a0072004c0d3001103ee16b8008806300c400440cb81960022060c0c1001103260648008817b02f400440ed8bfa15fa071c5fd0939013e30a804e81b7186402740d18c2e013a067c2bf009d031e153804e818b06ec02740ab856e013a054c2b5009d028e0de804e813f0abc027409b8566013a04cc623009d022630f804e810f1764027407f8bae013a02ec5db009d00be5a4805c805300bc01440798296058a036c00d130d00e62e8803880230bcc008401d84b20072035c06f02cd019e00280068097001c42440398aa22c72017c09b04620f4c18e402d85b6013a012c2c3009d005e120807f018a08e2008c29f1615003e1bc8154800f00444548501005a001c017800f002d006e5918272802f0624025808d0035003e00888a9021e005c0278007005a00e400a802f00ce003c012879a80cf06242d4829700d62c8c62682750c1e04c40ce402f807200b400888a9000e005c0278831005e22ac0b8829700d6228403686c1120e14643ee8153004a1e6c03380c7044d01b613b8017009e0054161888702f901ae0df81dd172a0ee45a6402f802222a44188007005e19242e185e702ba14f4024404b8296079402280a88073004408688a8805b005c027801105a6176c00a86091152001c00f88ab0bae17645ca8831007221c40f5853d025229740b987570d960f5440b802d021d00e600885171151004600b85ab002225a400a4011801a005c008888b0029004601c87dd156e012c4888017009e16ac008809f0155004640b827d00721f740258c850f3632243608907002a152c48885e70b32004403582330802))) (q (q (ReplayFast.packedGroup 5 0x9a413a8273196201bc098822701ce0c3c17482f906460c0c00980808017001451c8082800b00040058005025900fe012801f05e600b41808127009d00e60628033026200e2018c031023d0016000800b0056001402b804c800b0004005812f02120344002802500e200c40a280a7036e02fa018cda705e604da002c001001600ac02b80a5009600140db85ad0e7200c408c88268063029c02b81b7006203e201dc01f017a0452018c125003e02c406a8da70bf20d6c06082730d7e0632015c29f003e0252011c0cf00ae06dc02e809f0136006a005c11b004e0004005802b01d6008c017854b01fa012448e402f80ca033c0db8079011a021c01680ef00620472015c001001604240db80a701960de40158155018a0632015c071016e04240db80a701960de4022835b01de042405381b702ca0432005c00b0235004e1d5809308e2016c4bf400b801604fc000800b01da043c28c80c30faa00ac02b854b00ca06dc05c80cb06f205542d6803f15521ce43e88441127e089c06c8681013a03e4170807f05ce0324009807a805706dc06180450172032c29e8379004e14642de84190faa2ce43c487d1084616b45548739089e241c357893f00e9002e00580571472019c42a400b8002015c51c80a500ae012c2de8109014e06dc06583790a7a00ac0138045001602441ad8111108216b4211844f0e72241c357893f00ea01f4413402b814e015c0db80f900ae012c084853d16c609f46be8091005600ec425402b8b5a1d143268739012604cc039847f005d0006030802b0002015c4548043003e02642fb811317150186000808314721f9c5688001010600ac410812b0f4a04f445a8bf900c220ec1428c4d0182035c010402b8002015c454802b00870584429402b800228e43f38ad100ae0004454804311a600ac00788b5009220ec07b8bb0801f06dc0fd813b0186031400780ca8093015c0db805d013e048c00d8131020100ae00080c300ae22a40db8049019614f417c8bf3025200aa021c0011472234c00087e715a20004021812b0f49010e2de80011042015c45481b701e222d409d80c30a7a03cc06540018002010c07280ed804e03ae13180de81cb015c0ba80eb01ca040a075c057036e029c06582f9025e012c2d687390e8a1cec37886cb11fa145c075800311b235f43c7896f127903ae6be88430f22015c02580ff02ca041a021c0010186009c02b804b036e03b402f40018002010c04c8a3901d6008a021ca390046043c2d6873b11fa042c02180c3036e02e406582f906f205544bf8121116d042e2d6873b11fa06dc0618049019614f417c811b08962a0c55340eb824a) (ReplayFast.packedGroup 4 0x2ec3c4400180ae000400288a900160024012803b002200c442980030f4a004c00b8039197d005e012803b003e0bcc01680db009e23dc05183a500aa0c0a009c0010012002c012801f000a0b9401f80128013001402b88a90086009c00287a50002002c0678057036e00ac00b800901f600dc65f80c50066045c0bd40098002002c0118065019e015c0108085083e0bfc0358105001100860db8001001600ac03280cf000a0c0c010803706e60dbc06180aa802f06dc000800b00560014011883b00ca208406788d300ae22a4020802f116a03dc01e8285002e0bb465f808b044a032a015c065019e021c01680ef01b60c0c054806f011a0022010c00b0002033c002804f01b60c0c06280a905c632fa005c0050002020c015800a80230a7c00f80110027035c2fa400b804e001400587e715a20014410801310760a7411087a500ae22a4010813d116a11f4602402186460014410801310760a7411087a511a616f402b88a910ce04f445a8a2f02861a9c354831912221d7c3698bbd036a018a009c00500161f9c56881b70026022c06180ca80270014469806d0106004c2a5800100ca04f465f85dd0356014c02382e101c6008434080c3044e016417483028027001404187a50bbe0d641a88057000a22a4410800100ca03bc03680c10012)) (q (ReplayFast.packedGroup 3 0x3a4006c001000601a428088528017000c000850100ed002600083590031000e0008003000b140400040038a0a0052000c0010b56000c00f800500ee022401a80390199000e0018001048e037a001c0010b56015c00180e1018e0b0403b4003804e000402b8009000a01a4025800315e6014400e89828013000402b800d0b5606dc002806900ee012c02f810304fa112c2a58009026a003c06e89f1050a20ec02e801a80130004006827d0a96112c2f587510dda06dc05380ae800b000412a80de8003001402b88a90086002c0004005804e015c000800900161464002400b81862e3a004c16b0052090c08080f4800b) (q (ReplayFast.packedGroup 2 0x1c3d280c70142242c20b40038006015c004801100bd00260018001001a001402b800700161e94007801f011202cc48581030f12025c41d811f1b4e002409b40118006000402b80110a0602d2008c0030002015c0258005001a001c007827d0a96023c3a886ed0f4a295c1d580ad01a61b32007c0050272) (ReplayFast.packedGroup 0 0x13800100160034002800300ae)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  intro h14 h28 h44 h52 h56 h58 h59 h64 h74 h81 h90 h94 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u17 := (R u81 Z811 81)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u81 Z1270 81) 90) 121)
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4011,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1193,Z2257,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4114,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R (R Z1525 u14 14) u26 26),Z2404,Z3445⟩,⟨Z765,Z1730,(R u56 (R u52 Z2652 52) 56),Z3746⟩,⟨(R u52 Z980 52),Z1957,(R u56 (R u52 Z2860 52) 56),Z3933⟩⟩,⟨⟨⟨Z164,Z4047,Z164,Z164⟩,(R u57 Z1248 57),Z2275,Z3293⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4132,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,Z1569,Z2437,Z3530⟩,⟨Z799,(R (R Z1817 u67 67) u97 97),(R u37 Z2703 37),Z3801⟩,⟨Z1051,Z2052,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3954⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4065,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u90 Z1421 90),Z2329,Z3322⟩,⟨⟨Z635,Z4151,Z635,Z635⟩,Z1595,(R u121 Z2516 121),Z3614⟩,⟨(R (R Z888 u17 17) u26 26),(R Z1870 u116 116),(R u56 Z2757 56),Z3862⟩,⟨Z1105,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z3111 57),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4089,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1440,Z2367,Z3385⟩,⟨(R u7 Z720 7),(R Z1630 u64 64),Z2606,Z3670⟩,⟨(R Z940 u17 17),(R u37 Z1907 37),(R Z2801 u120 120),Z3884⟩,⟨(R u7 Z1146 7),Z2197,Z3158,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4016,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u56 Z1200 56),Z2261,Z3239⟩,⟨⟨Z493,Z4118,Z493,Z493⟩,Z1555,Z2409,Z3491⟩,⟨Z777,Z1750,(R u52 Z2656 52),Z3754⟩,⟨Z1004,(R u37 (R u7 Z1974 7) 37),(R u56 Z2869 56),Z3940⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4051,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1341,(R u37 Z2291 37),Z3300⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4137,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1580,(R (R Z2460 u44 44) u64 64),Z3575⟩,⟨Z809,(R u52 Z1824 52),(R u37 Z2719 37),Z3828⟩,⟨(R u81 Z1060 81),Z2064,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3959⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4070,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1427,Z2340,Z3331⟩,⟨⟨(R u74 Z683 74),Z4156,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1601,(R u121 (R u81 Z2529 81) 121),Z3618⟩,⟨(R u90 (R u81 Z895 81) 90),(R u37 Z1880 37),(R u56 Z2767 56),Z3868⟩,⟨(R Z1123 u94 94),Z2145,(R u57 Z3118 57),(R Z3978 u14 14)⟩⟩,⟨⟨⟨Z360,Z4099,Z360,Z360⟩,Z1470,Z2372,Z3395⟩,⟨(R u71 Z736 71),Z1639,Z2632,Z3707⟩,⟨Z950,(R u37 Z1912 37),Z2806,(R Z3897 u14 14)⟩,⟨(R u71 Z1161 71),Z2207,(R (R Z3181 u58 58) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4038,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1213,Z2266,Z3247⟩,⟨⟨Z500,Z4122,Z500,Z500⟩,Z1559,Z2418,Z3506⟩,⟨(R Z782 u14 14),(R (R Z1762 u66 66) u97 97),(R u56 (R u52 Z2660 52) 56),Z3758⟩,⟨(R Z1020 u116 116),(R u101 (R u71 Z2000 71) 101),(R u56 (R u52 Z2878 52) 56),Z3945⟩⟩,⟨⟨⟨Z287,Z4056,Z287,Z287⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2310 101),Z3309⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4141,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,Z1584,Z2471,Z3591⟩,⟨(R u81 (R u65 Z849 65) 81),Z1848,(R u101 Z2734 101),Z3835⟩,⟨Z1076,(R u57 Z2076 57),(R (R (R Z3099 u116 116) u122 122) u123 123),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4074,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u90 Z1431 90),(R Z2351 u14 14),Z3351⟩,⟨⟨(R u74 Z696 74),Z4161,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1605,(R Z2566 u58 58),Z3635⟩,⟨Z903,(R u101 Z1891 101),Z2784,Z3876⟩,⟨(R Z1128 u94 94),(R Z2164 u122 122),(R u121 Z3136 121),Z3983⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4105,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1495 u89 89) u94 94),Z2382,Z3427⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),(R (R Z2642 u116 116) u123 123),Z3716⟩,⟨Z961,(R u101 Z1933 101),(R u56 Z2815 56),Z3907⟩,⟨(R u71 Z1171 71),(R Z2220 u123 123),Z3198,Z4002⟩⟩⟩,⟨⟨⟨⟨Z156,Z4042,Z156,Z156⟩,(R Z1230 u120 120),Z2270,(R Z3260 u123 123)⟩,⟨⟨Z519,Z4128,Z519,Z519⟩,Z1564,Z2430,Z3522⟩,⟨Z791,Z1788,(R u56 (R u52 Z2665 52) 56),Z3763⟩,⟨(R (R Z1044 u5 5) u17 17),Z2029,(R u57 Z2925 57),Z3950⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4060,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1390 u89 89) u123 123),(R u101 Z2317 101),(R Z3316 u120 120)⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z4146,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,Z1590,Z2486,Z3604⟩,⟨Z864,Z1866,(R u101 Z2745 101),Z3858⟩,⟨Z1099,(R u121 Z2102 121),(R (R Z3104 u116 116) u122 122),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4079,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u90 Z1435 90),Z2359,Z3375⟩,⟨(R u7 Z710 7),Z1614,(R Z2592 u122 122),Z3661⟩,⟨Z922,(R u101 Z1901 101),Z2797,Z3880⟩,⟨(R u7 Z1137 7),(R (R Z2191 u44 44) u59 59),(R u121 Z3143 121),Z3988⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4109,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1504,Z2389,Z3434⟩,⟨(R u71 Z751 71),Z1712,(R u56 (R u52 Z2648 52) 56),Z3724⟩,⟨Z973,(R u101 Z1937 101),Z2847,Z3921⟩,⟨Z1182,Z2251,(R (R Z3209 u94 94) u122 122),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4012,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1196,Z2258,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4115,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R (R Z1526 u14 14) u26 26),Z2406,Z3446⟩,⟨Z768,Z1732,(R u56 (R u52 Z2653 52) 56),Z3750⟩,⟨Z982,(R u37 (R u7 Z1962 7) 37),(R u56 Z2862 56),Z3935⟩⟩,⟨⟨⟨Z186,Z4048,Z186,Z186⟩,(R u57 Z1251 57),Z2276,Z3294⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z4133,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,Z1571,Z2439,Z3534⟩,⟨Z800,Z1818,(R u37 Z2710 37),Z3823⟩,⟨(R u81 Z1054 81),Z2055,(R u121 Z2939 121),Z3955⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4067,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u90 Z1422 90),Z2330,Z3324⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4152,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1597,(R u121 Z2519 121),Z3615⟩,⟨(R u81 Z891 81),(R u37 Z1873 37),Z2758,Z3863⟩,⟨Z1112,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z3112 57),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4091,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1445,Z2369,Z3386⟩,⟨(R u7 Z722 7),(R (R Z1631 u28 28) u64 64),Z2610,Z3689⟩,⟨(R u81 Z945 81),(R u37 Z1909 37),(R Z2802 u120 120),Z3885⟩,⟨(R u7 Z1148 7),Z2198,Z3178,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4034,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u56 Z1202 56),Z2263,Z3241⟩,⟨⟨Z496,Z4119,Z496,Z496⟩,Z1556,Z2411,Z3501⟩,⟨Z778,Z1752,(R u52 Z2657 52),Z3755⟩,⟨Z1017,(R u101 (R u71 Z1988 71) 101),(R u56 (R u52 Z2871 52) 56),Z3941⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4053,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1353,Z2299,Z3302⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4138,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1581,(R (R Z2461 u44 44) u64 64),Z3578⟩,⟨(R u81 (R u65 Z840 65) 81),(R u52 Z1830 52),Z2722,Z3829⟩,⟨Z1064,(R u57 Z2067 57),Z3052,(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4071,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1428,Z2341,Z3333⟩,⟨⟨(R u74 Z685 74),Z4157,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1602,(R u121 (R u81 Z2532 81) 121),Z3619⟩,⟨(R u81 Z897 81),(R u37 Z1885 37),(R u56 Z2768 56),Z3873⟩,⟨(R Z1124 u94 94),(R u74 Z2152 74),(R u57 Z3123 57),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4101,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1473,Z2374,Z3401⟩,⟨(R u71 Z739 71),(R Z1654 u94 94),Z2636,Z3708⟩,⟨Z952,(R u37 Z1913 37),(R u56 Z2808 56),Z3899⟩,⟨(R u71 Z1163 71),Z2211,(R (R Z3184 u58 58) u64 64),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4039,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1220,Z2267,Z3257⟩,⟨⟨Z503,Z4123,Z503,Z503⟩,Z1560,Z2420,Z3510⟩,⟨Z785,(R (R Z1763 u66 66) u97 97),(R u52 Z2662 52),Z3759⟩,⟨(R Z1021 u116 116),Z2011,(R (R u56 Z2883 56) u64 64),Z3946⟩⟩,⟨⟨⟨Z288,Z4057,Z288,Z288⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2311 101),(R Z3312 u120 120)⟩,⟨⟨(R u74 Z576 74),Z4142,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1586,Z2483,Z3596⟩,⟨(R u81 (R u65 Z853 65) 81),Z1853,(R u101 Z2736 101),Z3837⟩,⟨Z1080,(R u57 Z2080 57),(R (R (R Z3100 u116 116) u122 122) u123 123),(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4076,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u90 Z1432 90),(R Z2353 u14 14),Z3353⟩,⟨⟨(R Z702 u94 94),Z4165,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1606,(R (R Z2588 u116 116) u122 122),Z3644⟩,⟨(R u90 Z905 90),(R u101 Z1892 101),Z2786,Z3877⟩,⟨Z1129,Z2170,(R u121 Z3137 121),Z3984⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4106,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1496 u89 89) u94 94),Z2383,Z3430⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),(R (R Z2644 u116 116) u123 123),Z3718⟩,⟨(R Z968 u67 67),(R u101 Z1934 101),Z2817,Z3909⟩,⟨(R u71 Z1172 71),(R Z2221 u123 123),(R Z3205 u122 122),Z4003⟩⟩⟩,⟨⟨⟨⟨Z158,Z4043,Z158,Z158⟩,(R Z1231 u120 120),Z2271,(R Z3262 u123 123)⟩,⟨⟨Z529,Z4129,Z529,Z529⟩,Z1565,Z2432,Z3524⟩,⟨Z794,Z1799,(R u56 (R u52 Z2666 52) 56),Z3764⟩,⟨(R (R Z1046 u5 5) u17 17),(R u56 Z2031 56),(R u57 Z2926 57),Z3951⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4062,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1391 u89 89) u123 123),(R u101 Z2320 101),Z3318⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4147,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1591,Z2487,Z3610⟩,⟨Z876,(R Z1867 u116 116),Z2748,Z3859⟩,⟨Z1100,(R (R Z2112 u73 73) u97 97),Z3105,(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4082,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u90 Z1436 90),Z2361,Z3380⟩,⟨(R u7 Z713 7),(R Z1627 u28 28),(R (R Z2593 u116 116) u122 122),Z3663⟩,⟨Z926,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2798,Z3881⟩,⟨(R u7 Z1139 7),(R (R Z2193 u44 44) u59 59),(R u121 Z3144 121),Z3989⟩⟩,⟨⟨⟨Z386,Z4111,Z386,Z386⟩,Z1509,Z2392,Z3437⟩,⟨Z754,Z1723,(R u52 Z2649 52),Z3733⟩,⟨(R u52 Z974 52),(R u101 Z1938 101),Z2850,Z3923⟩,⟨Z1184,Z2252,(R (R Z3210 u94 94) u122 122),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4014,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u56 Z1197 56),Z2259,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4116,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1553,Z2407,Z3449⟩,⟨Z775,Z1735,(R u56 (R u52 Z2654 52) 56),Z3752⟩,⟨(R Z991 u28 28),(R u37 (R u7 Z1971 7) 37),(R u56 (R u52 Z2865 52) 56),Z3937⟩⟩,⟨⟨⟨Z187,Z4049,Z187,Z187⟩,(R u90 (R u74 Z1328 74) 90),(R u37 Z2278 37),Z3296⟩,⟨⟨Z546,Z4134,Z546,Z546⟩,Z1572,(R (R Z2456 u44 44) u64 64),Z3572⟩,⟨Z802,Z1819,(R u37 Z2712 37),Z3826⟩,⟨(R u81 Z1056 81),(R Z2060 u120 120),(R u121 Z2940 121),Z3957⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4068,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u90 Z1423 90),Z2332,Z3327⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4153,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1598,(R u121 (R u81 Z2523 81) 121),Z3616⟩,⟨(R u90 (R u81 Z892 81) 90),(R u37 Z1875 37),Z2762,Z3864⟩,⟨Z1115,(R (R Z2142 u10 10) u58 58),(R u57 Z3116 57),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4093,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1447,Z2370,Z3388⟩,⟨(R u7 Z723 7),(R (R Z1632 u28 28) u64 64),Z2613,Z3690⟩,⟨(R u81 Z947 81),(R u37 Z1910 37),(R Z2803 u120 120),Z3886⟩,⟨(R u7 Z1149 7),Z2203,(R (R Z3179 u58 58) u64 64),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4035,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1209,Z2264,Z3245⟩,⟨⟨Z497,Z4120,Z497,Z497⟩,Z1557,Z2414,Z3503⟩,⟨(R Z779 u14 14),Z1755,(R u56 (R u52 Z2658 52) 56),Z3756⟩,⟨(R Z1018 u116 116),(R u101 (R u71 Z1997 71) 101),(R u56 (R u52 Z2872 52) 56),Z3943⟩⟩,⟨⟨⟨Z247,Z4054,Z247,Z247⟩,Z1358,(R u101 Z2304 101),Z3303⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4139,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1582,Z2464,Z3579⟩,⟨(R u81 (R u65 Z843 65) 81),Z1845,(R u101 Z2729 101),Z3830⟩,⟨(R u81 Z1067 81),(R u57 Z2070 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4072,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1429,Z2343,Z3339⟩,⟨⟨(R u74 Z689 74),Z4159,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1603,Z2541,Z3620⟩,⟨(R u90 (R u81 Z899 81) 90),(R u37 (R Z1888 u5 5) 37),Z2771,Z3874⟩,⟨(R Z1126 u94 94),(R u74 Z2156 74),(R u57 Z3124 57),Z3980⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4103,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1487,Z2375,Z3424⟩,⟨(R u71 Z740 71),(R Z1655 u94 94),Z2639,Z3710⟩,⟨(R u81 Z956 81),(R u37 Z1914 37),(R u56 Z2810 56),Z3901⟩,⟨(R u71 Z1165 71),(R Z2217 u123 123),Z3186,Z4000⟩⟩⟩,⟨⟨⟨⟨Z141,Z4040,Z141,Z141⟩,Z1222,Z2268,(R Z3258 u123 123)⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,Z1562,Z2424,Z3515⟩,⟨Z787,Z1765,(R u52 Z2663 52),Z3760⟩,⟨Z1023,(R u56 Z2025 56),(R u57 Z2923 57),Z3948⟩⟩,⟨⟨⟨Z289,Z4058,Z289,Z289⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2313 101),(R Z3314 u120 120)⟩,⟨⟨Z581,Z4144,Z581,Z581⟩,Z1588,Z2484,Z3599⟩,⟨(R u81 (R u65 Z856 65) 81),Z1859,(R u101 Z2738 101),Z3841⟩,⟨Z1087,(R u121 Z2093 121),(R (R Z3101 u122 122) u123 123),(R Z3966 u14 14)⟩⟩,⟨⟨⟨Z334,Z4077,Z334,Z334⟩,(R u90 Z1433 90),Z2356,Z3372⟩,⟨⟨Z705,Z4166,Z705,Z705⟩,Z1608,(R (R Z2589 u116 116) u122 122),Z3645⟩,⟨(R u90 Z908 90),(R u101 Z1895 101),Z2788,Z3878⟩,⟨(R u7 Z1132 7),Z2183,(R u121 Z3138 121),Z3985⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4107,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1498 u89 89) u94 94),Z2385,Z3432⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1677 1) 37),(R (R Z2645 u116 116) u123 123),Z3719⟩,⟨Z970,(R u101 Z1935 101),Z2821,Z3915⟩,⟨(R u71 Z1174 71),(R Z2222 u123 123),(R (R Z3206 u94 94) u122 122),Z4005⟩⟩⟩,⟨⟨⟨⟨Z159,Z4044,Z159,Z159⟩,(R Z1233 u120 120),Z2272,(R Z3263 u123 123)⟩,⟨⟨Z538,Z4130,Z538,Z538⟩,Z1566,Z2434,Z3527⟩,⟨Z795,(R (R Z1813 u67 67) u97 97),(R u52 Z2667 52),Z3776⟩,⟨(R (R Z1049 u5 5) u17 17),Z2033,(R u57 Z2927 57),Z3952⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4063,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1392 u123 123),(R u101 Z2322 101),Z3319⟩,⟨⟨Z628,Z4148,Z628,Z628⟩,Z1592,Z2488,Z3612⟩,⟨Z877,(R Z1868 u116 116),Z2753,Z3860⟩,⟨Z1101,Z2117,(R u57 Z3106 57),(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4085,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1438,Z2365,Z3382⟩,⟨(R u7 Z714 7),(R (R Z1628 u28 28) u64 64),Z2594,Z3665⟩,⟨Z935,Z1905,Z2799,Z3882⟩,⟨(R u7 Z1141 7),(R (R Z2194 u44 44) u59 59),(R u121 Z3149 121),Z3990⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4112,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1515,Z2394,Z3439⟩,⟨Z758,Z1726,(R u52 Z2650 52),Z3739⟩,⟨Z976,(R u101 Z1939 101),(R Z2855 u120 120),Z3925⟩,⟨Z1187,Z2254,Z3211,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z4015,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1199,Z2260,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u74 (R (R Z488 u66 66) u73 73) 74),Z4117,(R u74 (R (R Z488 u66 66) u73 73) 74),(R u74 (R (R Z488 u66 66) u73 73) 74)⟩,Z1554,Z2408,Z3469⟩,⟨Z776,Z1749,(R u52 Z2655 52),Z3753⟩,⟨Z1001,(R u37 (R u7 Z1973 7) 37),(R u56 (R u52 Z2866 52) 56),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4050,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R u37 Z2285 37),Z3297⟩,⟨⟨Z551,Z4135,Z551,Z551⟩,Z1579,(R (R Z2458 u44 44) u64 64),Z3574⟩,⟨Z804,(R u52 Z1821 52),(R u37 Z2716 37),Z3827⟩,⟨Z1058,(R Z2061 u120 120),(R u121 Z2942 121),Z3958⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4069,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u90 Z1424 90),Z2335,Z3328⟩,⟨⟨(R u74 Z679 74),Z4155,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1600,(R u121 Z2525 121),Z3617⟩,⟨(R u81 Z894 81),(R u37 Z1879 37),(R u56 Z2764 56),Z3866⟩,⟨Z1121,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u57 Z3117 57),(R Z3977 u14 14)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4097,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1469,Z2371,Z3390⟩,⟨(R u7 Z725 7),Z1637,(R Z2620 u59 59),Z3696⟩,⟨Z948,(R u37 Z1911 37),(R Z2805 u120 120),Z3895⟩,⟨(R u71 Z1158 71),Z2205,(R (R Z3180 u58 58) u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4036,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1210,Z2265,Z3246⟩,⟨⟨Z499,Z4121,Z499,Z499⟩,Z1558,Z2415,Z3505⟩,⟨(R Z780 u14 14),(R (R Z1760 u66 66) u97 97),(R u56 (R u52 Z2659 52) 56),Z3757⟩,⟨(R Z1019 u116 116),(R u101 (R u71 Z1999 71) 101),(R u56 Z2875 56),Z3944⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4055,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2307 101),Z3306⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4140,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1583,Z2469,Z3589⟩,⟨(R u81 (R u65 Z847 65) 81),Z1846,(R u101 Z2732 101),Z3833⟩,⟨(R Z1073 u69 69),(R u57 Z2074 57),Z3097,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4073,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1430,Z2346,Z3341⟩,⟨⟨(R u74 Z691 74),Z4160,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1604,(R u52 Z2557 52),Z3632⟩,⟨(R u90 Z901 90),(R u101 Z1889 101),Z2773,Z3875⟩,⟨(R Z1127 u94 94),(R u74 Z2161 74),(R u121 Z3132 121),Z3982⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4104,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1494 u89 89) u94 94),Z2377,Z3425⟩,⟨(R u71 Z742 71),(R Z1658 u94 94),(R (R Z2641 u116 116) u123 123),Z3715⟩,⟨(R u81 Z958 81),(R u101 Z1932 101),(R u56 Z2811 56),Z3905⟩,⟨(R u71 Z1169 71),(R Z2219 u123 123),Z3187,Z4001⟩⟩⟩,⟨⟨⟨⟨Z155,Z4041,Z155,Z155⟩,Z1225,Z2269,(R Z3259 u123 123)⟩,⟨⟨Z515,Z4127,Z515,Z515⟩,Z1563,Z2427,Z3519⟩,⟨Z788,Z1773,(R u56 (R u52 Z2664 52) 56),Z3762⟩,⟨Z1032,(R u56 Z2028 56),(R u57 Z2924 57),Z3949⟩⟩,⟨⟨⟨Z293,Z4059,Z293,Z293⟩,(R (R Z1389 u89 89) u123 123),(R u101 Z2316 101),(R Z3315 u120 120)⟩,⟨⟨Z599,Z4145,Z599,Z599⟩,Z1589,Z2485,Z3602⟩,⟨(R (R u81 Z859 81) u89 89),(R Z1865 u116 116),(R u101 Z2742 101),Z3854⟩,⟨Z1098,(R u121 Z2096 121),(R (R (R Z3102 u116 116) u122 122) u123 123),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4078,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u90 Z1434 90),Z2358,Z3373⟩,⟨⟨(R u7 Z707 7),Z4167,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1609,(R (R Z2591 u116 116) u122 122),Z3651⟩,⟨Z917,(R u101 Z1896 101),Z2796,Z3879⟩,⟨(R u7 Z1135 7),Z2185,(R u121 Z3142 121),Z3987⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4108,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1502,Z2388,Z3433⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1678 1) 37),(R Z2646 u123 123),Z3722⟩,⟨Z971,(R u101 Z1936 101),Z2843,Z3918⟩,⟨(R u71 Z1175 71),Z2250,(R (R Z3207 u94 94) u122 122),Z4006⟩⟩⟩,⟨⟨⟨⟨Z161,Z4045,Z161,Z161⟩,(R Z1234 u120 120),Z2273,Z3291⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4131,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,Z1568,Z2435,Z3528⟩,⟨Z798,(R (R Z1814 u67 67) u97 97),Z2700,Z3784⟩,⟨(R u81 Z1050 81),Z2048,(R u57 Z2928 57),Z3953⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4064,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1393 u89 89) u123 123),Z2325,Z3321⟩,⟨⟨Z629,Z4150,Z629,Z629⟩,Z1594,(R u57 Z2490 57),Z3613⟩,⟨Z883,(R Z1869 u116 116),(R u56 Z2755 56),Z3861⟩,⟨Z1102,(R (R Z2138 u44 44) u58 58),(R u57 Z3110 57),(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4087,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1439,Z2366,Z3384⟩,⟨(R u7 Z716 7),(R (R Z1629 u28 28) u64 64),(R u52 Z2600 52),Z3666⟩,⟨(R Z938 u17 17),(R u37 Z1906 37),(R Z2800 u120 120),Z3883⟩,⟨(R u7 Z1143 7),(R (R Z2195 u44 44) u59 59),(R u121 Z3150 121),Z3991⟩⟩,⟨⟨⟨(R Z410 u10 10),Z4113,(R Z410 u10 10),(R Z410 u10 10)⟩,(R (R Z1521 u14 14) u26 26),Z2401,Z3443⟩,⟨Z764,Z1729,(R u52 Z2651 52),Z3742⟩,⟨(R u52 Z977 52),(R u101 Z1941 101),(R Z2856 u120 120),Z3927⟩,⟨(R u56 Z1191 56),Z2255,Z3231,Z4010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
