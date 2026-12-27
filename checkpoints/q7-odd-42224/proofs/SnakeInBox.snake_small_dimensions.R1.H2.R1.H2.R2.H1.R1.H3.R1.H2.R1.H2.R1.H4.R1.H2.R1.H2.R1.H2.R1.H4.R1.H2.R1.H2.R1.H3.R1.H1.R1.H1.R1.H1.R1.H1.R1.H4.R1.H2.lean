import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2462517 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138549740404776) (lf 286725) (lf 286725)) (lf 129205167022243) (lf 1695943) (lf 8523833435)) (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (lf 3557187619) (lf 14967087323) (lf 3252619)) (node (lf 88521223397525) (lf 106115557138589) (lf 141302345490653) (lf 3277119)) (node (lf 24741763391493) (lf 112713432342661) (lf 8389500973) (lf 3383707))) (node (node (node (lf 2483200005) (lf 102266661453876) (lf 2483200005) (lf 2483200005)) (lf 130304812884133) (lf 6107603027) (lf 208915598884972)) (node (node (lf 7674638256168252833928) (lf 15436734566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103916265447589) (lf 53332555767837) (lf 3326221)) (node (lf 4228128799) (lf 69823350956079) (lf 1876069) (lf 3195211)) (node (lf 99517413531813) (lf 1646665) (lf 7449960495) (lf 16912449543))) (node (node (node (lf 22541666164741) (lf 13893058618) (lf 22541666164741) (lf 22541666164741)) (lf 12819243183) (lf 121510599237829) (lf 1153060609606779068)) (node (node (lf 46732801187861) (lf 139653278580836) (lf 46732801187861) (lf 46732801187861)) (lf 106115288703145) (lf 139103322218709) (lf 3326235)) (node (lf 53330676293657) (lf 1581121) (lf 843877) (lf 3277151)) (node (lf 11745435815) (lf 1794253) (lf 1657385143260282928) (lf 15435874328))) (node (node (node (lf 86321394720901) (lf 138551351017536) (lf 86321394720901) (lf 86321394720901)) (lf 4362477613) (lf 15101272277) (lf 1153061709118423230)) (node (lf 1261025489527668744) (lf 9224227824150620029098) (lf 12913153249393756454942) (lf 3375405)) (node (lf 11208532131) (lf 1597507) (lf 15906726115) (lf 3482023)) (node (lf 32438747504683) (lf 7315496973) (lf 1728691) (lf 126454307012636)))) (node (node (node (node (lf 9518817198302440767492) (lf 105564659515436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 53331750395977) (lf 17114833147)) (node (node (lf 2214731785) (lf 123158724870216) (lf 2214731785) (lf 2214731785)) (lf 12550840499) (lf 16846151899) (lf 3326211)) (node (lf 121506572230805) (lf 139101174472861) (lf 9445746397716005191840) (lf 3440961)) (node (lf 29140078338053) (lf 125908377247941) (lf 68726792233005) (lf 196615))) (node (node (node (lf 13221568645) (lf 109963242962996) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488486540) (lf 14698586323) (lf 208915598770268)) (node (node (lf 1220629) (lf 17047347326) (lf 1220629) (lf 1220629)) (lf 828761849185206420) (lf 68725718556749) (lf 3260687)) (node (lf 1318945) (lf 11732696719070832476190) (lf 129757741859012) (lf 3211601)) (node (lf 125906229469349) (lf 972891882211819716) (lf 69826438291503) (lf 11543085080))) (node (node (node (lf 79791760605864921497911300) (lf 126456320278586) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452267) (lf 990910679573217428) (lf 69826975096895)) (node (lf 117108525670533) (lf 1531963) (lf 139103053717709) (lf 3522845)) (node (lf 123705863938193) (lf 175926223028256) (lf 6912811049) (lf 3408225)) (node (lf 15503581351) (lf 1925315) (lf 1007715) (lf 94568469331996))) (node (node (node (lf 112711552868493) (lf 1597519) (lf 112711552868493) (lf 112711552868493)) (lf 4362477585) (lf 1777865) (lf 141304359002305)) (node (lf 50031738724379) (lf 9224227823600260169882) (lf 140202833862875) (lf 3522861)) (node (lf 11476983971) (lf 811075) (lf 16040943787) (lf 3252619)) (node (lf 58827831877675) (lf 14832738501) (lf 17248755897) (lf 98967321215016)))) (node (node (node (node (lf 13020446852) (lf 11543371820) (lf 13020446852) (lf 13020446852)) (lf 11068532859376786292748) (lf 53331750363153) (lf 17114816747)) (node (node (lf 5436219409) (lf 139651399532616) (lf 5436219409) (lf 5436219409)) (lf 12550824099) (lf 53332555817045) (lf 3514795)) (node (lf 121506840682637) (lf 139100905906333) (lf 7181459491) (lf 3547567)) (node (lf 88255274378863047984037892) (lf 7822338331541218279556) (lf 139104127590605) (lf 12080021511))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (lf 3288719403) (lf 1531274456545771588) (lf 139105067180253)) (node (node (lf 46732801122323) (lf 138552693194836) (lf 46732801122323) (lf 46732801122323)) (lf 1515687) (lf 105180088500219139439820828) (lf 3424537)) (node (lf 53330676293663) (lf 12953575599) (lf 129757741613220) (lf 3424597)) (node (lf 125905692565637) (lf 647245) (lf 1076488969238724782) (lf 548888))) (node (node (node (lf 92368641532036) (lf 13087801408) (lf 92368641532036) (lf 92368641532036)) (lf 1450033) (lf 14967054547) (lf 14093884496544902398014)) (node (lf 116558702747780) (lf 11585104749883086422042) (lf 9298167940976811344076) (lf 3178789)) (node (lf 123156108116112) (lf 141300197744801) (lf 598057) (lf 3539297)) (node (lf 2751766537) (lf 5436448837) (lf 811059) (lf 10469531676))) (node (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766697) (lf 15101272265) (lf 17249050817)) (node (lf 14631010459) (lf 139101174472891) (lf 1843297) (lf 3473717)) (node (lf 8338730055520019054755) (lf 1859779) (lf 8389501035) (lf 3375485)) (node (lf 10994736881380318601250) (lf 14832738445) (lf 1769656) (lf 13087604776)))) (node (node (node (node (lf 2483101701) (lf 125355869110316) (lf 2483101701) (lf 2483101701)) (lf 130304007577771) (lf 123709085556881) (lf 16846119099)) (node (node (lf 14026940553) (lf 15034081376) (lf 14026940553) (lf 14026940553)) (lf 169328347856916) (lf 51133398294557) (lf 3227913)) (node (lf 8117414157133615939724) (lf 1564735) (lf 15772475619) (lf 3342661)) (node (lf 125905424130211) (lf 1630279) (lf 1135037413930598604) (lf 14227767303))) (node (node (node (lf 73735) (lf 139650057355316) (lf 73735) (lf 73735)) (lf 7449468971) (lf 1531274456545656852) (lf 141304224522429)) (node (node (lf 29138736029701) (lf 138553498501216) (lf 29138736029701) (lf 29138736029701)) (lf 1515701) (lf 139103053766869) (lf 3162395)) (node (lf 53328528777233) (lf 17114325179) (lf 130857387704486) (lf 3490139)) (node (lf 8412526040113757855876) (lf 876623) (lf 7449976881) (lf 1695768))) (node (node (node (lf 24740957888517) (lf 116561118134336) (lf 24740957888517) (lf 24740957888517)) (lf 35737416605737) (lf 1777863) (lf 141304358985919)) (node (lf 1261025489527668744) (lf 138001528610971) (lf 9298167940976408625308) (lf 3522857)) (node (lf 2885984291) (lf 9445602264933595545776) (lf 7449960491) (lf 3457387)) (node (lf 828755251310133384) (lf 7315497029) (lf 2056403) (lf 13892812828))) (node (node (node (lf 647215) (lf 15436636262) (lf 647215) (lf 647215)) (lf 864788446912544912) (lf 6241869851) (lf 3162371)) (node (lf 10477894764999764770828) (lf 103916399599773) (lf 1585320401457348640) (lf 3391803)) (node (lf 29140078338083) (lf 46734143692805) (lf 68726792478765) (lf 3473789)) (node (lf 102815948431523) (lf 647239) (lf 8389615723) (lf 116559507521576))))) (node (node (node (node (node (lf 548869) (lf 139649252048936) (lf 548869) (lf 548869)) (lf 837765199746654370) (lf 1827023) (lf 8523833403)) (node (node (lf 1140957193) (lf 13422420040) (lf 1140957193) (lf 1140957193)) (lf 3557187603) (lf 14832853203) (lf 3260675)) (node (lf 88521223397517) (lf 139101174472885) (lf 123709890961569) (lf 3350935)) (node (lf 55528357437477) (lf 125908377215173) (lf 7315497005) (lf 3408255))) (node (node (node (lf 4630814725) (lf 105565196386356) (lf 4630814725) (lf 4630814725)) (lf 6936768500368374268044) (lf 5704933395) (lf 208915598884956)) (node (node (lf 1812111379) (lf 16912449615) (lf 1812111379) (lf 1812111379)) (lf 101716973625493) (lf 68725987057741) (lf 3162383)) (node (lf 4228112411) (lf 69823350956063) (lf 6778560549) (lf 3244363)) (node (lf 95119098552453) (lf 5436416069) (lf 8523735143) (lf 17046683655))) (node (node (node (lf 22541666230281) (lf 116560715481146) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 121510599237781) (lf 1139548160517701820)) (node (node (lf 46732801122309) (lf 138553901154406) (lf 46732801122309) (lf 46732801122309)) (lf 12953526453) (lf 123709890928797) (lf 3391773)) (node (lf 53330676293649) (lf 35738356162593) (lf 6913040457) (lf 3318163)) (node (lf 127005338443943) (lf 1925325) (lf 1007735) (lf 16912449560))) (node (node (node (lf 95117487743109) (lf 139650862661696) (lf 95117487743109) (lf 95117487743109)) (lf 3288702993) (lf 14564368585) (lf 1148555359906676926)) (node (lf 1269787) (lf 9224227824150620029082) (lf 12913288357932668928030) (lf 3391789)) (node (lf 11476967587) (lf 565315) (lf 16846266603) (lf 3359091)) (node (lf 58827026571307) (lf 14027432133) (lf 137454121795762) (lf 138548935098396)))) (node (node (node (node (lf 1335429) (lf 11543273516) (lf 1335429) (lf 1335429)) (lf 26941055082509) (lf 6510223437) (lf 16980599019)) (node (node (lf 5435957257) (lf 125357748158536) (lf 5435957257) (lf 5435957257)) (lf 12148170915) (lf 14967070875) (lf 3350935)) (node (lf 88521223348365) (lf 103915996946589) (lf 7181475939) (lf 3473729)) (node (lf 55528894341157) (lf 117111747289221) (lf 139104127639781) (lf 10469212167))) (node (node (node (lf 10000375941) (lf 12080242740) (lf 10000375941) (lf 10000375941)) (lf 8707709974640019669132) (lf 1794259) (lf 141304224768237)) (node (node (lf 29138736029715) (lf 123159530176596) (lf 29138736029715) (lf 29138736029715)) (lf 846776247694688404) (lf 51132995575837) (lf 3326223)) (node (lf 18144022470681) (lf 12953575611) (lf 129757741858980) (lf 3342673)) (node (lf 125905424130181) (lf 7969930299079227113608) (lf 140203773485287) (lf 12080021528))) (node (node (node (lf 92918464454789) (lf 138550948364346) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 972894631594852500) (lf 69826438225983)) (node (lf 117110136348821) (lf 11585104751532957909034) (lf 121510330736797) (lf 3178785)) (node (lf 123708011454621) (lf 1441187619047604256) (lf 827465) (lf 3440993)) (node (lf 1035923583082487970) (lf 1925339) (lf 1007699) (lf 98966515908636))) (node (node (node (lf 95118293049477) (lf 14227767363) (lf 95118293049477) (lf 95118293049477)) (lf 97318524526761) (lf 123709622493385) (lf 17249067233)) (node (lf 10404368998033204142098) (lf 106115557187765) (lf 17114603743) (lf 3375413)) (node (lf 12013854883) (lf 1614019) (lf 15772442795) (lf 3449251)) (node (lf 58827831861283) (lf 15906480325) (lf 2097368) (lf 102265856147496)))) (node (node (node (node (lf 1089541) (lf 13892943916) (lf 1089541) (lf 1089541)) (lf 11068532857727317475340) (lf 6510223377) (lf 17114816731)) (node (node (lf 10805715085) (lf 14227767375) (lf 10805715085) (lf 10805715085)) (lf 1482805) (lf 68725987057755) (lf 3547567)) (node (lf 121508719730837) (lf 9298023808194401697964) (lf 15504023779) (lf 3178821)) (node (lf 88255274414891845003001860) (lf 8412634141899923931268) (lf 139104127590573) (lf 12885426183))) (node (node (node (lf 13221666949) (lf 125356405981236) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 1531274456545771540) (lf 139105067180221)) (node (node (lf 15944596496389) (lf 139652204838996) (lf 15944596496389) (lf 15944596496389)) (lf 104465954128038) (lf 105181121531399715726917660) (lf 3473689)) (node (lf 35736342732825) (lf 17114341567) (lf 1892455) (lf 3490133)) (node (lf 125906229436549) (lf 630851) (lf 1144045712696787118) (lf 1597464))) (node (node (node (lf 109960827576452) (lf 109964048269376) (lf 109960827576452) (lf 109960827576452)) (lf 26941189365801) (lf 14564352199) (lf 14093884496544365527102)) (node (lf 116560313417877) (lf 94905178124557991190806554) (lf 8265136760400524181660) (lf 3227941)) (node (lf 123158188531868) (lf 141300197728433) (lf 1925227) (lf 3408231)) (node (lf 10920688686960707141640) (lf 6241787981) (lf 679987) (lf 13087506460))) (node (node (node (lf 385041) (lf 15301640259) (lf 385041) (lf 385041)) (lf 97318390276241) (lf 1794139) (lf 141304224555201)) (node (lf 14631256219) (lf 103916399665325) (lf 53332690051153) (lf 3506485)) (node (lf 1351717) (lf 1613893) (lf 7315742765) (lf 3391869)) (node (lf 96218878664867) (lf 15906480269) (lf 17181638840) (lf 109962437656616)))) (node (node (node (node (lf 4630585349) (lf 126455380754476) (lf 4630585349) (lf 4630585349)) (lf 103915460059301) (lf 1008921229322191048) (lf 9372081034554964132026)) (node (node (lf 11879587985) (lf 15301640271) (lf 11879587985) (lf 11879587985)) (lf 1387137825643986964) (lf 68725718605853) (lf 3178765)) (node (lf 8117414155484147122316) (lf 35738356244527) (lf 15504007331) (lf 3342663)) (node (lf 99517413499043) (lf 12027628456416746422278) (lf 1067481769849749676) (lf 15033171975))) (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (lf 4228243495) (lf 121510330785989) (lf 139104127525053)) (node (node (lf 46730922074117) (lf 139653010145376) (lf 46730922074117) (lf 46730922074117)) (lf 12953526441) (lf 121510733455517) (lf 3195163)) (node (lf 53330676293661) (lf 140200551866543) (lf 127008761233574) (lf 3244381)) (node (lf 1368103) (lf 12175328519692063703106) (lf 909361) (lf 14227767320))) (node (node (node (lf 42334217805837) (lf 123158187999296) (lf 42334217805837) (lf 42334217805837)) (lf 26941055115281) (lf 14967005383) (lf 141304358887615)) (node (lf 153933775577108) (lf 102816351084699) (lf 1826911) (lf 3195179)) (node (lf 6644080675) (lf 9445602264933595545760) (lf 7181459499) (lf 3285391)) (node (lf 828759099802173576) (lf 5167947789) (lf 2056371) (lf 116558702215196))) (node (node (node (lf 9961593105864873607174) (lf 16912449603) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 864788446912512144) (lf 6376087579) (lf 3187075)) (node (lf 85837127537679366701088780) (lf 139100906021037) (lf 12986944728738600452128) (lf 3440955)) (node (lf 55528357404707) (lf 97926681079912863791333380) (lf 8389501029) (lf 3506557)) (node (lf 129205167038635) (lf 778319) (lf 8389615707) (lf 123156577386536))))) (node (node (node (node (node (lf 286739) (lf 98967589650476) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 1958095) (lf 8255266875)) (node (node (lf 2214731789) (lf 13893173320) (lf 2214731789) (lf 2214731789)) (lf 3959840803) (lf 16846135515) (lf 3285391)) (node (lf 121506840682651) (lf 106115557073053) (lf 141302345474257) (lf 3375425)) (node (lf 29139809902597) (lf 117111478853765) (lf 68726792429645) (lf 3473791))) (node (node (node (lf 10000343173) (lf 12080144436) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488486564) (lf 12470404363979179180050) (lf 1711436586065690716)) (node (node (lf 3422724115) (lf 16913129596) (lf 3422724115) (lf 3422724115)) (lf 846777897163571364) (lf 53332555702301) (lf 3211535)) (node (lf 6375596059) (lf 69823216705583) (lf 125909316706469) (lf 3260747)) (node (lf 125905692598437) (lf 44535120437257) (lf 8523735087) (lf 10469212184))) (node (node (node (lf 40133852274697) (lf 123157785346106) (lf 40133852274697) (lf 40133852274697)) (lf 11745452199) (lf 119311307415701) (lf 1153060608667254972)) (node (node (lf 83418980732527781374738436) (lf 139653412798566) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12416622761) (lf 123709890863261) (lf 3440925)) (node (lf 87046200935750735069642768) (lf 1441187619047604256) (lf 843849) (lf 3342687)) (node (lf 15503532199) (lf 1925327) (lf 974931) (lf 17046683672))) (node (node (node (lf 95118293082253) (lf 13422362691) (lf 95118293082253) (lf 95118293082253)) (lf 35737416572945) (lf 1777877) (lf 17249067261)) (node (lf 32437673631771) (lf 9224227824150619963546) (lf 12913288357382577569822) (lf 3440941)) (node (lf 12013838499) (lf 581699) (lf 15906726059) (lf 3391859)) (node (lf 32438613270563) (lf 14832771277) (lf 8523800679) (lf 139648446742556)))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 1597573) (lf 1597573)) (lf 11068262641749675245580) (lf 5436448785) (lf 16980599003)) (node (node (lf 3288604689) (lf 126457259802696) (lf 3288604689) (lf 3288604689)) (lf 1532083) (lf 9224371956933029675162) (lf 3416479)) (node (lf 103914654638229) (lf 139100905971885) (lf 6778806307) (lf 3506497)) (node (lf 55528894275589) (lf 125907840311429) (lf 130307900350637) (lf 11274616839))) (node (node (node (lf 11074117765) (lf 13893009460) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488437388) (lf 1744981) (lf 141304224768221)) (node (node (lf 46730922074131) (lf 125358553464916) (lf 46730922074131) (lf 46730922074131)) (lf 846777897163456660) (lf 68725718556701) (lf 3227925)) (node (lf 35736342749213) (lf 106115691405487) (lf 125909249589412) (lf 3277139)) (node (lf 99517413499013) (lf 972888033719779464) (lf 140203773485231) (lf 12482723864))) (node (node (node (lf 110512261111941) (lf 139650460008506) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 990909030104334484) (lf 14093884496544902529118)) (node (lf 117110136283269) (lf 11585104751532957909018) (lf 139103053717661) (lf 3277089)) (node (lf 123708011454609) (lf 1441187619047604256) (lf 827433) (lf 3490145)) (node (lf 1384489) (lf 1053962173398220994) (lf 1007667) (lf 102265050841116))) (node (node (node (lf 112711552966797) (lf 14228676692) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783085) (lf 15101272277) (lf 17249067201)) (node (lf 10404369013426501148690) (lf 106115557187757) (lf 17114587355) (lf 3391797)) (node (lf 12013887651) (lf 1630403) (lf 9224444023324234498218) (lf 3187075)) (node (lf 10994520702001000833058) (lf 13758931085) (lf 2097336) (lf 105564391079976)))) (node (node (node (node (lf 872488965) (lf 116559775957036) (lf 872488965) (lf 872488965)) (lf 11068532859376786243596) (lf 101553310987325458780586000) (lf 17114816699)) (node (node (lf 10805715081) (lf 14228774996) (lf 10805715081) (lf 10805715081)) (lf 29140480991253) (lf 53332555816989) (lf 3178761)) (node (lf 6936696433977169445004) (lf 9298023808194401632412) (lf 15772459235) (lf 3195205)) (node (lf 95119098552483) (lf 8412670170696942895236) (lf 130307497500845) (lf 1597447))) (node (node (node (lf 13221798021) (lf 126455917625396) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 1531270608053633044) (lf 141304224653533)) (node (node (lf 29139004497941) (lf 125359358771296) (lf 29139004497941) (lf 29139004497941)) (lf 12953526453) (lf 105181121517887267174711324) (lf 3490073)) (node (lf 53328528777241) (lf 140200686117039) (lf 108203214782563297027211302) (lf 3539285)) (node (lf 6641602578041397330052) (lf 745549) (lf 1144045712428351662) (lf 13422362648))) (node (node (node (lf 1155085) (lf 12885549120) (lf 1155085) (lf 1155085)) (lf 35737416622121) (lf 1777875) (lf 14093884494345342271550)) (node (lf 116560313360516) (lf 105016045559979) (lf 9298167940976811344028) (lf 3309861)) (node (lf 123158188531856) (lf 141300197630113) (lf 7449976939) (lf 3359083)) (node (lf 6789194545579406164104) (lf 5436448781) (lf 13651140118577370775602) (lf 109961632350236))) (node (node (node (lf 647185) (lf 15302418532) (lf 647185) (lf 647185)) (lf 106114751766673) (lf 6376104027) (lf 17248821441)) (node (lf 1286173) (lf 103916399665309) (lf 53332690051105) (lf 3522869)) (node (lf 24741763391523) (lf 46734412161093) (lf 68726792478821) (lf 3416479)) (node (lf 102816082665643) (lf 8707854109071898083468) (lf 2056315) (lf 11274936360)))) (node (node (node (node (lf 2483134469) (lf 138550008840236) (lf 2483134469) (lf 2483134469)) (lf 130303739125925) (lf 1008921229322190992) (lf 2072701)) (node (node (lf 14027071633) (lf 15302516836) (lf 14027071633) (lf 14027071633)) (lf 1387137825643986964) (lf 53332555767885) (lf 3195149)) (node (lf 8117414157133615890572) (lf 35738356244511) (lf 15772442787) (lf 3424585)) (node (lf 125905692565667) (lf 15503794375) (lf 1957999) (lf 15301640199))) (node (node (node (lf 581639) (lf 13087752250) (lf 581639) (lf 581639)) (lf 7449600047) (lf 121510330785941) (lf 1153060609606910172)) (node (node (lf 46732801155093) (lf 126459138850916) (lf 46732801155093) (lf 46732801155093)) (lf 1581241) (lf 139103053766813) (lf 3244315)) (node (lf 35736342700049) (lf 17114325167) (lf 130857387475110) (lf 3277149)) (node (lf 11342766243) (lf 1695949) (lf 7449747505) (lf 15033171992))) (node (node (node (lf 9887797112474236461060) (lf 125357211287616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288703017) (lf 1728711) (lf 1153061709118554334)) (node (lf 153933305774088) (lf 138001260044443) (lf 69825498701915) (lf 3244331)) (node (lf 2886000675) (lf 9445602264933595480224) (lf 109412288176133265261609002) (lf 3408241)) (node (lf 828759099802157192) (lf 7315628109) (lf 1859795) (lf 123155772080156))) (node (node (node (lf 1433745) (lf 16913031292) (lf 1433745) (lf 1433745)) (lf 1466419) (lf 6107586587) (lf 3195139)) (node (lf 10478164982626875818004) (lf 139100906021021) (lf 1585320401457250336) (lf 3506491)) (node (lf 55528894275619) (lf 117111747322053) (lf 7315693613) (lf 3539325)) (node (lf 102816082649251) (lf 909391) (lf 8389615675) (lf 125355600674856))))) (node (node (node (node (node (lf 548899) (lf 102266124582956) (lf 548899) (lf 548899)) (lf 1053944579064422562) (lf 1712209) (lf 8255135803)) (node (node (lf 3288473613) (lf 116561655005256) (lf 3288473613) (lf 3288473613)) (lf 1482931) (lf 14832853147) (lf 3293443)) (node (lf 103914386186389) (lf 139101174472877) (lf 9445746397716005191888) (lf 3408193)) (node (lf 55528894308389) (lf 125907571875973) (lf 68726792429613) (lf 3539327))) (node (node (node (lf 11074084997) (lf 13087703092) (lf 11074084997) (lf 11074084997)) (lf 8707655931444491223180) (lf 1745107) (lf 1711436586065690716)) (node (node (lf 5570207763) (lf 17046683727) (lf 5570207763) (lf 5570207763)) (lf 846777897163571348) (lf 68725987057693) (lf 3244303)) (node (lf 6375858207) (lf 69823216705567) (lf 130307497435301) (lf 3342667)) (node (lf 99517145063557) (lf 12101424440460528091144) (lf 69826438324327) (lf 11274616856))) (node (node (node (lf 40134926082057) (lf 125356808634426) (lf 40134926082057) (lf 40134926082057)) (lf 12819226795) (lf 990910679573217476) (lf 2089087)) (node (node (lf 99516339626117) (lf 139654889193596) (lf 99516339626117) (lf 99516339626117)) (lf 12953526441) (lf 139103322218653) (lf 3490077)) (node (lf 106113677893777) (lf 175926223028272) (lf 843817) (lf 3375457)) (node (lf 15503515811) (lf 1794243) (lf 974899) (lf 92369446043676))) (node (node (node (lf 112710479126669) (lf 13423370312) (lf 112710479126669) (lf 112710479126669)) (lf 4362477609) (lf 1843417) (lf 141304359002337)) (node (lf 32437539397651) (lf 9224218816401005428890) (lf 15101321435) (lf 3457325)) (node (lf 15235063971) (lf 680003) (lf 16040943843) (lf 3228023)) (node (lf 58826892337187) (lf 15906513101) (lf 205617131085926) (lf 94569274638376)))) (node (node (node (node (lf 1597603) (lf 109962706092076) (lf 1597603) (lf 1597603)) (lf 11068532859376786292772) (lf 6510223433) (lf 16980598971)) (node (node (lf 5436088337) (lf 138551887888456) (lf 5436088337) (lf 5436088337)) (lf 1466531) (lf 1810525) (lf 3449251)) (node (lf 121506840682645) (lf 139100905971869) (lf 7181492323) (lf 3522881)) (node (lf 88253503491431971867082756) (lf 125908377182341) (lf 139104127639725) (lf 11543085063))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 51132995624981) (lf 141304224768189)) (node (node (lf 29139004465171) (lf 126458065109076) (lf 29139004465171) (lf 29139004465171)) (lf 1564857) (lf 68725718491165) (lf 3408153)) (node (lf 35736342749209) (lf 140200686117051) (lf 1062975421309026468) (lf 3391829)) (node (lf 125906229502117) (lf 972891882211803272) (lf 140203773452463) (lf 12885426200))) (node (node (node (lf 110512261177481) (lf 12885450816) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 990910679573102740) (lf 14093884496544902529086)) (node (lf 98966516703364) (lf 11585104751532957843482) (lf 139103053652125) (lf 3359011)) (node (lf 105563922071696) (lf 175926222913568) (lf 6778593321) (lf 3514795)) (node (lf 26940786647049) (lf 1679437) (lf 811091) (lf 105563585773596))) (node (node (node (lf 918820095555379332) (lf 15033172035) (lf 918820095555379332) (lf 918820095555379332)) (lf 106114751783081) (lf 14564368585) (lf 17249050849)) (node (lf 120409073885339) (lf 106115557187741) (lf 1144037465621479630) (lf 3424565)) (node (lf 15235113123) (lf 1728707) (lf 1941613) (lf 3219847)) (node (lf 10994736874783114616866) (lf 15906611405) (lf 17181638840) (lf 11274838056)))) (node (node (node (node (lf 1409359877) (lf 123156845821996) (lf 1409359877) (lf 1409359877)) (lf 97318390292645) (lf 123709085556937) (lf 16846250171)) (node (node (lf 11879456905) (lf 15033172047) (lf 11879456905) (lf 11879456905)) (lf 169328347856932) (lf 68725718605909) (lf 3211529)) (node (lf 8117414157133615939732) (lf 9298023808193998979228) (lf 15369789603) (lf 3227973)) (node (lf 99517145063587) (lf 8412670172895966150788) (lf 139104127393965) (lf 13422362631))) (node (node (node (lf 7231862348606289805445) (lf 138550545711156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243499) (lf 12544200348022960848916) (lf 141304224653501)) (node (node (lf 46731190542357) (lf 126458870415456) (lf 46731190542357) (lf 46731190542357)) (lf 12416622761) (lf 123709890978005) (lf 3522841)) (node (lf 35736342732817) (lf 12819325103) (lf 130857387704518) (lf 3359067)) (node (lf 8412526040113757855906) (lf 745551) (lf 909421) (lf 647192))) (node (node (node (lf 24740957921293) (lf 13893107776) (lf 24740957921293) (lf 24740957921293)) (lf 4362477615) (lf 1827033) (lf 141304358985967)) (node (lf 18143619751945) (lf 105015911211163) (lf 9298167940976811278492) (lf 3457321)) (node (lf 1335331) (lf 7121298999747529801888) (lf 7315742763) (lf 3391851)) (node (lf 828759099802173604) (lf 6241755205) (lf 2056419) (lf 10469629980))) (node (node (node (lf 647199) (lf 15435874371) (lf 647199) (lf 647199)) (lf 106114751733905) (lf 8255152219) (lf 1157564759124213952)) (node (lf 51129237069845) (lf 139100906021045) (lf 1585320401457348688) (lf 3359035)) (node (lf 29139809902627) (lf 55531042054213) (lf 59930565189677) (lf 3441021)) (node (lf 129204361732267) (lf 663631) (lf 8523849851) (lf 13892911144)))) (node (node (node (node (lf 4630618117) (lf 139649520484396) (lf 4630618117) (lf 4630618117)) (lf 130303739125901) (lf 1728595) (lf 1711436586065690716)) (node (node (lf 14027202705) (lf 15435874383) (lf 14027202705) (lf 14027202705)) (lf 169328347742228) (lf 68725987057749) (lf 3244301)) (node (lf 2214846491) (lf 69823350956091) (lf 8634112179769926238370) (lf 3162443)) (node (lf 125906229436579) (lf 1035941177416278210) (lf 8523735147) (lf 15435874311))) (node (node (node (lf 1122313) (lf 109963645616186) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 117112149942421) (lf 1153060609606910140)) (node (node (lf 29139004465157) (lf 138553766936676) (lf 29139004465157) (lf 29139004465157)) (lf 1515689) (lf 123709890928845) (lf 3277083)) (node (lf 53328528744465) (lf 1144019871287689390) (lf 1071983720075411622) (lf 3162463)) (node (lf 127004935774371) (lf 1679555) (lf 7315529777) (lf 15301640216))) (node (node (node (lf 9887797121270329483268) (lf 126456722931776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416605713) (lf 122060287918278) (lf 1153061709118554302)) (node (lf 153933775577096) (lf 7010609527555859234970) (lf 69825498701855) (lf 3309867)) (node (lf 87650737709102135901454371) (lf 9445602263833815416992) (lf 16040960235) (lf 3457393)) (node (lf 1400875) (lf 6241755149) (lf 1859763) (lf 125354795368476))) (node (node (node (lf 13825851536) (lf 17046683715) (lf 13825851536) (lf 13825851536)) (lf 3959857203) (lf 104576584825608357357961242) (lf 3227907)) (node (lf 10478164982626875768844) (lf 106115557138605) (lf 1585320401323032608) (lf 3522875)) (node (lf 29140078370853) (lf 125907840344261) (lf 8389501005) (lf 3359103)) (node (lf 129205167055019) (lf 1712335) (lf 8523833451) (lf 126455112319016))))))
set_option maxRecDepth 524288 in
private def p2462517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x153440146b18ed61ac2346c60910721824522866f117619c4431860f109a09fc05482990dda1a343578a190f891ade08680ce8d271a4c35b4a4988ca1122352c6a500f5291e48980e0948b18244668a439166267623285ea923b18244548881119a22cc4ce85d70b222472520c0cb054d249e0a088ba919b176c466892714820ae41524a41919a18bc4714a2980da08aa493c8cd0c1228a44018881124e28fe2a688c093f7175c2c889fa945318245148891119a28f61628a3b88d217c251cc2b7146f07141594a35861a24460d08910946719c42f64a31856a0a92517c03101a128b633882c30bd928ae23485ee9453182444088a9133a152c4608591119a28140d485511005289e05b8a10944724e427f4a038cde22ea4ffc40f09fd1c8e39183ba93f304cc1a44911856e0a92467c93514391b5e44088ce8d671b5c3b086b28e5f244439749ed8c1618242eb8a02919b182444088a9133a233431585911182152c51148cd93da1a3446649ed8c1227fc316860f109a2204454899d107209fc2fa86ed0df2237414c817313da02a4060881f13f21f92466c6091072233443189ff0cde22ec35787c5144b02f450cc14101b528262508a1c93ff182441c89ff0c122334431860f109a20e42f5827f0532119c45d85ed08d2224450c8a0894472244510c4690bd5287e133834e919b1824305860f109a220445488390ce223343f280c104fe0a643e286ed0d1a1abc50688bb026a036a50ec3770871233646683090c89286e15f85ec94331bb434686af0f8a285e0a08a06942b19bc5064a13941a22ea508c135140d283e1b98438941b119c2f54a0b88e217aa504c2bf1005241e2eb8906940f011c0704a058bae14aa4f6c1730bae062c4f64a038a7614dc12685b293f30c444fc4a01817a10d24ffc0bd0f8927f62c8852893f70dfc29449f980da046c11580e303be0b424fbc1bd056527d61c4852e8e4b1cf4342c3bb0d0a1c924f9c06d045927c62ec837d08c6111a4f7c24502d2081a4f6c52b11811ad63a786b493d70acc18c89e981b6279e1a280e781ce1ac24f2c2fb03f608aa4f1c27f11f500a64e781ab03b214ac29683eb00520e424f0c51312cd277e473834692af17342e3895693bb050449d8620837302f414f41b7836e002c0dc49db890e03c24ecc2eb05120a924ebc07b06521aa43ad870093ab06ac0ec49d3813601fa4e8c51312f5273e0d5838f0a59139e273842b08bd27360cc852a8e3f1454294467b8cf61c7c1dd49cb8bee18824e4c27f053a23c431049c78ed61dda4e2c48b09dd195605e82990ba610d2329c6550b86194a4e1c603059527062e385cd0ca126fe126824303b526f63bb87318ed61cc24ddc5cd0c4526e603f86c783ea1b1a4dbc3830a5126d62108497086d26ce2b782148e431c841dd46c7866e0b82348c6910d8d26c63328640935f06a415449ad8cce26ae275866093530e7441a49a783f20b9a4d2c4cd084e11224d1c32d00fd264e171899305cd268617e8640933f083410a855703e12676305860d0799266e23d847909f5266624f84fe932f19942f54995921a0a724c9c24700fd26464b0834e931f144c294498d8b2614aa361c7750d85262e1a7898992c20a7a4c3c30d05492616304863c9307185417449818bee161c310497f8bfa188a4bec5cb0c4525ee1c1852c92f3090403f497784de07040ed46c98d261b22373c7610dcd25d610a86e30eb925ce137807e92e3065c152496f85160a924b6c429089125ae25380fe92d312b43134967873a14ea35dc76f0d751b8e3ba86e292cb1bbc3b586e4926b13fc49a872e92c7164c31f496191a21c1a36dc76f0db5257e2ef852a91d723ac361486d90da00424aec89500fd20f641e801092b7208c338883692b322ac33588b292af24641a34955857217ba4a9c77f06951a3e384868f0d62036a4a8c64d129f24bc3a3494d850e0a924a5c5170a59252603d83bb0d4a1dbc39049478572251623285ee92871c3c1a749418986112249fc4cd0c8124f626084489277239c1a749398e1a1d363a7874c926f13e43b9c773126b1dd43a4493391ca1d7248cc64f0eff24643bf4931894204ec27c492f8f021dfa496c8cf054924ae30785e2925304cc1a74927833e06cc0084925884e178a491c4cd0c85248623285f0923f0a1c0e282b30a7614f428c824f0b6524761c48528923710a42f149198f021c1237ac6930de9245e213845e922b0374489c6ed12231dd4357490f8ade18823b1c5d50c461d8c3c08770921b1ccc379490b895a188a484c7630ba9241e0b9852a920b00fc06f490380f60124351876d0d29240606582aa8d570194116468b80f61a2c35548ff80ca01fa47ec4a709f123ee0bf829691f3062c14b48f7828e01fa47ac0a9054d23ce13f8627053223c646b87768e671a4439948ef84fe0a62474c14111d123b6473834891d71dd438348e98692188c473c70711cb1dd43b948e3857217b2470c2c50bd9039e3b5870880b303fc07e805901ce039446fc00900f619f43b786a48d03002433fc6810cfd237613f82968e1f1a4c38748db8eea1cba46cc009077619fc3b4872291af1a3c37748d58bfa1882469c0ef05cd23463ba86ec85af0be416b8228919f065c0d3801087930f2400848cd897a133c1e644a58816129427f48cb8706111a464c261068d) (q (ReplayFast.packedGroup 6 0x2c9615c894c962314dc29d824d0b652bee3d68afb16212c8e15e85ec9633124424e83ba95f72bec58c4b218a9a1efa58fc5470f812c76301831f16370d1c3bf8b0a963317ac2348b0e95f709fc33886650f5e1f14301831f04ce0d1c57d87050e0e24bc4688b0b11ba1f040b98abf131b144c4c64b1196221eaa58bc8e30f552c56208840916112c4e2d286869447288c1a54b11857228ec587c5510f692c362f889ed88b2144c332828713da14ec29b85e3038e07242d9836f0abe06cc2954b0b8bca168c327483d801a20f2584c4dd09be2522583c043027e038212dc25b00ae0852577c00d15dd2c162118432960719c433288629603003c006875a95ff11a44294afd801e00343af4afb8f522be652f8af78e0e234447d4af5817a0a62579c28b03360a92578c40b12911b7e00486df03dd2bbe007873e95db177422f4a5f84b20d1a513c1350942297c5134aeb88d21f521d5c39d075520f6007883c95d3003c3ab4ae7801e21b2572c74107352b8e18c84db0cc12a5e338866f10b5297e20786b114bd29fe289852d0a560fac1c849e581ce03824e4c5ab0a6d26e6253813b01f9260e3fa87ef11bd25de17c8065044522062ec844890fb21bc44b879b11bd21e612b8571129121d617c86aa90e31a2c3a247378b5614642b6436186c21cdc46f4869871e00d42cc822c90cf07e435e800e90a3186424648278a2a178a406c28d0672260a3f8c291078d087e10f821d006d1f4e077861912ed1ece14082830d011e5614683390c2a0b823c0c04b01411dd62bd87fc8edf18a4310849b095e17e43914487890e18641e3876d85220b9a3b5c5e108991da63e381870fbd1d9e44a81f903f6003443646d186d61132037c02f00dd161653f86810da21c8c2c2819087f30be44dc43cd8bfa27221cfc24f13c90d96200839e807b0fe41b2803c801f003c1e6400d801a0f32008c87100211d9643e80108ec31ecc008475f90a200423adc82700211d6643c80108eaf1f4c008475590ea00423a7c88100211d0e3f880108e7f2034008473990ce004239bc86900211c0e3ca8010878f0f1c008436d86da00421b0c36100210dbe1b78010877f0efc008436b86d600421b8c37100211a2638186888d831c0c36046a18e061a82004c74300111a0e3ad86828bcf1da42f346d38ed21b4a356c7690d591c863b787208cfb1dbc33e47158ede1c5234ec76f0d3901ee3b6807a8d731db435c47118eda1cfa36cc7110db11ba638886e88e3b1dac38e45d58eea1752353c7750d4d1be63ba86f88d471d3c35146cf8ec21b3a396c7610ebd15763c0855c88ff1e0423f415f8f02057a2f3c7670bcd17563b285d48abb1d542ae46cf8eb21572353c7570ab911fe39b847e8d471ce423f44258e5a10920afc6cf02bd01ee351807a8d0f1a9c03d40098d0e0022341c68300111a26344800893cb196c2af85b2923f0adc48f4029801a00a24dcc28d1371240e01c890292ef0cac54b46c78b1e2792272c28d0d8d138e15d8976884b0d9c212437b86c60dea270c3fb09c90e6e1fd84e0809300e4024403d807a0e6a20ac3f7082910761fd84e287230dac1c843ff87fe107220dc3ff083516c620285b089df100c277439386d60e4a1cac36b072916ce20285b28b6b10142da451f86e2147a1cfc36d073d2a2e1248a8a8c5f182431749c588062712570ca590c452b7e275850895bb0cac1ab4adb873a14da172c2e500f51aa625686a895b30a0c14081850d012b5e05e88ee8cfb19f40044ad592fe038c3be82cd0dff1c4437f46f78f021bda4bcc09b12f119e600481910cf21db43684ad387ce0282484c78112112b4607582d0959f07e417046bd8c2e0b8233fc0eb001219fc35e4acd8d5e036a565c4850902198252aca5505310fc61f783f104512b263118ac791e20a7a4dec9bd0c452b161468ac185f22b02561c28d1583185c0fd82e0957f1e9c0c387be957b09ac139807e9577185c2af865e9573069411646cb80f61a8c3b686ca956f06942984ab58b56197a354c0c11519176e2fb862285cb1d6c35442df85ca176c16f4ab3830e2062558c3ef09a12abe242848705c50e5e1b5839686bb0bb4197835c955b0e7422f4aab86e614c2554c06b034608aa553c373015210da552c405080214f2377c5f70ddd2a8e2ce864e95430cc403f4a9f86e60ea254ec18b02fe1ff254dc27712e52a6619e807e952f0a3417782e2952b188c2e58430952709dc03f41c3838616bc29c4a918b86188a26cc5130a6d135626c83c109a9275602689d4951f171c2e28a76951b1bbc14c49c78c2a26aa377c6ef138e188a545c56904092a260d5852a950f06540fc8222950b07e40b84a83809e076a540c5f70ca129fe3b6867900111c5e3b4871694fb071429c865b05651a663b4869894f7146c2f14a79858a0ab253bc29914eb24342194a738e1e0d22393c5fd094e188a1ddc727077529c6213844a94df0b142f84a6d817a2992535c28905e60aaa534c6770bdd299e06f80e7069d299607089130531298e261846b089d298622585e10555297e3a584fe94bb0c041564a5b893e10ca52cc5cb0865295e14d8a558ba610ca529c627137b26f42194a518cea293e23385ee949b0d5c525c27504da01fa496c13509fd1bb617f82a48d1b15ec310462f8bb6220448e8a450d1a230431782b9125a) (ReplayFast.packedGroup 6 0x39409580fc9877103c09a89989873127c61a424d873a14dc29d8b47049a0f2c2d94c378cda17b2601c2b9050e2c941538031180523a624f88e8986b17f40a08267186724ec3114c318bfa099c4ee4c2f86e615bc2944c2d81d211fa615c7770e6210e260ac7770e6210c2355c897182909d613a86aa9843304c610411f863a047c1a445d5818e21b2286c2850a1a1752614c5fd1215047e08f82cc984f1e2c3e88948984b174c2118ad0984709645a94c2184aa252409783230691095612a8321068d307e28d81c70a711bb60d786ec983b047460dc06b0ec1306635281770cf9305e0f98224982b1e6c437894898270994608c13d069d1c963ee830b102d12c639284b09817302c18082ff0f91303e3ee80c700213036254857f0c3d302e15a8287054a30260d981af033e1cfa603c3f707f613da602c36706c610c2601c19b0ebd2d8e5b18bc112913006408878f101625225ffc19f0e852ff6421860d0b222b8a0e4c8430a2627841ce8537039216ca5fdc92f0e1e193c2dd834697f301140704bf7827a1a1a5fac51706e12fce28b852e97e3073c06f4bef914a003c006876497db136c3284beb82820d225f4c31f17cf099c1a34ae7912a2b9a12ec25d04ce20225f2c7b30e4528c61438a30827304e427f4be382760d225d9cbb308662f1e1eb8bc697c3031c3b04bdf863e297a079c60d01e52f7624884f897b700e406f4bd980d61d3a5ebc287056a0a9a1e9c3d307a210e25eac69301b52f4e186830f0f912f4650c86b50e1a0d225e7c36f06e2178a5e6c69314312f2e1fb83fb09f92f26205849d09ed0f5e21983d708692f1e342873d09652f1614382b517870a9c51782a497830d9c1b18434977f04bc18e8348977b095418d83469777207c5dcc8c1176f164c3214bb5825e036a572c2e515c92ece210847508652ec63528043027e037a23fc4210922137423f4baf80f61a94389867d084610cc21a83d706f52eb61fe83fb0c990da61b3836912112e0e30184df170527b630183250b4a193a1bfc37f13da2002571c7f715c52eae2ce85389753031c0d682ac951f02f449349ed8fd62a3c3f488e3057228ec3f982b90be2152c3fe8ba90fee27b25d4c5450ffd2e9e3ff85410ff92a3e3fc8a8f0f4d2d7e18f865095c700340078742951f02f45b787ed16be1fbc3c687f5174e1fcc57187fb08ce142426d8a8f09d6200a547c0bd11de234438386f30e661bac49786f704fe180c18f8927068e194432982cd025e04f412b85c5151e167c23c86a5086a0dd43904ba7817a2dbc3f68b5f14412dae18f8b3495c702f447788d10e0e1bcc3a68141081e249c1a484fd100623345714b5f8cde19943fd8b5f10052bee23387fa853b2dac14e437f86fe2bea5cec7090d62037a57dcb9d15f52e9623388b897472e6c44748cf881e233a5d0c4710be12e7e0cd8764973b2e4c5cdc2b914752e661538b6d82c200c43b24afb90961f0c4588837017a2db4591886104ce23bc5b086f302821ad445c8a0b15f6223a5cbc54d117d2db63e188b1106e02f44258b6d118e19b433588611172099c0a08b6096db1f0c4588837017a212c5cb886104ce23bc18f8b6c972f0af45caca3b172715444474b918b4617943264b8f826a283a5c6c0d502392e2e27e85bd0ca52e26210849108652e0e193865096f71c243588b75816e036a421c60b0b16190a1bfc37f10861eec5ba882f16f62e0a5c3c961052d2b9e0068ae6970b15344564b838aa22e06510888696ff119c4554b7d816a04cc5b04b7b8ce219bc3328859115622cc1338141163a0d3c457870711a223740b9817f030e20545bcc98d11592dde187864096eb0ae45b8ca3b161b1544443437f86fe2c3257dc04701b9201e15e8a4b06bd0dfe57d837f100e2dc25b9c2bd14552dc62a88a211646214a57ec85715f92bfe2a78afe96df0af451949138372244c503492791de0c7c4934b6d92c20d1a574c00d15d12ace0bf8ab296d71bcc3998a0096c700e406e480784ce0dfc05e880716c605042f58b6988ce2d9e2a688b496c72d8442381871315201e133837f017a201c0a08b6296cb280400f83db00b92d8e51085eb08ce241e2a88888900f2d8440385930c7a241c4c54b61932223ba5afc31f11de0504493c96106910dfe1bf8671124e2d762a6885c96b72bd45acc6f3141f1ad406d49278ce2151c42f87cd96562cf21bfc6650cde02f41338927108a02f41338141100e1534423837f0b260c444c5834f0f9a05cc38384a10a62236c5074807900e2d360bf898a96830c84191868686ff21042c986430bae182c3068529107a0dfc5a0492791de23443838347069e0c7c4934b0d961a2d325abcb2310452d56234883e96a705041a74b518b22162c580c82d16012d3e0a081330fb92d364718a21169715444144b0d961a208415c8a3b1683154441f4b0d961a2d044ad4b498a8e217a5a3c4ef08bd2d160d9875e968702dc2508432968319c459fc2b914762cf62a888529667144c2954b31857217c2586cb0d16660ae42a88a3b16612cee1a78b398e121ac450c4b378016034259ac60316152cce133866510722c7441a4b3184ce19944468b1d11212cb6158853a961b2c342a88b2d14760ae4597c54d10652cb62a6888a961b2cac2a88b0c965728ec594c2b113c12c9e1c38528961b221441482b91619))) (q (q (ReplayFast.packedGroup 6 0x1d826c2cd850bc20aa26c2c197034e0dba673c4a70276339a54ac8db11ca2a526bcc9cf071e35e428a84cb097600326b6cd6d0c41360e225844907d20e4a6c0c40f1b0126660a0899912fa1d226c0c135094e339e67384fe84f3075c6a582789aff070419e82b29afb159c2f14d7b84e6012c0d181dc93ef0a3c4fb4d79939e03242ee844c9ab315a417448d3840a234a0edc5811395013e15981db009e2a82677c1c50a7233bc1594a93851a0cac15981c1152635622d4c5e5064216a43274d778b2608126bac56f0b8135ce22c85f087ff0f9c1ff4cb1827612846584d7194f235be0cb81a70ec135b62fe883e92e30a2c4b84d63818e358a6b5cc59102935a613c81dc9acf06a42a088b49acb02dc25689bc9ac7069c53c4d619abe098458188609abf2074332881e9abb216413088149ab70c045eb4d5985de23dc1ab4d57851e1d7a6aac8590ce222c26a9ca971171354633285ec996332c427c48798be217b423886768c4b09a407e862501d221e26a7c2610f51237e1b38363086d08c60a183430596056411888de927b118449e4d4d851e0db26a5c1d7012e07626a4c0f105cd351e06080b50f7534f62f681c51a8526fe2f88d410bda34f44df81c51a8b334c6a1c5df0a320acc32d85b29a83071422c853c9a7f144c0d5819906da14ea69ec5f108b20714552853d0a76175c2ef851b05662f3c127804b00fd2ba646888e5052e173431347d98fb22ba25f6c28d0a2614ec5888537038e185c2af85e3166614a401a836e891b107c2e58bed091934ee307861917dd092e123824b02e125be0cf896e9a3300340674901861624022bac5f90aea1882212c723084a17fc48444f7881e13da24dc49b1a3134e611984ff09f2024409386869a6f03fc23c80ec9a6b05f40c687b30cfa02be05782989a6705f434040898116022427e4a49884e2922698c5f90af21882697c66b18dd34b633585ea9a571d04270497d91ca236c24f897d14b534a613488798afe21e2693c49309461c8268ac2991a2a188a692c4c31195348e0a08d21893e13e24a7c651129e13e268fc48109dd347605680bb0cf9346e24b89489a3317ec3114d178c4618841ee84930e4533361328ccc948f291c14f4d158152123c2244d13853e0a5c05c87b29a231a94343867d1a1f1ecc05582989a1b11b42f54d0b857a2512684c49f14eb02f453a877d0eee1bd43988a5494eb02f44dd862315ea172c53a43338666115c3304d07830e0a7a682c38313a2113c681c1731a0302a414f4cff86420c8c4a44cfb8ae233ea67ec25710f2252467dc5f90c4133e623785f099ef16942cf8948926f24dc31147738ee6188a67ac02500620762679c03f03b533c60d281d691fb04d447e4cef8cb6093c19f4ced8c4633ae507877a99d30af44904cb199621d2256cc29915b20a7a610c9cb0c4630342b8849718412aae0d28aaa99cf1dcc3144ce58e0e17344688296943f050450f4ce3893e18a2670c2ff1461337e0b982aa99bb0af4199866d14960d6266dc3910b220fa466cca050c85329e20784fc954724bc5514b55996a2faa41fcb55107e0afc2a887ea907f2d54653883f0a8e15344248b2b108d16f62de8af10bfe193a66bc5130786162c65ecb33197a14a266ac07b0d3601722ddc7470ea224bc38786530b760d325aac5f116aa17c42a585450aa233543f54cd18b263342643c34d190e170266ac849108e144c0e28cd388b214ea663c5ff198d33460d28b32999f0c8412b834c9287250c3a84ccd82860d3a665c173164933262138446998f18044a44cc58a32178a661c4b908912bc62098af0998308dc4eb4913817a244a65fc0b5142132f601a83909977197432f84db063213f465cc939069932de09d80c1069e32d64b08298996711bc2f54cb191b610ca657c69301bd32b60a0834c92e709dc550897306b109de0a3827706bd32ae15e8a4e995311b46384ca7857e1faa527c66f149d319e0998c67086532961c780310a61328e23188ca994311b42f74c9f89b631fa64ec2c31289326e019837092bf0b140d488e114f20aa431b895e9933199432f4c978cca17ba64ac67118e1324e232844a9923144c29d4c8f856e0aa2646c463089524ce31289330b81322e0988348921b243414c4c89828229b2643c72d0e153216473862099070d244b08ad69903300c4044c7f88ca245a63ec2c518d931ee3358a4e98f302e44c5834f00322792639c24518e531de0118a0098eb1d94567c291159d31ce0b4820498e30af42f74c6f857e293a636c1a105120bcc1524c6b91a2236c32a4c19830a3062634c0fd01fe048c02f869d0d49319e5ea873498cb00cc1c940b3808202cc0704c63816a0a62630c28f06d5317e1c1852d18bb1774225493b927618a22d6c5ad0cbd316e358874a98b30a1c15c830b054e2c940cd85d498af15ec0c38c558c42314e4788296986315ec6184c5188722e241ba8948985702dc2568c2b1851313e478897e8e5f1cbc06e4c4d850e0ae43928817164a0a9c0cd8c0e8d830b2c166855701d61b041dd4c4b816e04cc5034c158842125c60a862295bf19ac2338ade989311c45984a51857a29424a8c95109ed311e52888b6988b294440b4c438fc2031c3ac4c418cd6282a61fc49f1856187a61ec2b9050e0aa2601c30b180524a61338928825730a43b98c3a81cb) (ReplayFast.packedGroup 6 0xa443328ded0c7e190425e800f0a3a157c2f1865d08a217aa201c405080622a4332865c88a714841c882fd0c1e06fc2a088c50cca37b431f859b04021e521c8c1bf11860e4428b8541117d0e461c8845310c10e460df88c305220d0415f81bd05660ce41c848a585ea244a1c8c00b0a8222fc0cc85ed0be214ac29688790cee0fac1c84483833209e2229c8a5152509de1778277134636820dfc2bf037d070e1e080ef090601c20dfc51b037e14ec14881c30c1e17c422985e28387070c4d3c4670be1070e4d38a5703862a1633b85ec838706fc552851b038601fa52bc1bf0a3614ec6a58199117e152c1ce888e934f0b1c28d81bf1ae614ea4b3c49f127524661a388e71301244e162897091ff027c3b6c2f90016269c0fc88ff0eda2a1c1254867915a02f43df445d917a061c41a42438bee24645f3409f90ce0a4428d81c7183e14ec121809f08ba178a433c1f905f2042400589a711fe1db4433812912ce2a146fd8b85150a07e4148851b038e05c40b98a571bf615343df89131115259e28d81c712cd219e0fc88ff05f208a400589a710ce0fc4007855f183d295e0fc82910a36071c0b8819b150a25e6419854d0fd1219e17c800b03f20a4428d81c702e2066c47f81091719196e45a854d0ff50eae05e849f0c3e1df43bb86f50e62295a1cbcaa30dd5025e00582f9134e07e447f876d012e219c5cb8e08812f0be400589a703f223fc3b6822b032a025c120c8bf0a9a200204fc6170c2a16ca04bc2f903f223fc114860f04560a4417089790212002c0cd8b8d05f207e447f82291496183c115819505220b84120827b013e025c0b381090016269c3b684cf072e003c2b6863f0cb616d41d58dfc9c1b15443fe4e0b8a9a152c3f943ab88d20eaa704ca8710012a160df8a84950f2af45434e0789960fd2702c60f127d0e7e659839f0a711db60ce876d0455380e13387e893eb06742ca89f49c03099c3fd4dff905237e62a887e88213109c2328108974f37dc6fc476d8b1a1db247fc00b134e01b4032800f0c2e0fe2433c5970b1e003a3b6c595001d042600589a7052204246fa800f0a3a185c2f143ed961620d2125cba70a9a151c45e410983f2002c4d382f90522219c084819d0a2e092c1f68389001e163447f822a87db145c0ce84470a5e132c2c6800e8213219c0fc800b134e0be46c183ed088e132c084876d001d0fb60fc82f90522002c1c983eb07d20fb4514822902ce25e408c82d90bc5219e0fc800b134e0be443384cb088e0fac1c48a29032a37f66fb8dfb8fe637e62a587fc9bef15342a8888a9beb0df426584469be714a46f8c03506d537be05a8133131537b633286091bd718fc1f786409bd319ac40f4de78f4619ac3cd4de590c619ac42d4071822e046c04980709bc7234447289bb053102fe05f87b29bc30c442c9860d0c85269e17c80ef0c321fc44d34ddf817a10ca582c0ad16090cb619682de9bbb107c2194901835e24026edc1890f65376607781189baf127c21c4dd580d608b26e9c8db14ad37460b381b48edb185c3b64dcf83ea088a6e6c6190d7b03bc17145658aca1af26e5cb2b1159372637a8d129b8f235c3848a1e9b8b128c3144dc38e1e2faa19fc2b302e2091c19f461b979e0f241e3861a995319d46544dc1830a05dc34046cb8d96051220cc59508320fd25d9c59f1765350614382a69a7325c46b18764950b0a4428d8195150933f6077811a90a303bc4284c5d8bba14a25e0cc5d0a5118962fe86248b7b0fdc2de4bb397822eca633c0b718cd30962108c2490d30e2c434493d884e24f2628c26919f92ebe5e08bae91bf237c6284bb387f62eca66dcbcb1a7130962e58c2490d300bc434448d8b8a123258ac3fb16290e5666d839499ef0ff467b4af187ee2bc21b0c70306c12c261fd8b08809f0aec0274c9b8bba326a549c2bb152525ce15d897299bb0c1466e4c7585f231d2613c7d7184d27560e6837e93071e344c148678522219a014c9d50051318e15f8d4084df0aec1374c158bf63052616c27f18c52bbe3038c2c93930afc2f849bf857e26fa23fc60108fd09d618282748bab032c2ea47378c221cda420c5191391204e4098aee907b210441e4d3b8c2e34ea037c3ed00dd2f6617c8bd9023936fe1a3834f0636050c3434db5915200346da41cb82d2072a359c0df0d66074a633c4ad18cd36f658186409b770e0c2254db98b1e18fa6dbc4b7097e003a6dac8a9001e1d3a1c8c46d07212d665ac8ad69b670afc51d421b858a085e4b88d630e9d023e0318035004e086c10b821d05c602841fa810501e10236047808d0b8136c605e8377086936be1958dad851a0aca027ca9b038a259c2ef81c5009d36ae1c1871e9b53318448d4bfd8c8a2ff432044e38ce22512137c4e3038209bc6d4802703ad081e1038226997b144c29b8b110786157c65e4da980fa014c27141d99a96014c0ec4337851a070419b82b29937111c64d84489b4f06740d8875a9b4b0c2426786449b4719c45b94c6598fe2d1c1e08481149231942234da186b20d6c13788f6941304d42508935016e28226cfc1a70021367601281dc9a8335042f844118822050c27f4d9b88ca1eea6ccc5751a2d365e3ef8d95818e1d526c9c6150672197a6b6c2f51ad9364618888089b1f065c6c6c1a70ec9362e2e186209b13123c56f4d87819a)) (q (ReplayFast.packedGroup 6 0x1fb43fd85130282249c3f58c6112550e065468915124227241c087f2951b1ffc4468a27857e33e248ac921139214dc3f947cd93921ffa377c6ef052d14de1e2829d873a2cb20e7c1cd0a6e0a740e78b5d09c6170c2e382bd1476315c44544e387422e9a14ec647039a073c14e85e509c61f341d08537174d1f3648a87cd196613c43378e2489c7217c15e84e28f9b245467c82bd0f992456429888f0ce2342a3e6c853049b109c232824c8e5f02d45464537853a073c2f2853710be144c4908b2d073a14dc0e78b3c8a6f33a414e44e389c6230a14ec5e50f9a0a7445782bd017a153445e8a3b188e22340238a270e5e34943f0848f11860c2433886450b2624540bf881a853b1f3414e82bd16e10a7632385c50b8e02f471085131ae60e7458885370abe2ccc294817306e60a726b9ce210f9a191c65e82bd1ae5389620b88b89c47294445a4e218f9a37dc70fc4691c370af42f847cd839e179442f87cd16b9214621588509c1f0dcc70d4dcb82e62cca692c49f0e5d24562e389150535115622a89d4949709dc5254c2f9b9614c2610ce1511692ca623288658cee17aa0e7c551039d159e2e285c7017a2bd437988d70e661ddc21a8c2f1395073e59481cf0bca219444f88770f3e22dc4468c210ace22ba610c467084e385465a88bd1a4a1f82432c277039e383c70e8b290b8e105c441879710ca32d43ea8567110e130c52480a901920a6439c88d70e121ddc5f489cb107e1604084880e8acf2ca42e185c715ea235c38487771841105e23385f107030ac413b8467073a139c29e853b0ace146c1b8800d0702105c1d44e1d91122cac45a4e0f9c2a2ca62f286470b8e2ca470788c31c3a387c14d855111ae223c3848be9107e2e5c5f6c39d17d9387e05480bd110938763238173030e05fc45f881d0a262ccc2c68b11073a2e4a707c1cf0bca383c45b866f14163752707c1cf1c1e119c23489069c37280470cc7350dea2bd2707ce17120e2cac5b34dcb86e62802594cb29091e073c2e285c708ce11946e54b29891e17947078e17118632d43f184c31162153445f85f11652223c397c0470e5d385e33785ea9c1f123c0e785c50b8e22e465a87dd099a372e45580bd14ed36a601a8c60996b171c05a8cb512511cbe2e280bd0e5e377a59dc267030e2e1a22ec4270bb6123c65141cf828217942e185c71c3605cc0c38dcb039e099c22e89dd069e15bc38388d1053202a459d8b33191111760e78dcb1c3617941498da908ba22bc2138ca31bab15444464da9839e372c70d8187028213c42f286471b5222fc4568b3b084e249c41f828d0c1e15442f183c5111536a60bf818702e6144c599852d07d637542c9858b102a204c1c7860d1b5137562a88e0e991329244574b3b8152292443341cf9c36171c59d81cf19112cee0a080bd1675372e70d81410b8a123c6ea8dcb017a377c39a87310e1e1a4c3a580e109f2073c70b4dd59c3605042e380b51c39372e70d8177030a061c1338141091e386470f85e50b8e0d3c14c87090e1a02a405586b10e9a37545ed8bcb09fe13e4344840f081613747078dcb0776154c64d4e1f8b8624dc311864911d938765328299039e386270dc14104ce2e1a70cc6f311ae1d3438484f91c2f19241a64b878b8e2e1c1a74e158b86171c62b4dcb915e372c4434e1388de38461c1844e849b0f141264e0f9186223c59588be9c1320545db88ac9bab1f44435887b1b8b11944d24da191621f8c26584bb17dd326e26684b909921f62442ca4911610f1628d85dd073a118c48b8b470902326a13bc3c5057e28ec442854504ed356e1348c108d9f167c36747f782861b56134834e8273104c09c418f8032240a004c0090daa063a1e2c3c50fed352e2378c5e978b095c6884b8d857e286c2f884670ced228615f89a684ef22841e282770fed2bde2bf8dc4954b15fc31444af8afe12bc3144aa38b02188205fc0bf053d2a1e6e087b301620a6252bc60f0c8527360a082671286329a4a9cdc10e45253618f89531669233e0cf81b306dd22a668b80ab1b8122965f387050e0e1bdc46888e5059a0b2c46e82990c42188c67d8159030a028c2bf847911b122764ab8af7068d0f162a383c4913305fc6f748958b060e421e2c8a1078a153444e485782fe0a7a416c2f7054d1ee60d78a6a8adb068c6ea44d99b82345a241c0cb1ab5115609480da88a70c0c5e2440588aa178a200c31f06910f16200840509b10ef615b894c872309640bf820e84ef071455241d7857e075a0e1c4cf097a003a0dfc2c112e101c60df839100e2070c42b824f858e28ca0e1c1c311fe217c15f81bd066e120c2a0885c83870b1c338827680e30e440df81c30c8e183c17e8453114a0a441de8643091e13342678403078a01c428e82010ada093c17043c5905a226444a83c51139100e28b89cc878b0afc51d87b9110a050405e88ce877b100c1de83c50b6a002c0de82bf147607622dac199032a166a229c66f098e1902127c24f0b69100e148860f080601c428e85e3057e114622a85f088070bf430784cf0c86164415f8a3b080622f42a2888a880715042a5888c80e323fc17e860f114a0a44005800f01de12f4173807102de246c06a41c387220bf430788a50522002c20188ff08a6114446085170332178c29585910b16003c48d80d503851146307840305fa) (ReplayFast.packedGroup 6 0x379443089bd10b10e361c687fb10d3200468487f8871b170c2e385670f3621bc44b88ab1172380457a86a911ae1f74384877718262f9c1a786210c4633ec6068319024215bc2c084971292205c5de883f051a185447f8ac505f20b8c5e780ef071a00322b3c5c30b8e05042b38d0904ce224c3cc886b13ba2d4c5c385710e0e234447288a90531159e45882670acd1da62f484170cda19942e185c70ed21fb44308c5710ba21a414c8297015205cc62f8b3c90d3105c336866510c2170c2e38c5710ba235c3bb86210c4615bc247890f16791da620b866b0bd219942e185c716761fd43f7878d0ff620040a08ad10ffa1dd44ee8d8b04a209a413082570ee21df43f386f70e1e1bd41a48299052e0c6405480b9016a1da40be8d11023e20fc146861511fe2b1417c82e30e8603bc434800d0996113a568c4170cd62cec3fd81410cca20043c687ef0fea17a40e785c30b8e371c14c82971bbe388405480b9016a02ac0b9826904ae1dc43be877b18be1bdc387874d0fe60d242078ca709fe049c23a8d110d4a275c0ac86bb15a1371e0a0878d0fde1fd42e186f311ae1d343848777069e0d2431086230ade15fc2478493121e31443f98127194d2cee20b866b0bd219942e38b3b1172385445a8dc705320a5c054817318be241a710c5c7052e05cc2e18d150c421774702c56f0a55371e2e188d70eee317631086230ade123c48789069677105c33281411c0a2cec6e385c30b8e0a6414b80b90156061c0bb889b0f3a21cc3408c5c96772cec45f4e05882e17a433285c71b8e0a6414b80a902e6317c52182671bbf171c14b81730b8627745a9856f0e0e14ac47285dd1a29317613389dd16a615c438388e51a2d290e0a08ddf111d243e1c18c5d1945105e0e7890f14260afc0e78417103e073c52182bd10c5290e0e7880302fe09640a08b86921f0afc0e78417103e170c2e38803057a05fc47d886311ae09643bb8b87028222ec3378aa3118d105e15f841687270c44266864304de111c2cb8392882f0af420b890f141a073c5228a43118d377e1338d79808e299a487c417039e200c453887f0b86171c2f48da9118e377c6bc8e150fca230448788b315ea235c3bb862319f6303424b87230a8e179a487c5d90bae170c2e384c3128209bc05482990e9e235c0ce8777121e14aa6efc1cf1b5219da6dbc1b10e9d36a6466862f0c5a22044594d79839e32d44314a43917634245214417839e200c20b81cf0a8e23126b9c4c304ef109c65141c384ee070a47fc27711fd027e13b809e809f09dc0274d4584ee36da04bc277012d042613b810893a709dc4e94d1984ee3462549c2771525342e13b8d7892e709dc4b94cdd84ee337247bc27711ed201e13b8806949b09dc526400d84ee003255ec2771579003e13b800e954309dc5504a9984ee2a624c9c27713250fe613b83f8934709dc4d1491f84ee247a03fc27700fd105e0e78803082e14de2a88890882f073c68588c7082e22ec29b8d3f9a1222ca685c1cf10c6200c5dd8d0b06221f940e78cb510052eee10481cf0b8e19bc45d814104ce32d45c3834f0fca061c3838311177623442668af51165342e4b18a3e87e301b411183f10062047266bc59507192abe064838b089d0e360d8838d0a611db613b8aaf0ed92a6e13b8ac30edb00345e7472f804a113a14ec2fd1c0909be22380330891092613b8a9a839f09242f2826f08ca119c45788b7017a0a740e788c2853b17142e18990839f09dc2f2826f0492119c45b8465115e073c3ff82bf0b8e28cc42f8141151e16cc14e883f10361284146860f0fc21db41fc8d7b179d09be124846719ae0afc39782490c8e17b42348c63038a19dc1378d4499af1cbc12481cf0b8a170c3fd880108ca1fe44dec0bd1323127c4de472f84921cbc15f81c508ca28cc4c884690fd62cb441f8cd710ba152c4294cd7817a17142e3831f11de2d543798889116a1ccc6d84b2d838a0afc63183371a7a334a4c8c2bf038a11a444387eb122b152c45647eb8a2634fc01481d88e5f073c3fd81cf049211a423287f90e5e2dbc3f6472f839e171c0a0829d151e16cc24784a10fd61f9c6fd87c70c1e0bf45db45b384c2159e4c88af48a7b00cc017811a88bf144c4218b108703342446142498bca09240e787cc8493092470b81cf070227243fc80bd0492342c40087fd0a26159a14ec5c51bbe1cd43498a248493073c4e487fb07021fe405e86470bd617c415e87ed0cee050449387eb051a183c1248dfb0a26178c21587f90b8a171c66b8ae30b22383c62e4249851a0e7414e85dd0a32117c15882af138a14f417482490b650e0648a85e5039e109c323838107421cbc3ff8365057e31fc4a284810a022d1a397c915091e073c2e185c713922cb426084c310021cbc3e34b2d8c8e17940e78381122a152c5964a0f941e1bcc14c4b2d884e24842f589c9057a19dc3fe862d0c6a144c599898f1b52178a48ac5e5039e1f3448a81cf149202a45968d0b8b8e17ac4e4866f100215ec14c8ba791e2272a596c915039e29242138447006602a42e389210bd6272433787fd1002144c596829911ae1ddc4e5856f0b022ccc3f3819d06d924562f281cf122a1ffc5b8c2bf124124562f281cf0c8e0e042a58914951b0bec52b4915839e29242138447006602a432389210bd6272415e86770ffa)))) (q (q (ReplayFast.packedGroup 6 0x1dfe3bf840094ab234446d8a54848b09641a387050e0e24bc46889c111f5072e14682e1056609140e54117897a045a727c259069d393618883a69c9709945a04e49825a04dc3434e479b8202fa722c323191502fe05f8296846308c41a34e43826213e2720cbe912c223726c1c59f16312d3612c8b4c97bf05fc5ef40a58bee127c311877d0dea1dc44978297053e029414080c30cfa1a043528b4109be2a025efc8dd12c22f7a324c2a9034e360a2e1c1410b86127c4748649126d33163058cc48b5f146c2d74df9839e37e271fc0cd179d32462ef81c50052324271ec0c11961019e033811c9c77003400787609c731844309800e9c6f127c4bf4ab58c222ad271ac8c70bca230a719c4ed10a138c6006800f0ea9389e25d83889c4b0bec31f4d43902e163c6104c998c1232622e3c6110c260e222d7c1c70a75073e71385c7039e16bc6a187c09b3328ec3da4d43857e28ec669c5450f6916be50d8c630b5e071415f8d4319a627222e3ce270b8e34b62338d2c8b8f171c0e787a7039e2c7a2f3c8270711171e71386470a66179c7128e31039e170c2e387b70f621ef43e187bf157e0a5c4788d989c63073c3328a210f4e1efc2a787b4846304c41184e279c4e073c4df8e289c5f04ec4934e2d8f6a38ae2a887a69c4b073c71287a69c531f142f287c08727109c1c94e27839e1f142f287c10f4e2c84712cb2b161d32be25b8cae8a7f16ac28c853e941f02d45074e218c22209a70ec4c91841383e0778c20992307146a68c909b4310b464d8da09c0b011406f4df58ee627fa6f2cc611b8f178c28b836a953703bc54d4d4585fa0b8a692c4bd0c8133ce21384631be9334624789fe996b132425c8db4995f12fc2308d45001a0db448b4c2f88c20e246644c21801a003c0084bfd86d614b20dac00d0369136667d84d887130e3c1c48bbb801e0daa5c3c42714f92dfe0078b3b801a1d6257fc4c90b22261213ac27507f12abe28b85e2927b0e141b546b789962aba333c6670c1213ac2138461098224f413786410d6e142257dc025019d29f630a828d0bc526f63118991995e1df249fc5c30d1922a62a788be874f291449f41cf874e073c2f645438c82163c25e8ae6871b1da46f241cf8a8618741d389910cda073c49088a8839f2644335838d0a86073c2e285c30b8e2bec4de895915ea1bcc46b87330eee18842b785810af6205c57f88b4937b2bec1c689910a8634241d389bd1476221c2a288ae937b05042e181c5137a22b42bd8d8b13ba1df41288cf3195d26f60e2851314fa00a4147886c9323150c1d381cf0b8a170c4c888630ed224844de88b29323150c1c681cf0b8a170c2e389911166342457a88bb0de6235c39987770c4215bc2c0857b1bd2230457fc1a5185d26461d385430682187433b846d0be1150e0e78a0315f6105c1c685430cca19b471088608a87073c50185c71b66231c4488b03028216cc6af8991118a150c46085c50b8e164c0d28e0f0a61264605e81cf0b8a33445ea88c10e6a36c23b4c6750cda22ea2b3c51302e638121c6c38d0ace26443358c208acf1da46848aff0cda0e9c59d83a70ed21874490856696d30e3c6304b3b9242216257fc769071a073c401889115f634944594afb874e24823b4c38d039e280c4c886650cda1da44304991839e0e3443cc53710050e361d381cf13222bfc2168a030c3a21e4336866b071a379243cca030c3a22ec33a887894072bec50188c695ff073c67c895895f7199433588b8932317142e18afb017a264457d842d15fe1994336856710c12bfe0e785c71006231c58188cd028216cc5dd881e95f70e9c57d861d074e073c67c88b3186e159c42c4afb839e33e420bc8b30cca22c21d3c2bf074e0af46e38b3b0b8a171c20b87ed0ff21ff457a86f30e6636c43f984711c421fea20bc3a7057a371c20b8aff10b9105e2e3841715ea235c38483a71b8e099c5a98b68882f0e9c59d8b84874f0af459d83a70b8a171c20b87ed0ff202f457a8a77141a1bcc46b848f0ff61ccc3848d09168620043e38bfd06221f9c4b1c26116a5105e57d82bd1b8e2cec1d385c50b8e258c20b8859017a29dc506849f10b5105e6e382bd15f6258c30e8b3b196a105a4b1cb4916760e9c20b896308d2119c13385c715ea235c3848b53120d258e4b18b7e95f7371c59d85c50b8e144c5c387f915ea1bcc46b87330e121ddc50083730a5215bc57d8d8b10012bee15e87ed0b261f9c1308b5315f52e1e2898dc70b8a171c5c38af50de61ccc50083730a5238742e38af511ae1ddc2b78d8a9c3b144c2e285c715ea1bcc3998a0106e614a42b7852d02e602f41eb86f10dce1ad429082bd1c3a21842c9825d1012154410a8853003e11c41bd885b0e322d0c58386a100b938762a884670b8e2bd446b87090a42099c5a98e1c970f2cec20b8dc7057a21645c3861d196b119c1c64b8796762c3459d83a7082e11c445589638282099c65a8b8702fe258a710c5c715ea1bcc35a8a2492c722c440a87db0c120c444b14e1589922bf26efc2bd10b5371e1d385ea9a2b239468a4c21920e1fea59dc3a713392b463048311127d2ace54e8ab30fcd290e2ee843b0a5d1da65218800874f0afc3b440d781ae0e9a434c48f14911da620b866b0cda19943b488a9071b0e342b388b918421fea2b3c56710d122a60e785c50b86) (q (ReplayFast.packedGroup 6 0xd9c554808108262a6c14d43ff8b3e1a9a14dc60f017a0a346a282e102aa03bc14d83ff091e190c2b2881318e6164415982bf15650ffe0a084ff179a1d4214dc60f051a351407782e111b6234405e82931ba60a6c24785d30c82190c500856507fe0dcc4098c730b220fcc1598e6b023a17a406a8025075d2aa60a08a8f107e0c64190832315522a6e3078eb311fe0a3454d8d4495530504547883f0c1e236c05e861d10221a2c14682e103be2aa458987e700e20afc19b82050aa628ec58c88df101d2c4e05e8551030e06147564aa991b62e244688dd30536123c24e8b190b9a17443218cf70ade1a9a362c02f09e7050405e8bd088ff127420584fe83af07140eb423199ee331c1188e8288a30afc0e282788463095c2798c868403333c1a68cc709be2e2a0fecb391959019e26f8cf6805f00bc18f883f00ce0bec17e87a90f4a351c09d84a1169a1e9c15f8a3b0f6a27fc0e1ca550e91019e18f883f051a183c18c87890f621edc17180e300ce2b0c0e187a51a8e04ec25080fd0d8a1b0c46b87070e92391c4ff87a71b661ed20e1c60f1d6603bc71d4067863e20fc307828d06320b8c07187a900ce1e946a3813b094203f4361870704c20d3a033c7a906320c7c41f828d0c1e0b8430e80670f4e0afc19b8071040a15ac22885e280cf183c146831905c603bc07a80e305c2077c3c487b10f6e0a4c1188013018603543b08b4d040207f409481c31c76019c03f423182fe098411887f70e0a1c1c23f86e311a2083c44a82970ae62f92118c17f04c20c841918b410f6623ec37886e7041a225466a402f805e08c418882fb0f4a2afc3d64231805e2aa411887ac957f351c717423198362afc11888ef0dd624bc58942318f121ec43db80c3016208c43c38b12846309fc1184b138c062c4a732c4cf097a38ea55fc1730f4e2afc7318593183b2ccc3e04c1b8c06237472086eb0f4e24bc5894aa98f121ec43db8aa90f4a351c09d84a117c61c14383892f0d86234446d80ff053e0a6400e85cd0ba60a0414189c10c9e10dc34484dd0b3e0f6c1dd4aa9805e3abc4c98aa9183a306c054812906921c14383892f11a20a642e68b1293271efc2a687a6805f1ea44c987a5005e0bf4732402f8f5200bc732ce650f592c4e585864f16261f02732cbdf0f4e180c13088c9163a1c143e08d83925e193c589c59d18c5264e6a3813b094239743d382bf0dbb28ec65c87b4805f00bc3d28d4709422f8c0f8ca550e0d00be3d488c90e0e234413087890f621edc0178a5505320a7c140828312ae06243448d82805f1ea430e80a903e205cc0bf818b0f4e1efc038802f099e12f474c8e3a80c31454295402f8c1e190c42185911c7603bc08d8761005e018429685df132507c606187890f621edc0f8813102860f4613088c90e0e234414b87b31626255a0f8c60f05921e243d883491cca1c14383870d09ba24bc37188d111b61d3414b85cd0ba60a043d9864f0dba0f44321856f04c2167c2d281f1041d0f463d887b7091e133c25e84ff086238ec1e885530e453ace2678eb18b2e190a60dc60f0c3a025c32185970b1e38ec0778c1b02313abe30e80971cfe1d8208bc0ef022e046c03281549ba723446e94c1d8c1e187404b8643183a165c2c781551c76019467e4ead82ee2eba755c67d0d2e0122754ca551d4f1abc50c4e7b850639ea2dec5bd0c9d3a963d982969553187404b84cf097a38ec3b0858f03f62aa21b3c36706c621ac50087b097eb14c4295838717e929861c18a61119e112a72bc70f0dea0d3c0578e569d47177c1544ea184c22c72544c5150b162a22661c4291985363615689711b19345637a8d149a6b19dc4a24649855206a4324464b8d4a1a1c69a80be8a6b192c29a42318e1e1bd437f82309d3f28ec4294e9d947620a274dca3b0fa90e562c981a51cfe0e542984e998a2a162c2954e4389be390a118c603080208c446e45bd869a13fc11a85bc9cf702c473d4e9782860d3404884fe9d2b069c1564cb984c232e44ff411785fa045a749c26b1b9d3a463d98179052d347e524844b07060d9468f8c7e9d1f17742f58383136e18d422746b78bc22ffc154410982120be42f085d908520dbc17086b703f60032746c44f0152262a745c3eb0b353a265f187ca9d0f0a444954e858276129c73a4cb1894204ec4a785cb1961331e67b8cc70c9d3a0e32986510c0233da740c30f0622201273fc60f05fa2edc25e84cf00d606c4363800c950f17dc24f86230efa1c3c12a86f50d0e2a1c0524e7d8dba1c8c0f888949cf7108c53b4e79835a0aaa73bc1ad0ea9022e04584fe9c3b12e470e4cb18c0632c441f80a91ce539d647685da9233096448c4e73851220b208bc0ef022d39c60d980109cdf164c7124e6d91fe1ce2735c81906ee203a5ffc1b317fd349e69386a4983323bc42688ff10ae207a19fcbbd183105c60de89f70a2e0cfc16a81709cd3066c30d4e6785f62012732c3490e0a1c1c49788d113820a5a731c2671639385625c8e149cc31df472fc70f0dea391a72ec17f1312297a725c2f31039391e72580af9c8e0a0c0574e4b84aa39241a48e4b069d396e2538de29cb30bdc1524e5784ca1a1a5eec4dd17b9395625087e49b3f065c6cf4e53832e069c3af4b0981520aa2368c36f0da116a632785a90b4e2c22728c1b3033e0042712c60f1c49) (ReplayFast.packedGroup 6 0x16942cf841f15e2214c27f813f11bd159e30788430b22234c57e44ab8c9e2c2c2ce8c6310bd019e32780670ca1107e219841f0b961944585846909b62ab442f406389ea036a017c063005e1eec45588b10bee224c43587990cee12ac2598267030a2d4c4ee87070ae223444728d171a1e3702255c5f7112621ac3cc84ab04ce12ce50d87f889572d4c4ee87070ae223444728d131a2d11463ee8b4f084b12b473a43ff8bee1bac46b892f0e121ddc327834904aa304c4e585db025e1a941ee8555092e1c82122c4a11d5102863578a2480c700bc03183230642091405086771172286c3cd886f112e1fec70083d1852a05dc0c2839513961df438786f5182634421cac0bd0afe15c414d8707182634444a488d7092e1ddc2ed429b91a2378c14c849717c90a562fb80bd0372262c46b813d0eee176c6068cfb1a350916017806306460c8405080bd0cee342443d87a11146091450d8800848b05041338b53131631e4383870902ee234435880a5960e3442050c6770f6e1ec43c487bd0f86127c2ed877d0e1e286c3d387f7014a06145434063805e018c27980630cee22e405081ff94361fea050cbe70a9a090c38388b50b46234447288b70372159c4e540638f7a1f0c2fb849f0bb61dc43be892f0e1e193c5858be70b3a1f0463187a6805f00bc45587bb0282018c050883f0c060c7c2008705125e193c2ce81ff157e1f6a0ffc8ab0f7605042008705125e2dac1888295102902860a082fb05fa20543ed8963016a1a3a031c02f115607fc3ed8063157e20fa031c7db02a622ac3dd81410c1e091418c828d05c6038c14d8209159e13941ca87f9057e28ec436895d01e22af4025806301420f0420d4395816a24a413387071bde1b0c0c380fd091e382214dc60f051a0b8c07182e1016a050440a8d5d12c62d346f787070ff2062c36182bf115a03f419b89f7091e210c10242458fb602d45f1870711a20a7c12283950ff21f6c5f1870711a21c1449789bf05360a621cac3950a8e22ba122c7db016a050440a8d5d169a1fe43ed8be30e0e23444df8299115e168c4ab41ff83fe091418c831f153620fa122c1ff005e22ac3dd8141048a20fc30184010e0a24bc5b5864f115e16741e88c630ff10f46455814108021c144978b6b115e39041cac173030e2de2122c245005e07fc1ca8db3110d091601781ff048a1fe21cac3a1072a2452122c8ff10da39fc5c241ff805e22ac3dd81410c3a20546ae89630e1a1d341228319063e0c8c190883f051a183c17182e101de07fc3fc8071057e0cdc10285651476295c668888683ff077c45589630e0e1b8c07a814111261e640bf8b4d0722225410680b90ade335452b8081099e25740ff8ae6848b00bc3dd88151156258c382892f1aba091441f8603163a193c2ce8295915e318c5ef87f8848b0b2401787bb11560a3412287f9057e0cdc4ae8081057e20544b18705125e35740a08c79052a27ac5aa81c50537173458588ae852b20544b1870711a21c144978141112621ac3cc80ab05360a544e084df07a10a6e49788151aba224c4358799052e05cc0bc84510d021a0c45785a31616172430084250b06102c6434245902a22ac4b1870711a21b8c6ae889310d61e640bf889d0b3e169457c82451a260a0426e8e7c805f00bc3de83ff0535126612c817f13120d12239c421084603aa1ffc3ff05f60c44422831f08e50ffe05e881704c20ffc41f82fd0fba2d3c2398def0b662d341a78323064205cc0bc818905061fec384887d057e1ac40408337120a35a21ffcad7063e235c38488c887af0f5c23c84b2853700bc3de829b06320c7c41f828d0c1e0b8c17080e303be1b1454d87dd169e02f43cd886f112e2b3405e86c311a2295407c8af50372123c24c84ab003a17342e882810506190c340856f07fd1b1618c831f107e183c14682e301c60c8419180bd102e098436287dd169e37bc2d9834f02f20624141870710fa1b0c02b80f88d8b205c130831f107e183c18c828d05c603bc40b82e103be02f43cd886f112e1b14383834f027a2d0436386f30de21ccc373873b18e6308415984cf057e190c3fd856f07211cee30782e10aca15ac52b85e3091e3772363caf51bb606e2362c0bd11a229540dc848f0316190c45a858b0b22308214dc02f0f7a1e6c44b84730536211456b8c830c0609fc375813d025e1bdc49782cd13da194423d8ae488e72d3c1a487050e0e24bc4688af5037217340b98b0b116e26fc3fd817f030e205c4c688b4853703d4307861d0d8e205c75984730d5e0a6a239c0f5017a1e6c437861d11a2236c52a8af50372174c140828302e628041eb86c5004611cc340873b09651b1e05e826111921c14383892f11a2236c57a85d313822ecc4ab429b8fba183c75988ff017a0fe403280db02520a6c61086c5079206c40d1865a8d8b23fc61086c700d60f22112c58f03f608921b3ce7f07910a6e25e8dd8805f00bc0a08a8f107e0a6c17d82fd017a3a9c05e8a5509421a9c3e4429b8d8a0c640178141151e20fc05e829b1d4e183c05e88d111b6295457a81b906ce2e2424784a1093a09f42e685d10ba6190c3c587d705c228042b781df00461ecc1ffc3ff0e450a6e01780bd1d4e00bc05e829b0d4f2ce44b1429b8d8a0c640178141151e20fc14d8a9b0f1d0a6e0178141151e20fc362831911b6))) (q (q (ReplayFast.packedGroup 6 0xf42b38319063e20fc15f828d0c1e0b8419b89f705c6271474e840f00e21f2c07889db14120f2c52b8d77106501c615f8e9d00e2173a2b3c02f106200f421887e90ace1f2c29a87510e1e3a2229ac4a10a69159e0178831007a10c43f48141105620943c88567093a12442e887470ea224bc387834d199e09a466384df0b75174601784310fd2174425241c98fd220c40a0823f08aa2014130834d0e0a24bc32985a3039220d22e8c02f106200f421887e90ace123c0a08ca708aa173e2a5883288ab136c3f48071107e08fc4028261163a20d415f8205143508fe0d2823e80e31874038843308a9159e29a853d9b861d4229ac14109eb27fc252c2bf1d3911563078b510c86133c5808a890eb508061a68269040110ce25e885087b720a441f8603063e11a432783ed0ca216741ce8adb09b62bb212ac0b70d5e1ac436188db0e1203fc21c834f06920954609801f07b609646344431805e107e59781cd1bfe2cac1b3c54710690576017815d106109761ce845f165d07ae5a8864317ea133c0b18b010eb615ac593415d839a380c0a088250f2232b42a887050e0e1c34414892f11b61d345ee84ff080e102c209854700ce20d42e58469073a2a7c218404d861a0d1c12c87a8807b1ef401787ab009a00f425087a5014a05743d340a5861e02946b8415d805e1eac3de804d007a12843d2830f02ba2f8459082b912dd057601787ab0f7a013401e84a10f4a0c3c031404d86320c7c41f828705720acc17b882d054a05840188760807b00bc3de87ab0f121ec43db803d015201343d382c5014a1e9409d8cb109ba137c51d87b513fe1d1c3a88749125e1c3c46d834d199e10e41348375198d0296187891317c1013601e8b21039a00bc3d5861d009a2c9418782f702a620fc1bf8e630c763072026c7bd035e0a8c0cf87a917c21e9409d86dc807b00bc3de87ab009a1efc01e87a7058a026e2a58d98807b1efc3c487b100c60c3c18682f7007a1e943d4883f0e0a1c1c386813b15de15f4301892f0dc61d34252825b00cd018e14382b9054d013601787ab009a257c3d3404d805e1ef43d5861d039a0134187830d05ee054c3d287a906fe04ec31c8cb914421ed2026cb250366067c3b0403d861a353c1a3402f805e1ebc42d8859007a01066848860807b00f4052802f10b621643d780bd0082013441d832701361fb413f86030f5e2164031885d02ba07ac4688af483d7124424e80bd0f26213c357878301b604fc27a8cf70c9905763f682bf04fe02f470c856680c703d441d80bd15ae1bac37986f7125e1ad4399874d00c6057204dc18710ba05cc0bf88090b262ccc5a4404190b61ebc42c80bd008201363e7813509422954566404186320bf402687ed008221740c58a9b101101360c3817f0136217440486c511fe0d9a01ec0a5063200bc42d88590f5e02f401e848f09421f3c0dc86eb0de624bc35a804d0fda07ac3418063857e20ec3018a1b040a217c0318b90840b144c6488cee83d70bf40f5404d805e1ebc42c885b03721bcc35a803d09421f3c24780a50c3a02f422a82fd009a2d720f5c61d00e2295c307828d05c2159454d82bf066e0812026c8430632183c20f403d805e216c05288590f5e02f46e987490f0606e437586f30dee1ccc01e87ed1026187407a815d107601c4020875f009a21720aecb05087210cc3c9884f10aa27b419382bf1476214c207837909fe04fc35288df0d7619f40f58c2480830bf429e403d8f5e02f442d81b90de61ccc21985cf08721bac37b8dd30f061d24357875306321e4c42a8b070a9a2e3c42e87cf04ba20ec4f683270d161a9438d87190d76309406e80470082214c1bd8baf007a2cac5e4815d0a6a217a12ec2fd04b9159e50e8e9e809b10e450e837310a6013423483ad073a150442f453d8c3a183c038875f151206ac362853d0c8512ae2c8864284bb183c21c837304ba1b1420fc6430b222bf4077828d05c509762c5871e814b00bc42d825d0f5e2164052848f09421f3c04d87ed083e20ec56b86eb125e1cea20fc7ed014a12843e7848f02e6187405e860f05fa01c4321856f0a7a21740c6818b10123acc2c78afd01de12ac2e6890d083d12ae248849d0f26213c42a84ab0f0e1e1437a8af504fa17443d982e70e46077c367441f8b96148c500409b82fe364404d40a5817a1e4c427885514aa1abc3a48783083e1cd437a8af50b9a0a044e0864f09be12ac2d287ed030a029211fc59319b1026e0b9861d039a061c0bf885d10122edc2c988431bc2183c57e89d5145227cc11f809b04f514f62c5859115fa03bc3af85670bbe14f429645678b16164457e80ef0c1e2edc1738567048e3512409cb8f0f9d1b1626784bd15f90976017825d10b1180630789a084bb09743f6885b0f5e02f40dc86f30e9a1bac4978733083e12843e7848f0e7620ec17e8a570d8a187403882fd125e0afc255828d066e172c300473b8c0612aa362c85b0f5e02f40dc86f30e9a1bac4978733083e12843e7831104ba1fb4247860f176e1a0e42e854b1b66214a12ec85b0f5e02f40dc86f30e9a1bac4978733083e12843e7849d091e2e2437886e70d6a1e4c4278855160e019c2e586030bfe20ec58c82fd14ae1a842b78b650a9a21742c9880904ba0852300c56710ba36c474f441f97121e4c42788550866172c328864f09be) (ReplayFast.packedGroup 6 0x16c0334407841603a404b817305120dd415287c305ea213c3f143d38cee238a105c09701d2082a1bac2891cb1082e18f883f05720a240b982a9054a02a417b82f305ea1f0c40e8b4f0fc6128450c86af0d621b0c38480ff04160d3a074c0e90c8e0d04216802f07a61eac04b82bf06ea1fa21e9c61d0c8e0d0454243758282127c2ed877d0e1e1a4c5f88b5281d30ae42fb809702e603a4474831f107e0a2415480a90b7903a624f861d012e05cc32383410f121ec42ed87710eee1dec4af892f0e621d343da8411187a02a45c480e9107e0c7c540849f0bb61dc449785f7063e13743bd874d08221ddc398843906ea019a074c49f0bb61dec3a68e430eee1cc43be86c90e1e1edc3c4817305920a2415482a501520bcc17a8a5b0f521e94211813b137203b407f86bf04160b94190834a812f191c1a0842d005e00f44ab82b90c8e0d04216803d005e255c1438647068210b401e80e9012e20043e183d3107e180c18f8beb0e0a1c2449786b112be223c203849d0c9e1674328814110f61e8463188c31c0a16a2203c31f0c062fac382892f0c9e16740a0870d0e9a194443d87a109fe104420485a918c6230a1e9c647068210b401e80e9012e200401789570f86101c3f1884f09420f4a203c2f51a710f4e0748647068210b401e8097100200bc4ab87c302820c6419b82b313ee1acc0a987e3016e286435786b10d861c243a580ff069e13fc02a8251080e01fc3c0876483770c2c15288a9054d025e3238341085a00f407487c3005e255c04b883f105a1f8c0dd895f111e011c409881d06160f4c1458ba90ec9204e0a0853d973a297a1e9c30b054a0a9c0188e68812f191c1a0842d007a00bc4ab80e90f8606ec0a0828907a612843f182f5054a0a9c01880a90eca025c409881c87a7191c1a0842d005e00f44ab80e90f8606ec29e83d2915300c45cf43d38c8e0d04216802f007a255c14480e90f8606ec0a08bdd09fe257c44788a9103a213c12c87e3195a0bd447a83d291530a240f388a88d670a2417a8b99054906ee18f884b05120c6415981bb0282191c1a0895f111e011c35982590a9e20740f388be8c370a1c15481b3033e186a0f3c2f3035e0a92074c49f0bee191c1a0842d005e00f44ab80e906320c7c41f828903ce246416282b312ba188c3d287738ef604ec11aca3b0e9a27fc3da41e78c8e0d0421680e9093e17dc017803d12ae050415c877309fe079c048823483cf348c24f814109fe2f2c19183210bee237c311877d0eee1c3c34986e90e622d4c5ed8c0504b22d0435286991432037c05b80bb1a3a01242048b150c9a15e40f3821291bf050418f883f093e237c4c68a3b13fe203a4c6c28905e631b415282a7006226260cd874291bf050424f85f70c8e0d0446f895f101e011c4de495f88d229a246fc31f107e0a2417982a7054a00c40d7819b0b4f15343aa42358c46239c5a940e9893e17dc3238341085a00bc01e895701d21e2448c87b7058a188c3b8877d0eee1dec51d892f0e1e1cc43a687b50c9e3a5c1a38e450b3a08d41438c630f82169c6b78b0911bd0f4e38486b10e0e236c382892f028209941e94919805e00f44ab87c30f4e127c48c8319063e20fc14382b90566176c3be870f12ba1e9409d834f04b21ea417988ea92bb0bd40318b2502c22f8248cc03d0f86127c01789571d0a1e944ae82b91d0a24643d2495d8f860c2c2ed87a911ca1c1c52f4919850e0a940318be10336067c3d489190f7d255e33b865b9436196a3b9c49f0bee1dca32dca211bfd194e06387648b7b25f475340e98bee23a2038ce430b7900f601e80710ca6196c07a8153120a03a4486c5d1137e205c45b8261163a20fc17b8d671649241618c831f107e234e143860f05ee1d4a074c0b701ea234c072c0f511d60bdc422860302661fec12c83450e0e1b0c382892f0f3621bc30e837f0c9e123c07d80e501fe03a402b805b19ed23ae0318a2f1649234e15c8287102e0c344c38a2f00c5196e32980710fba0c3c32d889d9226358c008465b8ca6196c03844ab899e12aa32dc7dd061e018c5928c0f033e196a44ac287056e25c460782a690a32f1c52c465380e200f4329830f05ee054c41f8851105b128405b831f105921460a082f7107e0c7c1a487090d622f4c1878851137e3a843f0485185720bdc187861d0f8e0dfc06f8639008e2bac2f7484f894202dc416c14110591e4e2078a088ca700f403887930ca520b65f1808b811619f2329c1410ca60d22409c25913d119f6386874d028219f23c9c319063e20fc144860f0ea70b840318b250062058c5e7426582822c1c13289e68e770d34329c7090d62194c06d471f8f8e1f9c47f80c70e85022e384870d0d621d3404580e08e3709a42098a228e07031c381436386c6006c1338cf706ea012238cc031179d1b764898a79034e068439f46c58c06253c26e847f180a019a353c4df1c86253c3a4868391b6296233ec4ff17ba1c143838709125e236c35883d397b610e452c83d306c6019a329c0a900c5193600a8cd481f70d3c47580fc81671a4c36480b300be03ea2e8c287146910c648180e080e300f40178831086201c42b3831f107e0bf417d87cb100a02dc35345678fd205042b387cb0a6a16ee49c83488acf1fa417e8e81107e180c1308963163a1c146c1883480e300bc21887e91062)) (q (ReplayFast.packedGroup 6 0x2b945c8401986460c8414a80bd03d604f41a787070e120574358801901b107ae1918321052a168c2fb8b410d161cac0e48cff0ae233ec3bc85450e5a074620a85c0839302f424b86230efa1ddc37a873115ea26d4011c0230f65063e2fb81750572151c3cf889f10ee20d43e080bd03060ffc1218be70372167c383818511ca303414d418384ce0c8419183d082f707d413d410d84ce2014405878f102204320bac00902ea1ffc5d0817a830329d425480bd18d60de40ae417b8a8a1fca0bac0090a8e2e846ea415d91ca33ec14d411782661092086c295030a05dc1ca40fb9252239c48540ed84ce2c6a075ccf503b103a65d0873881cb125c311409783522ffa033c47d084603b202bc2f71c9500f601e81a1032e069c39f403d8fce06b44c440098012191c1a0842d005e20c401e88b900ae24343fd403d8012015c3fd8647068210b40178831058a1ef401e809708a203d40338817050e039438388e5130222d40d48171181e30f2072c647068210b40178009106200f43de809700ce232440b4097863e211417b82f511721f745a785f700e312b405b8cec80cf0bcc04b831f108900f60048647068210b4017883100ce22e4665803c80cf019c00480570ff6191c1a0842d005e20c43de889d08a1015e00483410c8e1ef4216802f1062015c0388097102e073407488b9061e1f740a980b701c903a63238341085a00bc00488310f7a015c0388097102e096422880b3868e1c1c47285811ad9029609e86a4812f0c341858451117101c60048647068210b401788311996191c1a0842d0012015c01e88b90bee022c0048647068210b401e88b90f7a015c22880f5005e20c40388009102e191c1a0842d005e20c40cd8b248117297c38388e5154501c6607806280af0d0432380090f7a10b40178831063e211403382f705e60bd445c88170fba2d3c2fb805680cf191c1a0842d005e0024418831f108a0a2418c804c80af09642568c32809b0ae45928063056600c40b0801080130d04323842d005e01343d58141105620943c880e9106e025c0b980a501661fa42b3800917d61c14384870d125e1ac43a68bdd08fe13d4247807100ae038400c8067008a1292033c067046217fc26f867b194e1a5402440718ade15f43218a051065015e1a08647085a00bc02687ab017602b40a080e9012e20dc05280b30fd2159c0048beb0e1a1d3427a848f0e161cb413080fb0f9620ac412879100ae104c2e084fd0b3e115458c883302f61a2202bc3410c8e10b4017804d0f5602ec056814101d2025c41b80a501661fa42b3800917d61c14386874d09ea123c23f8bdd125e03ec3e5882b104a1e4403382310bfe137c58c8ca70d1220a40bd81c9106500260268647068210b401780e9106e1eac0598097014a050441588250f220024038883f0c06015c248849d01161c14384892f0d620f6c5fc80668117180c0a088250f220d34134806717aa1e1a02bc1410d4e015a038c009009a191c1a0842d005e201404b87ab01d220dc05280b30fd2159c07d87cb0c1e3acc038848f14ae08fc2c78833160203bc5f587050e0e24bc46d848d0a4610d2038c08b17d500260268647068210b40178805012e1eac0748837014a02cc3f4856701f6050441588250f2202a405680bb021a20fc3018071091e124424e842f047e20cc004850d0e0e1d243c1820080e3050438d80710e0a1c1c386892f11b61d3436240718c0605044a784dd09be1c6c0568ccf0d4a1aec68e80eb050a056416986fd0df21d343c18070821b01343238341085a00bc04b87ab01d220dc05280b30ace03ec3e5860f1d6604342478a570b1e045c580410d81d2191c1a0842d005e013441b80970f56029405987e90ace03ec3e5860f1d6605040b9810d0e1a1d3427a410d8f961eac0a0883706820d341288225160212f408b40fb8fd2050441588250f2202dc25085350d4e1d24341805681670d04323842d005e025c02680e9106e02943d58141105620943c880b30f9603ec74082fd030205d45f5883f0e0a1c2438686030dee24bc358874d0c9e2e0c5ee810d140e0f6a086c0ad1a3a19fc1678239176103ee0268647068210b401780e9106e1eac04b80a50aa2151c414883502ba123c12e40b381ea02dc2508e8904ca19f2052c7ab014a1fa415f831f10420a3418c82b3038a20d42a28e9c814b0c7c410814110561e4405282fd0f9602dc250825501b5029618f8821051a183c18c82e305c2038c0528259030620cc05987cb01de07ac5a540b3828202dc25080fa814b0c6418f88210c1e0a3417180e30282201454d8acf0f9602dc05287510d26074407040a5816e1544250832306420504415879108fe13fc2098b410d4a1c5c34e875b0166004c39a84390a9a0dea045c1410115015e0a0871b0cfa333c03d8695069a253c26e80570e8e1d443a4892f0d26236c32780e106c610e202bc1410e3619f466789ff08fe08043c38693031e0382026c2b9012e05cc074820b009a015c61e80a916722faa02bc7c30f4e02943d28be30276128411a870c809b101c02b804c80b7194c3f14057841603a404b8173068210b45928c3d01522fac132867d091e27540868152809b1ec407487c30f12101c41f86030416025c0b98287164a30f44c3830f009a02a43d487a50e0a1c1c09d84a1125e2bbc36180ff00ae) (ReplayFast.packedGroup 6 0x20ba27ac40d115a15343fc44c7910e12962a887f887bb17dc0e78e5f0efa1e1c4e586230936193c1ee85550e4602bc46b870917cd124637a8d0088ab176430b86190712111a1e8c455094a0f444e487a687a31eac25284c70f86073c00487bb16420f4426484b91c76162c28a89b7161d0f4659081cf00121eec70b87bd0a8e1f0427a813b0f4a124438388d10aa21ed44e88ca31a060f42248cbe917ce1eb418c828d0c1e124227ac2670aa21ed44e8838302e63a32248c2fd108612ac24844c7894a1eac263861d09bb191c1a08864898f073c00487bb098e2c8458f85510f6a243c682856f174d131e2fb87b70f621e2424784c30c4639843d244a58f56073c0048d9a893b0a3417c8ac50923373471d448d81921d8222ac2b908a911f65b887a688ab103449087ba885f0f74360440d881a115404b83410012179441a842f14360afc25282050b9d10be04b842f0011115604b8009039e179441a8455057e2cb42f844558012073c04b842f8bca20d43f48df910522cac597440d839e0022105c2b7054a0a9c4b8871883fb15ac0b7851e812f07f4105840d0c8e002415c85c50bca2414527842f01ea0c3c5928063012e114451d8dfb1392116448f44518ffe244c621442f85722d3c2178a3b137e1fcc3fd87c7081e2d0c2508934885f2d3c15c87ff116e1f842e88a3b0942206c65c888c884b00340078bce83fb1034133820b00120ae42e281fd107e0c7c5278a3b0aa222240a08cad0e0e236c5a187d5061e1cea0fec2b91ce602a45278a3b11a60c64133855103fa2222105c647068200240e783d304162e343f4420b80120f4c2f281cf106a20dc133820b107e0c7c1a3829b0e0e20144728d8b127e15bc4198da71665082e00481cf07a6191c2f288350a9a082c41943d38c8e0f4a211ca3b08450f4e1a080fb07a5108e2a887d4881b00240e787ab0572191c6cc840d1c511086450867711c110364df8e2a8813108435143c185fa0bec3e4408f8782023a0b8c19902e1101e15f8d3c8287050c38d40838072020a0f3c28903cd0de6304837882e30a3c0b84083810619321ffc8ff17b10f6e17e8a9a87a311bc747404d850e01321dec3111d650ed6289852c8737145c4fa4395898238721bccda9148906fe18181be86c70bdc733436181620d361418298826f03c46ac40f9826e0d3a05fc6f50d9202fc14c80f9003a1eca169c13316e900661408018859f068418583bc853709844ef81da852b172c42841d98176012406f40eb8a8e1e9a014c2c5035207640758ea300510a160d48b2484f719bc6374265858a1eaa052c12f014900663d98d11046a1b52004c0191142002212ec68d0ee22fec3be425588e22722121c66f141500660048a15003108fe305860d0fb107b6263860083d715bc4e541c7835a29aa04fc6af01b901c609980708033006404f8801038e07ac0f6823f0a262f9c118870702e614b41b98c6a847f22fc0c38230846b04bc5fb423197ce25840dc41ed813e200400c8647063e20fc5cb8bed172507ae04f800901f620da0e3c09f0f85060e09984ad04aa312a04fc5f7003207b404f878d0fde1fd40c187e9017a071c11a851303d612a424b823119f6272c391856f166605cc68986eb11ae24bc384864f0b720d1a11ac7f50fde1e342fb87750ffa272c3b8877d125e1c3c37a864f06922bd40dc85a5025e04f4140818d1a21071e05e87f50fde1e342fb83210646071c28981eb0952125c11889cb18a215bc6e582948463144c3be87770dea1cc40dc81730a5a0dcc32a41c786460c843ba87fd13961df438786f515ea06e41408283031a356c4c1410d807a04320c1c0fb001104363f3871f14d503ee15c89a6813f07b42fb801904ce027c1fb83fd175a1e1c3c187850a9a1bd4472872d1136076c2e08513102215bc2958173035e06e4415409f83da17dc00c81c7017a027c1218be70b3e1c1c46888e51bc62bd40dc8c0d1396125c1418173030e15bc599818f0f3a254a04fc54d046217dc05e851303d6125c254831f107e0c8c1908319052603ec1338647051a027c3be81db19f6272c086856f166605cc0d8819d131604f46138ac506da2c4204fc513063e20fc1918321063217dc07d870f0dea304c57a81b905020a0c0b9817f030a2ccc29683eb0306163411a809f05f237340068360846b1e2c3e88d108307202c3c781828463063c3ce818284031f7c40c88ff1b2e39dc53541c7838e0802112ce6d101d071e0f680190c8e00242fb80fb063e20fc2a681c7134e0ae4105c55117da20a20e3c28d063220cc3ef82b905ea0acc15381c71b2907b63d381ed0403099c2fb83470e0a1c1c49788e50c9e16dc4e541ed80320c7c41f86470a9a15443df8bed0f6907ae311877d0eee1bd4398829f053205cc2e9852d06e610da0e4c57f1275063e2a688728033006440081758a8e230a06ccd3b0d7a2fba021c13d1826010c4f2401982ea002427885f7031e1e343f787f50ffe168c15c87e90f4e02f400c8b0b0f0e1e0c38786f511ca378c1a3834915ae303424b8257025e072200cc5f706420c8c00c826916821a2c3a280d91a52272c3b8892f07362e420e4cd2904d21a9436d826118a21c843b8877d0a1e157437a81ed05022bd206cc0bd092e0724564401986460c8405e85a30bee00641da84a90afe378c4998783081a))))) (q (q (q (ReplayFast.packedGroup 6 0xd0418b839f02e902fe1c184710986298c65184550192041c2ee82e9179e058c4bd4019894a045c0c7838301da073c23885f708ba1dc43be892f175a090405f831f003220fa05fc5f705362c2c3f3839f0ffd0066164811708e203b425283d1031e0e0c22e877d039e17dc3b8892f175a09043f7878d0d921bd43878323064209743f382f90f8e04cc05a834f053e0a64134828300322d04352801d017e1aec69b425d85260d041048261062e0d3c26182351946344c2ee817312f5090638783d1022e09045f38be912520c6441f825d0caa1e3c2d1878a84bb1f442d1880a84830a4c1a0820903b605fc18b877d0922298a0c7c0ed04820f440e785f7031e20fc18f825f04ba1ff212fc54d17d2226c217418f831e1fd43c687ef0ffa10843e382f90fce097c14d418f831e15343ce889b05621df44e581db0afe20641cb82f90fbd129607681cf001222c407681cf001213c408b84a504aa1fe2252c5f710d6224c3cc81cf07a20ac43be87871396076c2ed8cfb0afe20541cb87db09620be423a8b5f107d0e5e67d892909361c1c1cb872286cf17dc0e7800910d6224c3cc868d0efa1434158c70f0caa2f9a076c1170486045c12a81170c9a0ac427188370bee0d043f48367098603b4651890f06261774110897a86cf1fa408b8341062e0d9c1cfc38313a208844c740ed88e212941c184c314c6328c48780c9020e17742f0875b12f6058c0b082e906320e7c076883489c7045c12a897886eb1f1c18587e68563312408b427b83da1f2c17c880483db0bd417987c8822f07b45b881ed022e138c0f6811707a20b14158827b143606a41ba883f081a22ac27388af076a2ccc53f863700660ab2273c141068225342e88d5c85630ac430d4401861e358c489886c8563103448a41ed83da045c1e886471bfa17fc20687f908ca28543fd81410d061fa40e784e7091220fc1b286030802144c2f88705125e193c1588baa8d0717fc206852b0ff117fe6fe81ed022e0f4432385ff08ca1a5450a84e7107e1544414888904fe1a0c5aa87d50152269234ac52b0bfd1a26206802f905e073c017461b881a221a280c17f148d00be323802f105d0e4e0c388dc83db045c1e88647063e20fc1c981ed120a139c27141ed87a2045c18f883f0726191c48281ed09cf109c232860f051a24ac28983650a02130427341ed83da073c27e41ed8012191c1a087f9105e00bc33781ed1cde1f6c40a8133016a2d321c9c393120a2dc4271459f84c2062c6f744e38c8e0d0427e81cf04f600ba1c9c90509c61fcc414888b039e061c004888708ca0e4c133859e8727109c30784cd07260bf42b3864319923a1c28e8e8a8b3f37bc3ea4555892615522bac287120115562c485790775137630b8826884304cc05a80db0d5e23442ba829e84bf0c84191898103161df412f870f0dea0d3c6898234872f234432941178842045c26e83970aaa191c1a08a1b057e34d410288b11c6a00222aac9c9165a191c71a80091162119428044dd822e1034458846d13920e5e08b88011726045e1cb811709b910be341827f039e17dc3828369085d12262138c7f168e12042448cc904de3792280c427051a0d9463f8b4709021864664826f1b8d045e232811687bb0a3415c8554872f045c23689c90c36045c21083d10a0220fc34183dd063e073c23685f703d61f1c26184271492167c0548c1f072e23ba341c133016a249a0f5c31f17ce3904383817311ca07ac59943dd88da0f72217c27f063e073c2fb87050e0e1bdc49788d111ca0b3454088ef139625fc092847b015610ba1eec27f063e073c2fb83dd01ea1a0c3ff88770f3e2f9c72087050e0e05dc0c286f7125e23441668a8111de049423d80ab0cfd1a0e13f85f716d61e1c3c184271a29140608b842108da0a3434185130bd6109c2f1861708aa140465743dd8d121ffc44f88770f3e0f743f046898bee03b458587c70f0e04cc53944e7884e139c4138c2e8d0719f46ea87fe8cfb15142a387f28c37045c23689c9022e11b45988dfe894b185c30c8455097e2c0208bc6470682129408b85c3839e00ba08bc4a50c8e0d0408b8677143514f66ce80d0822f129421083d10c8e045c41f831f081a221c41788ab0ff205041a487090d62285c05481838572186a08bc183022e221c41788ab0ff2011c0a082b903ce14f440a41178bee045c47488310fba0ae417a8b2512de39c20c1c183110e20bc45587f9008e0ae40a081e7102a09645334183863200242e1879b112e222441887fb0306013417a87dc894b193445081cf0012129444346558e1e1bd46098b410ca7344c6e080ab15b112960e780090949193620680fb105d17fe2068b0c8b53032408e4421884211942d48df713921ff22d4c5a9084117962bd89ca8b5315342d4425f9302097c3be8dc90d0d16a6232854b0b5115d60be818d031615d22e7c3690dd516e63838bea8b6f1fec45b82bf146d16a64e487f28aeb23444728299139615d424d82830b09168e08485a28b4b032400845a391fe167e2618567888e09bc1b5455585ea290229ac30b0db914ae2328b3089eb11942138c64884310840e7800909ea14363fc81cf0c8e0d04450802e89eb073c0048b8488430f442868421105e20dc41885c30011108627a864706821082287c2ad054a0a2c2ea450d89ea119c53784fd881a) (q (ReplayFast.packedGroup 6 0x64e09080da83071544620882880e300ac18c8071051a0984701880504f60afc51b84e5158616c2021ca75095202f4021407994ea12a405e813d04d2010e63c834f02ba1c1a015c40d008600ac2fa8079109a0c6c18e840d030501e6021883f005617d40f682010572064c03c4201857231ea0f6c3191a5e0adc4fb8201187a01c40f64201839a367c01e814104c216044b341ed815216f460741d199f609344a48c51182100ae021883f06360c74015840d107e17f40c1c0fb1176050424f8623126e1ddc3bd87310e9a22ec24f82b9114e1e8c30e834112be2244208868b0e8a13845c48c1501520ddc0c188c08057010c41f831d06360c64190802b0572064e61c8a3b120d00ae41f83210326082415c8287085a0d0401e8b25187a0c2c05480d1169e054c009802b03a21fec3fa87c712fa266409586af082610c20e8c00b147635fc03f82730f02106c1f383c3040d064e190883f0bfa1874216834103260c54475419380ee01e63fd8141093e188c3bd874d13fe2e6c3f9407785720a1c4fb8bcf02be069c61e40758cc2115c4aa40438632010c1fd81d1112e050403a87d7016e0c8a03ac1d1112e1034453861507720edc1d8807900ee01d414482f505c207b46008acf03262f3a0f6c14117961d24472849f07f60c8c31480a90b0e0aac44d816303662f3a0e8c40d04be229a078c48b01e1064e0638e7882bf031c5e740ad89520802021c043028204cc0948319081a02b40af828903da1d4a0afc6150c2e186445d881f0fca36d447f84c507fe038e063874e815b010c1a18141027a04bc099840d015a0c640af82c90536038c4eb415f851218543f282b905660bd459282a7021b00c40b0874e81c708dc11e8319062e160407180e51a62093439083bb0e521a8417486e30eba15440e840e38ef21cb43be86e9042217042a883d5082a0ba4350872a815b010c1a18141027a04bc099840d0632086c2c0828905920a4c14d82b1062e275c171823b046e038c0c980e51a62093431087210cf617342e485cb0e521a6c17486e10dca1b8c398875d021a10d405480ad0176236466f815e85d30844107801d00b9064e11b823d0b021dc43be87790ef61ba43968211041e170400e83d500ba1a7c34d869d0da61c44394841d03a20c7c2a5867b032617e4288855c8437185440187e505ea086a0e8c073047a0742086c073047a17041d18414808701c4021810d069e1c1c472858112ce18842fa840d05d10c5e437832110fd0ba614483190ea60ac617a87e506421f72100c5890c510436130804380e2010a074c8171bd226aa038c0710b96319a021c1ed05120c640218233069e1c1c38486b1062e043415880a912fa281c15c8b2505660134018816101d1010e18c840d05d20c5c0868043024e0c8c100881f04be205a100c1ed164a06bc2a68200864725f43a48d20864319ac4d5431f8bf6125c2044043881a0c5c08682e903da0b24021806313ae1e3c3c588ff0e050c5e0f68c7d12261cfc6b187c885d302a4158c1ed00c50a6e3d1879b1bce271a12fc66b138d095647280e511b6188c3148a95180a17e41ec8684849b12a455240e58bf60392011c023037107f647f81fc84872eb42fb88a283fb15b43ad41eb82de063e0618189053d05be7488680822f030414f40ed893a1ea205fc0b70d1e0d2200cc1171b660062017c5171c7d00660768427022e00bc23780bf00320f44323824d03fa1fec3ff814103d605bc51082770912347c26484b90c6a18b4652824315c505be2138117031e05bc41f877f166907ae2378955164a0a1c03181eb019a1d0a0fec0ed084e045c23780bf005e191c0fe8a2104ee122468f8b31099212e426686350c5a329468c82439a9a209a0fec3d1017e045c01780ed084e11bc00c818f03fa2d9c0b7883f0c06099c65687050e0e24bc4688b6b07da0e4c45e416f884e0a34495816f099a33cc52b85670ac223fc2cd416f851a183c121851f001605bc0678cc31a91090e14683cb0ad635220fec019005e03b408b846f12aa2c941438063019a169c0f5c42702ce178c305860d0c5a27c4007418f86320c7c41f860f051a24ac0fe82e0804f11bc01340ed817e0d0412f8688817f00bc121811680a30df45dd402f8c8e045c076802f07a620dc0e780091162200408b818f172d00be0178341022e191c05f402f822e097c028818f049611a4659839d005e16bc49e418f884e11a4510838304ee35cc225850515f60eba028c3d104be045c32384fd039e00243fc8547115e0d9c45681eb17da20fa013c383075a0ea404c8051004e009462f402f875a0ea404c80510a0a1cba00cc11708d2272408b818f00320d0412f840d005e0a6c08b818f04be0d0400c8469081a00bc12a83d10c8e0ac441f831f0c062fac3828707125e23445b582e9039e194426d8917073a22f41c987fe85d3093441a42b1884e045c323828d12560f141254255822e063c12f840d00320954455829b84ba288212fcb9b022d097631b8639121d09560c7801907a21fec45a8831030e38047208def107e0bf43ee424192c2393a0c7c1170c8e0064076c341017f19dc5104019822e11c470b811704aa045c0c784a501da0a4c1a08019100209042618ca3121e17744bd80bf04420c4a05fc4c3194617841c18a6301520be440e8e5d063202fa120c1170526) (ReplayFast.packedGroup 6 0x1f745a7849f0b7627fa015c01300560bd441f85fd11d208043928261016500ae0098063040202a4015897d0b7100ce4768620805722543fd401b850e2442009c40d002600ac501801b118e010c41c80bd006618dc46683190142234452a8ad703722bd4426827d0aca39541ed8dcd103e36d40c584ab1181010e20680130036231c01580330c6a18dc4668319085a0d04337804301ea054c14388d304160dfa021c40d0056004c00d88c7006618dc46683190fca0a1c15c8b2500c60acc0b0815e8067006c2068033107202f40158013118e2334501804301aa190a021c40d002600ac50181410036231c41c80bd008609143f240338056006c2068013118e0c641a08a030cde0a1c15c82b3006618e4592810d00c500ce15c88c711a623342168643061e1f940a9837f13ee28ec36b874f112230f42078033141214c4460402b8036103400988c7119a238c41c80bd005602844688a5515ae123c250884d0c820bf43f2404385fa0c44426881f04c22d82015c40d1426006e18c802b0086015c41f831b063a03641a18141027a04cc56b86f10dce1bcc39986b50dd61bdc64c840d119a199433089ad09da1e6c44b8b4f00fa029418886bb01d201a444b827f017a03f4610855f0c7a03742478e7b14ee10e4612801b03ca21f207ec0fd01b90366021805701b220fa07ec0f5079e133c04189b3130901f63328ded0c7e157c6104057881a0c6402180bd0056233402b8665051a024433084db00fa03f41e084a114aa1d2427c40fd80fa00ac18c840d119a1994146809105fa015c33084db008602f45a685b30ba638f450d87c681ab123c754407d881a0c6401588cd0cca26b4146809105f603a418c802b081a2334332828d0122010c03481b90de61ad417e82d30fb901a60bf81fe80af19940a089ad169e01f417e8ded0c7e2aec610402b8026103402b81410055015e45c8a03141900ae0098043017a015c5ac802a808b329c02280d480af004c18c80690282015a034c069008602f413e8b5a80d30c6400980570282010c05e80d9109601a407e87e30d5e128452a40d9817a2d62034c14100260c6407e86af0d62234446d870915ea0d3c4b185d304a2099c40e8a0110020be463a8ac307f20dcc025856d05c20b8c06c821f020201a207ec0bd01b501de03b864081ab21c427040918cbe19045658deb0c7e157c2124075877a1092021c04300ea199432d4075863201d203bc9ad1bd62b2c2694075881a233433280748087004c41b80430bae004c18c8201117201dc40088e30aa2195c4478adb02e901de15c8a3b13ee363c4478765187a103c02d8033141214b445f4043802620dc02182c906320d0415c8077172a200203bc28705720acc04889f71afe01dc3b2807f1af60c52048c06316da2c9202bc3211171010e009802b0086015c410407d89da10ca02bc319002620dc4d688310cca198426d84ed00ae0bf41b187cb12c624e449840578cca37b431f8abb1601010e41f807d0512004c015831900ae0bdc332804280af004c18c88b90282024402b82f512c62dec3f1409185120b840318b250062058c3b2407d802600ac11d4071894203f2021c2e10cc2197c6f5864109da15a4007876c8057182430a884a8027103401580130f46229c41c887f030a004c015840d1072342445d884d08ce01c430b86191b6a02f443f88a70f4629d44e4848f095a200c3f2854d008601f4460881f0252165447f82f900da046416e8db7145101c62068013005620e468488bb0632213423380bd10fe229c3d1842d051a29d424784ad0fca2724401854d008601f4460881f02522b1417c83f907fe01946e680d5006610646da40139a5a004c30a80711a1202f444b886f0f362114477831b063a081a038c02b002618542fa8d2d10561e4441888210282127c18d831d126e188c3be877b0e1e1a4c3a684ff028210341a7809105ca1d0406d80df09c202ec60a83a51872240a009cd2d00e2342444b886f0f36004c0c2c31b063a084203ec267069e262c03cc707030a2394126815c8087160405e840d169a0764097813d1981004e6968071107e342453a848f095a1f740fe80131c663082009cd2d00e2342453a84ad0fba12a43cd886f112e01e441f80bd0632103403e866304aa205c1fc88ff05f20044009815d0d5e064c4eb8233008604a4034822f0ff501a60348abd0ada0f9c3c042559a5a34243cd886f112e01e420682610b02010c09789d7046e07643fd82bf08ae17c20fecd2d00e2342453a84ad0fba12a424b879b10de225c03c883f063210342a98ac50e460eec39080e90d8e1a8413085810de2010c37380a5046e0ba203ecd2d1a1229d425687dd107e0a3418c83c303fa205c1fc88ff00fa16c400885330b6e08be2a68cd7116907f66968d090f3621bc44b8079063210341308581008604bc4eb822f046e16c40ec85330b6d07660bf839112ca06e2038c02b1a5a20c424f81410f2201c42fe8c390c461df43bd870f0d261d345a987f719b627fc34c81d9143101c641f802b1a5a20c424f814110560c6420681fd09b6049c3318071069e1c1c472825501ca34aa0fec49f0282348c19187510e9202dc38788e50f962d4c4b1862904a2380c402827b0ade07f211dc3190641086e6f1870684232b5c103c8d703a31ddc07287090eee07420f6c77718a1))) (q (q (ReplayFast.packedGroup 6 0x1fec0a08023084e29f4232828d05921e343f787f50c8e010c01784dd0a2e1fa40ae87c7016a129c0148de30e0e1d245a9801d01fa1df409386290b7e13ea0aec14301921d0a017c289005e1ee20a7c4bb19f9050e2258e27089101862c68060827b0694685837117f9048e5b88022810f082429a40238086004c3fc88b1010e02a4086882f1a8e004c3fc82bf0086043441787db004620fc2fe80130ff20afc43587991126010c1048d2f1156050405f831913ee21b40d1812300fe0afc6bd412382820afc009826b038233c40ea88ad007e26443464023851a0ce419b88ff05f2373403f802310d904360d08c3c804701ac0d1827310ea008c4bb83eb0ecd021e00988b10086004c3fc808710d61e6444982091a5e22ac0a0810d057e20fc19c833713ee01fc6bd886c821b02fc18e80de810f004c4178c7d107e31643ed813300260b1443587991126080451d88ab110e129c4ff87510e921c3c36488e5177e18941a7404584fe05044778a650de61d344ff84950089007611980b50dea1b2414f829912d626e4140801d010e048c68840fd84ae09a44eb40df91de03745b088d70946124c0f640bf84fe17f41a487050e0e1bdc46888e505960b3447788dd12fe18840ac8557014611e405c85848087010c06f86650cd602fc3e387e7100203a43fd40bf96e202fa07dc57b1b01037e4ce80bf80261fe405f804300261f6c40a86471162037c4ac80e9894e01da06fc013096503764bf88f111dd022e23084eb0a0e142404e814e80ef160403b896280af119445540438026010c30486650122022c41f80bf0ff21f9c3f484cd04fe015c559829711ae1c244b18d0d0ff5015e30486650c7a15bc00987f915fe162c57182610852328c3f98d0d0ff605044b1840f00ae1c2a05fc2bf1aa1010e02180130fce0afc49088148087010c40087f50fde1e3406e87e9017e01e43fd40dd81ba1ff42c380130ff20f7415c883f00be17f43fd826113b903762c080130ff21e343f787f5017e1fec4b1870711ca18a424780790fd20ae406586b701ba171c22640dd85720a1c06582a90d6e178c292844c817f004c3fc80bb8cd63432021c043017616042be88be817715bc15f8a1b080619ac05f8cf91a1603d4008858112c615cc2c188a310f6223c386874d017502fe00980bf1161010e5b8804281b3152c44440d59b0a11943244089899612ec6104043802622c405f8013115a0d046ae8d2f115602244ee882f0bfa010c41f40bf802621ac3cc88930c8e0d0450d8959017e01e441740bf857e0a1c0d48d7f187a09e40de85d4817705040098ca713fe11d4342873d096902ce10782370469029639185fb1a2d01a63d9806880f31604130896313ba1c1c2e685fb11a2239414c80b900f1015e396805681172ddc26684010ff101e669886210c52173425180788113161c4b182610e0e277446885cd11f101e63918069853202ac0b7405f8cd63282025c18d1a65012619c8aca8047012c0d180368027008c206801300f222ec0a083490e0e2344024880300be20e405e8d09093201a452a8d07118e207c30782fb091e2ee202fc023081a0124401855117362242024c40d004601e445d814100260d2438486b1039a022446380490fca022c51288388093050400983490e1a1d3423f87090d621c1c46d86c30e0a1034011887f114e02dc250807101fe24c40708bb5028627fc21c8a5908f6005402489030d2e1a7438a872100be0dec285857703c616842ae408b858a0c3c10b4089881a008c45d83410c3a342433b88e1107101e62788023081a03ec41c88a1100601e45018a0b081a008c43c4079817a008c206887f114e1e8c0098be700f208c203bc8e70c5100a610d83488047008c0998013017d008e0118665005202f42068023119a004c2168d2d01161f443c587dd169e2fac03487070e121c3419c88d10d621d34330807706c206e407084db078206240bc8089194e1264755408b9a5a00a42068023119a18740098091107e2b5c46b870917d6022c40b8311077a18fc32084bd1a85022e0098ad711ae1c245f5879b112e21bc37987330dd61bdc05e8261068a04bc09e808a81230bf419c828d0121028645a88890a9e1fea045c27f01160b2c16681e105ca1afc39e847307ae29da045c6050c0e0a5203ec8890a9622d2034c013190620fa014c0230cca00a432d40578b82167465d4029804619944714023802600a401188371a5a13cc45c40238052015c0348d09017a21bc44b879b00461c1c46888db11ca06e457a824d0ba631dc0ae40239a121e6c44b886f00260d241a3812f04ae074411a88d70e622bd42e98023140101a6009882b104a20c40a0849f11d20d242fc85fb0e0e1c34472897d152a1d3431480bb07b213fc33d87130af6103c1bd40578052015c034805700260d240948d8914e901a638388d115ae20fc30a83390641015e3358a1b03061fa2015c84907f2206a014c02b0fc60a1c15c81bb103a00a410088b9002609640a083450e121ac406f8047174500a601582b9100228ec447854b117e06a40148c3d037a016a015c293002600ac02b82010fba2d3c24f88e9069217f43838267107e25f449d80a90b0209ec031405780260804021883f0bfa23a40458c4c80870a1c30a833905ea0b84592806302c6057a015c02b0f8e0b140098e9b0402) (ReplayFast.packedGroup 6 0x123c0228835016a08e211dc045106a3424103c945115d05862fe88d111ca081c26c88dc8107020c3e081611186011441a8d09191105860418c89008a20d43e080bd0026217c11d884915ae1bcc35a826308d2223413987ff0a9e284445e81610fc109ce009824f10bd098e3e08263115e004c64a885e84c7020c5244253928627fa125c5210495084e188892280eb0c4403a858f124508060d18e9283d30c7418d8d2712fd057e133817c8107011412988af015220d40e7889f04e61f04069801301ea217c13b88c30c0205841848849117a1904322815f04fe2b5c30181570ade1bac37986f1079e165c37b892f0d6a1ccc373881b028604945c4818b03d2020c536813f16c6142c10041e9842a084c13181e916c509de12988af0f820114684883484e7011412988af106a1f04135c01310be19c41c04269858e28ea12fc51704b70a3c2f142558cda31c2129c4650f9a07342a8888d04ee092a123ca1f04350586184867102c21902073c85f043624a40738a168477183c17886710c8108e6022883510be086c6f187071251088647b818303ea040c11441e784fe0b420b3cccd067d0586322859102af18343058b7e825703341564097894224b202cc24906bd011615c8287012e0a9c0228451188607344b7824a808b03d402282b9050e025c5e1404585720a1c04b82a5054e00c40548173113e21dc3cf8a410fc208e43ac87c11036055c489804512de05840b387ff117a109c4a285e30cb2231400c885f188e19c46d788c300b2212204bc2b9025622dc04b88af1952017c1224097825622dc15c809703ce17ba04bc66b0cea231404b885e83cf04ac23388b68257079c457822105d60c0418188490fc2230c5988469111a04ac3e041e78572079c181885f00322314332894483cf079c232823a848b231400c885e847707343e641e79186079c42f830105fe1f8440d87c1057216046c08cf91119079e3ff88c30032231401a87e10572099c253813b069e24ec383857b0b02239445e881b0e4e079c4244239835a066c3ac423580d616a2119c66d0cc108c617c8183023108be30c861716fd088642f80130f81086e00c80231189085e47f82f906720a345628dcd1675084631185550c41041e0db8677020d082e1c18c8c840f02ac1a6420383721eba056cd31015a039439142018c0607a436741ff894e064a0fec609136107b60a1802113860b34327855902b2028c36f41e58c2235f432f40f999f6126c257894918a203e2028c38500a1078e30885ac83c3003c00681d986d60dbc22341d583aa272459e87ec83ab07542ee85151c2a328a0eac383136e25ec2c580fd1c2a113a0e8c5950b1a2bf20e0c66f0cca06da0dec4ad0c3e1dec05b8733087106ee15f87ec836f170c43140df964a037c03141938b0218a20c6c0b7095a063409a86af16e9063646d88e515c1062647f87a8824b0c9c16681250ca106160fd8a4b0451060e17c88f703ea0cb20bec13b069d05e614382b7135d059600c81639166004c3e2411385aa091c10140fd81fa2dc43f6810799662cf207ecb710fda2cf405480fd01be208c0b9829f11ae1ddc0b2885d00620974430845d10c6041c08980ce820f00c4651890f06de088406781630626041c406416596e205762a687ec82870c9416582390c9d048e56389ca81fb03cc0bc816502c6145c0ae8853136e15bc09180fd0b1616440a1412381be208c054817310c20a7c46b877713960f34091417980621d7a079c921057e03ca0aec17502ba15443f6415d806205720bac54b10b9057e3178dbc82bb06643af414392362bf2091c8630f2a20ea07ec5d70c1618341c489fd15f903ce5ae87ec81bf00c4729875f0fda067c5ae40bf88ca332202cc135094e161c2fe86270efa1b24374825b00b20784129820e81770064338880880d3183c079403d807a28c201ac0cb1492109c01a4049850e2f3a01ac4cb0976032c024828700d218442f1851d06e230f401a8c9280d300340078e31057233e42a5873880930a1c0658e2108ca050a022c16102ca0aca016c1b7006200b41828114805f01a40c48d128047008c021801d00261fe4017830d0fd20bec41f827f0c8e199472687c70266283a017c6650c1237b431f86410b1e12e45714023803a010c332802300530afc4a240238cca1824323801311261e6401187db026600a4017883f009220bc6a38467115628844778b61110e235c12b80450e122efa024c66511c100be00986090cca0bec7128ded0c82163c0248ae680530afc64b402386220ef42a1863e803b048c400801d107e17f43c687ef0fea008c021820908ca109c01487fd0d1a1df438786f5177e00bc3e3813313f20d3c18d82690c962cc43f4402f8bfa1a343be870f177e1bd43c687ef0fea00bc3f4827f11de0a5c05480b9015605f44a086810ff636fc3fb8bc4805f03d414382b906ea2902014c023003a20fc091880101761fec01487c7094e14ac3f480b501b900a6091802301761fec0a0880108ca109c00e883f0f1a1fbc3fa8043041215d43f480bf063a037c0548143089618445b48826803b0ce430a812310021e343f787f50046010c232842706421fec0a0802f01fa1fa43ba81270f8e02d425380290c5224ec00e877c824f0a3447f82f9158a159c265876c81fb0ae44c6402f8246200430a83390642)) (q (ReplayFast.packedGroup 6 0x89e4f7822684570b3c02b408980ae06941c1852d00c2177428b80890b4a1132093c1fb0b1a08aa06cc287191d015e02b80b382f220c203ec2c113b1015e40b8057001216043de861d112e21bc3cd85eb0be227246ef82bd0ff60984009867702fe049c3be870f0dea1ba44648e4f005e02ca02bc81700ae22d406c800908de01f4455405788d21ef4444854500ae286c2a887fa80af015c232801310b619b4175c45905f90b762988ca51ba10aa61a0838d05390a16256862882f31ef4004852b1156004c42d82dd116a05e414282eb060220fc3ee8c2b06e6394418941798a8e05e2142c2dd116a14ac455801310b60b0c4b78bd7068a28c20bcc52b1156004c42d87fb05520b0c16e88b503520a1450d817906a614f216ec52b1156004c42d82c314760362154c3011139013622282a88087006403488ba8013013442d8019140600244188947008501a60e6802280870134021885a809b22e40048831009a0b0c338894508a50136004883111720c0c338834916ee1914306860b18420fcc026833100d20b721a4c8b9099e12f46108671001220c4181860b0c7e15844aa828708090d160188010868716440cc8bf2867f150418a425b842e096a19bc19500210cb661687bc825b0c74096834885e31e6c43788971a221b2a045c2f110b5010e17888aa8013073c45c80431156022c54b80091405022e02188ab01160bc600987bc8117377c2f64043808600646a9808a8477162c6d5408b885a0064178885a808722e445d8a03148a1ef4045883f008632cc11d885b065a008a199c14918fd08ee183823b072a07f2196cad10fba02d45a78889008e09fc53240439176280c3de8043085a0bc602b8c70853b0b1c2f6408b91760a74199832d065e0bc4045432d91760ccc3de804390b60cb4021433385f638940fe858f07290cb62a88cb3111106e637a8e57015e3922093c6210bfa20fc31484770bea173467d88ab0f3621bc44b87bd0046099c19c81b9102e04243ee876f1252258432941098212049a0dcc86f112e05fc47d8def0de212c437383df042901f63de818b0af6148403e80130372235c3bb89cb1bbe004c42d8769145506e60dc87bc86471194244432183f223fc6a442dd91ee046216dca4b0445023e17c83e507de01ac0828a4b07e208b416b81f505ba0b6c047807e863f0e2c70340838ec2017e009886d00be1d941b7836b00321d3c18f8083099a033c649431f80321d3c02f83210ec9017e00c874f002621b418f875b0c3a0efc1b583c7057200d402f84d7017d0c7e009886d08ca00643a7801310da0dbc1b883bf06d60f1c1e4844b03c202a424780dd063d0c863048048863f29f441e40838c120efc1e383c901060a1c21240838c3a0efc1e383c90eb61994041875f0026008c436831f03c21b44237846d019e1ce40088ad1008e0504280873e810719943048082863f0f2405480b51b421b4218bc5cd0ba6294a015ca3900550c5651b802a83af075c0154313876a00aa102c20500550bf665e802a85cb331401542e3992200aa16acab500550b4e29f802a856716bc01542b188be00aa14dc7eb0055013e027802a852b101c015428f98c600aa13dc9bf005509e656d802a84ef2c440154273931e00aa135cb330055098e39b802a84972104015424794f600aa122c9d1005508e64f0802a845f0e74015421b8b5600aa10bc51b005507160e2802a840f14e401541ed8a7600aa0e5c51900550586289802a829314cc1b24045893633ec25788d10089022e30a865f0cc2022c54580f105bd022e14880f105c501e62fe8aa2808b02bc391402b80561ffc0f68a1a805700ac03c8a51116d00ae0e5816111861f0403c88b710be004c457802b091e130c11c87e0805707340228079116e1f0442f8013115e11b40e58835040e04a4045814904ce092c5a68b61117a212422a802a811701e445b87c110be004c4578019118a07b4045420790be0064462807915be22da0f6c079116e19d4335824483971f040228835017a22bc0548079116e02d43f084c3149105863e08079116e01140b0885f0026006445786671189058603c8cab116d01e603c87c081b7180c0f64083866631c203cc0db10be01e4041848f008a20d444f88770f3e006410d8247118a1c1c33288d111ca230c31486530afe15c431185fb0e45036e0b088af00f2020c24780db015209cc461866d118a176c3bd874d039611bc27884271a3e22f44e4824a8397020c2478365111a327c27b40db82c222bc03c8083091e011441a86711186378c06e86af10920af419580db026a1f8426582ef152608bc0e5416180f20114135883482af177c6e640e786560a34170407982ae020c2478045106a039c4618d09115e01e43f080b5026a098c6f182c70d5e1ffc503820680f3020c07388c3008a20d468488af02ae132c15e8045106a227c43b879f10be01e400c821b048e206c462870702c2085c4244273808a20d405a80bd04ed039e07382bd02ad08ee1838db881cf020c022883510be004c45784cd0fc202d40738207996622320abc20702ae1f8409a8045106a02d4041848f14aa1d244ff827282af08ec4618083091e011441a84cd097a133c457815716fe004c05e885f061218fc2c7858b103622f40c5829f0de61ccc50e827284ef22bc26687e084e728ac44642638106) (ReplayFast.packedGroup 6 0x228c02180a10f6d010e6a88a330bda19bc02140a1839a0b1c42a80190046229a04fc2bf039e1edc04485ec8127119c00440899242224c03ac08f00121874009849f10aa301c3368747114e24bc121402d8f6e024c03a8855005a151c0114075812601d405087f5011201d4049800901a6224c15e809e81a70af467c409f87f60ff41fb81cf093e11a42f9866d013d0286050889301670b1c49040a180120b1c1fd83fd07ee073c24f8c37013f229c2fb895081272834047c66b0cea022e453801910a901d645180751126022c3fa87b70026093c42a408b8112368c02a40898a92220a02ac05510a901d6451807500fb00243378d0c80eb228c278806f0bd611bc2a2888280df19c4332802c80af224c02ac0130f6d00b601680430c3a2ca40b2404784fa09fc2f18619107d010e0168165133a00b400c88c70086059400487c5008e1f94213846506f2096c02b88c10b3e357c02f80b5028209bc24784c9097218d431c8db505ca09f414c86f311ae1a4438480ff02be2d4c02a880304a2068c11640578032059423284270e9e09bc1c7863504e5011e0168019118e010c0b287c5001213345248019118e0504054862f01921d3c10b825b0bc210a421f8075103e35844c58173031614b44604045870611bc4db8bc10a2e329402f4043805a00640b28045112211bc02182930cee0de402385411181011e237825d0476011c31a8591194610a40f0404784760e0c237890f1782248c26484b91a31011601683a1029200640b2804506462302022c3a10292148427a4043805a00640b28cb30a8a2242016c02d0cee010c50d87ec8087041c016c1b708ca06dc0ea80f28017002c0674011819a071a004c0090022377c490400980861fec004889710de1e6c700802d108a011407a80471062015c18d831d00de0d3c044877d0dea01f2044c00900861fec0168845008a011c41885fd04fe315c45a8c5d002101f647788dd004205dc1788c130f7901be01688450012011402388310bfa004438388d111ca23bc31180a910d1015e13f85fd1149011e0088035003222ea022c009005a211402187fb112e21bc3cd87dd016601143838bbd025a06e43be80f8805b010c3fd8009112e21bc3cd8179003220c445d80470fba0114383802c808f0ce430a801100ae1194084404591ca0112016c9290f79004645580110115009656c8dc101863a92008c07d108a022445d861500ae0bb41978acf0022009403e8845011222ec197805705da185401682df01e208ca016c179011222ec3368025106200b403e884500ae022445d80430ff60d7409487bd01a6054404a8093008e06c45b34047804a1f7445580c1001200b402b807d108a07ec25682ed00861fec30e8037045a0fac2b78599070e2224023831714c900b65258056804b01f442280891176185402b802d04ea01f44228057011222ec30a82ed065e2b3c008806b005a023c0fa81fb00de002430e8219004a1f4c558408f85da0b6a037c2ed11ee292c6e7402d80fa211404488bb0c2a015c176832f159e0044016821d0f2900b602b81b10062292c0d6806b05da010c110811d005a023c037408980fa21144558057081a216c1768089013e02843ee832b149608841ab40a182f220c445580090bee010c3fd84ad0d5203042e980a10bb5027e0bc8831115600242fb80430ff615bc04f87dd095a1aa406089690ba602863be87770dea1cc414f843702e6061c1b988b50a8e0c4a04fc07d108a0a3403e88451156103442d805706560bb40218ac11b9a30842ca80a114760226455840d1bbd009602b806b05da0474118802501de01fc5698c2080fb1ef4455800900861fec44b886f0f3601f4444804702f220c405e8181013d01f6455807d117610346ef8a3a80fb1ef400488ab02f220c413f85fd0d521f7402b801319ba216a037c057022a061470740538ade2aaa021c0530c8e010c154885a807b082417f803c80a722ec02987dd00fa21140bc883100de1df437a832c80df002402987dd00fa211402b804310b609c44bf88d5093612bc67d85e50ade22d40d2826b01120c9c19286ab0576020455b8cf100de0184113408984fe17f459a87870dea1bfc47780f7059901f6021885b00ae022441881a100f90226029808902a2014c3ee80930f7a02d4021885b00ae0bb415d827106560d64094838d19d6015c00485e5139622d42b78ab88113010c42d805705da09c4081405380ae010c42d8271060a014c422808902070b1c56e408980ae23fc18288f70306040c100801080a7015c021885b060a25cc029822b1061014e3de804310b6002413f80890df61bdc46b877115ea23bc46e88d5115602a40b98195066e014c45a40898086216c0ef8089032b0d44167408984fe00243de819511aa1df437a8af511ba22ac0b98053116a05cc02b804310b609c42a081d680a7015c021885b060a09c404482c706ae342c0ee814700a50cde2bd8008832b015c021885b060a09c41a280570086216c18282710ade15b447b8011032a305a0efc00900ae010c42d830504e202a447788d70eee23542b7856d03be0d24085833704590d2602b804310b60c14138834585760d5a0efc56f04fe00242fe8057060a0c6416581df068a08a2167c0090632015c18282cf068b019455042cf84fe17f408e8115091e2b52021c0430f79)))) (q (q (q (ReplayFast.packedGroup 6 0x98e2a0827a84bb15344e487ec84b7145c148892484a30e14066844a8493109c07984488437233c155417b838a05ea057c4af093602bc67d81d683d703cc66441c98a2e2e1a0b4c46f1a9629841508cf88177194c67d802d0946072203ac249017620740f587a910161e3c128880900ea06540b488150fce287c38388d111ca086c25384a30f9200d4402865319f600b210dc21b1032094440481eb0f5205a43f38a1f0e1a1d3438388e500ea20540a080bb103a27fc314880f0ade11bc4db838316620b745e0421b843609461288ce91029094605d881d049219b440f85f7057a07ac24f86230ef61d34128825b1476203a12dc0bb103a07ac3d4854b1876302c40c4251817620740f587a91a122012124c24910120af41288a2b101d094612488090aa20a743f342498f5205a43f385510f52004c12d88148177187405d824900ea2054128825b9966203a128c7a9049220240b485510fcd092630e80bb164507ae0f582bd1889091e0798c70843720243d481690a9a1f9a0f5c8090032207c04f8075102a078607985ea82db04ec4ff40bb903a02ec6af4169803201a440f41138c76182c16a821b04c61974089816d048e05a422d82d282f70aec55082491505053e1e483c7077e06140f04127894e18a208ac0f3089d02b647281eb015900260048a990cc1026608a8008801b0be41c7806b006e053c093800d0b2a0c7c51489f3013205ea0c4c7ad0f4a0624246424b819a0efa121c5e9008508fe15d81c51b5d038e4b780e30e9e06cc52e423396e622420b8c4cb097636d2095c49f017a0eac2e6899514b103660b28862807b1b5c15b87c5007a004c459812b06820364066805f046605c44604233807a1f1400988b3056e33e42a58890807b218c119823f007a231a11fc863047e114a01ec7e510c600f41c68054807b0734121803d103d090e3e285811b0228f4448423f85820c0c095c9710dae04ac3a7423386020b044b886d701c629720f5c36103d5068e15781a28463058413c422f814217ca116c0690f75075618e8c8a829b053403f41b78bfa23ca0d1c1150cc1060605085ea819f034c2f54097812e2164052c46503a9025e411842d0372288442985510375003e30e891d019e006400781a9036e00c615f8042801f247400c80cf001e067c5a28a2d001f00c400787f90062182c3068ae713f62c32007c0cf012e067400781a3019d025e48e80190c3a025c4ad8b56812f00c448e80190372182c30680cf030227ec00780a50fda1fcc6d287c7057a17bc3d38097012502960678031123a00640dc860b0c1a06044fd8b23123a006459e402d805a0292108c02d042107a601681e882cf00b40b340ad805a02b2115c02d11b1089e01686ca844300b46df421d805a344210cc02d19a9085e0168948841300b42584201805a19ea0efc02d0d09077601686a480f700b403d41d7805a1c8a0e3c02d0d0d070e01689d68383053455041a38bae37ca007c60d0c16164448e803115ce1034006800f0ebe033c293824f14660b0c0d141b98ce2070204bc0c1081e12840e18096836f256c14e8822819f183430585d7019e003c0068bfc819f16445024031819e182c30683890c12175c294852d0346164431986310062067c571836d0a8e0ac2018c60d0c161764018800d099211320dac00f001a020a067c60b0c1a0e242ec85d70a5214b44e785910c6216d40d4844d16a2020c07e81b501ea033a0dac60b0c1a0e2414981a30c1618341c485d9193611342eb81b5047e16441a1852f00621d5a0dac60b0c1a0e242eb83090a5218ac4b941a38c1a182c2eb85290a5a16442c98181801e06d20a8ca4b06bd022e03a8151018e022c3af415180ea004c06387610117066c1858b2480eb1ea40098808808b04540a8402d805a228c0c08893008a022c24f8c070e9223945488075008b01142f640758302224c01688a300ea1eda022c045034506060db8883008a20ac2328a6f030106de0228b9b105506961618a3a811703dc04f808a80af05844db4009801202740a840558586014604985ee805b0144016882b00aa015c02a8019114e01a43db405580aa1fd20d1c2b9105501562a3805180aa229c0288883008a20ac33288e1030315443fa40f995420d6202ac0f900aa1fd207cc0451056006402bc8e10ce2215202ac0510aa2220a028c051008a20aa028c1a310aa014402a889308c6191c1178427122e1edc02b80cd0566017a02bccc30892060407c405583460152028c1a310aa015c45384630c1208bc21382b3050e245c12585671c7e1204028844a83470114516882a834319b413b41438c06050a092c6030249010e30e804280b30aec02c419589e219da0aac4f102a9061627884d6830713c4268415389e2054a0c0c4f109dd05e627884d48013142400441518a0e00220a6c14d0011052e25b80088293140c004412d89d2002208ac4eb0011041e25f80088207130c00440f98982002207bc675001103ce236800881e3052c00440d38cde002204fc66b0011023e3398008811311ac004406f8ade2352022c7b7008a01bc42a8013133a224a037c2bd0111011604482bd011e073c3db806f114601d44498009013e1fd41fd83fd07ee21541338a1f139a1534385888311361cb46ba80448113073c3db85ed011e01bc04488a2814311c4004409f813e) (ReplayFast.packedGroup 6 0x67451d8e0b0ea9022e295804902ca1eec3d787c5050e087c01a89928093018c29582ad0cda199404d80d102921eec3e1808b166e1e94144883f034618540ce80488513127c3b98e36829314ac156801311621fe46b587db094e007451d888681a3018c29582ad0f5e2164640817b164a0674068409b8a560ab400d8149013601a40bd88588137043404d87be83470a240d182a48563214c338888e80c7018c16181291a81018e031852b0562000e00188ac821b1f0c00887a480c70acc29582c100c604343fc4063803214ac4718417055a1eec618883f0346018a160c2b30582004c15c854f1b310b061598013021a1e9a159c52b055a1ebc42c806302f705ec0a48861031a1f3a158cc0918790abe4ff8c5b140d000e001885c855b024c598429f82ca2162141c5470fd90a061f583ef088d01d67588074801b003403a4271864201d2109c21300e90426084807482a3054403a426d958201d212bcaf300e908d611a807483a3074403a410d821a01d209ec13d00e90186030807484a32a3403a424b877a01d2115c8ff00e908a666b80748447338403a4221900e01d210fc6ed00e9086652680748423087c03a420f949601d2106cac300e90196032807483ef07dc03a41f383e601d2100c26d00e907ee0fd807483f3163c03a41f58b1a01d2035c06b00e907c60fc807483d30c4403a41d384e201d20e1c22900e901b6036807483630b5c03a41af8b2601d20d6c2fb00e9068e1798074833b06b403a419b836201d20c2c30500e905e617c807482930c2c03a412985fe01d2089c60d1a4903ae0fa807481a7088c03a40af91ca02ba048c14916461ebc0a48b1701a603ac0bc87a7030a1eec048815f1a8e12840f840918f4e052400c8a450f8a1e9404887ad022604a4732858b164104a630e81fd06fe0c4409480751c9e25844f14113948a1f1431f863d0622044c7324185829205e43d38cb3161d05263328671029103ae0bc80ea82f70c3403a4179857e05e46a887c482f300645b787ae82db1fdc0ea814f8442095c0e341498f8a00643d7410f82f60aba069c093021e1ebc0698019148a1f140d18c968263024c4aa410f8126034c63840898112232a029cbb700e9004608787af094e1eec0a487b500221e9c098816d081e09843a48ce700ea014c54a41499b6600443d3410f88fa004625387af0276099c09887bb002211bc087413182760d3c38388e503fe01d425386290ade26ec46d8cb71852242c12a883f0b9606bc3dc8aa70a6100463d7813b04ce0d3c38388e503fe01d425386290ade00643e2861d0aa21ed41c1890f178200440548de304a9043e12987b481f71534433405d918200ee00c885c8073160462a4017833a01d200acdbb1c22178421483ef0849001e62788dc8007004c3df400184b21c3c1a78131199a0d1c36c86f513c605fc00081d30076070a000cccd02fe0964003800111ba2f7c4788002800f00e412c8b53199a0d1c0be817f046e001c3bc86f11a62215c14b801705060a044dd849309461ec41154007807205fc373820d041e00541f0857900ba1a7c34d86a10f621ecc62982010bf60842000c03904b20d3c0988ccd068e05f40bf80fb03ba071c37386db0002001c3d9829711ae1ddc00c800281f7333412c834f026200e40bf83470de2237400c81c280070d1c1a78131007234c400181c2800f077436d8007076608644cf4003839e23742fe827f0b9e07a2000c0390006000400b8015053e1bc446b86e70eee267c69881e8806b0d0421686470f5e0b1c01a8a3b0be21ed42a282ea806b1efc2a58541009e1ed200ec141029d004607d8149002220fc00e8035021e050424781790fc624a4386874d13fe223c0c1c46f166105e62478c34821f00d400e814901f6043c61e8d87087a097c1cd8e38821f1f0c3df82670af609dc3d2408780461e9a00ec0fb010e00743d34087829203ec008883f021e123c0348087058a33e40bc40fb821e21843d781830fda0b1407d87cf010f032c04340fb99f2214c07d8d8110ba15bc2f88441156d004614482f314d6004430a8e3f03f2121c1904183821e1ebc43081490a9a21740c18185090212ec3e7819b0ade3604429846f04a225ec28b83c6833709ac5fa8332830b043c6018c3d030a0e6c1254183885207445214149833606b4087814882f31ebc3e187a50f6a17f409d8df4829f099c12941498ec2017c3af410f85fe0b0c579810f01ee05240a781ad077e0f1c2418184829f10b4156850f029d052617f8af302f22ea40c1410f85860ac464e810f02f20522087c2ff15e603c408782ad035a060a158c2c305fe05420a7c0cd0886053a0c1c3bf078e060a0a4c0f705fe25540a48806855f0b8c18a42a1812617aa12ac2551072006441182a10742107c3f4854b10660b1c14dc54504f7071414d40d781ae375a132c49f0c3d09563d5827b04aa099213dc27b08d220a213dc2650cda154414e87e884cb208c13d882300d21fa42a8826484f7119413d882e855304b40a58008854320a4234826484fb0bb403a42659c36208c00c883904fa20a413287e90f56004c4178b2f1352009a13ece1b1046006441c82650a8e1fa213bc4a704ed099603482650be109ee00987aa84f30cec1704277827624ea00dc01b00e9015607b805484c7098c3ef4275860e01d2127c24f0fc5)) (q (ReplayFast.packedGroup 6 0x51400c8029004601a424780270176223c00e80f314e102ee013801301760512013c0190052008c0e68013028a02a405f888f1966280c0a08b4d0a8e009a05fc019026600a2034c013017e0512029c5dd087e14ba005c013028a182404880530972006401480230016084c12880b302c620fa005c1af01220064014802300a612e42148293068201a402e81e90c6e02cc49487090d6201d465f888b08de330c137800b0ea901d607982a880d30064034802880a701d4029883f0166024400c80290046058e1338b7c80eb06b403a81b50032048c0144075899201d2029c2130496014a006c19b001903fe05b813501fd057e0bc80b282970bd40594145803205144ac82a0828b00640a58417028a2e020a5c14b0ff22c340a587f910d61e643dd802d173620ba0a5c019045a00a20a2c01900521eec099c551004504be2a58886825b03ac13c412386720832034c0690a9a021a08ec3390051045e0e785fd04fe0da202ec1fd00b9044e08e80b2821303dc1504017802e37c2078c5810245025e14980970085009e0138245002e066c1b6403982fe00e2056c4bb016501f603e824881170cf40f1408581162182004c14b025a184c004407380c6214a000c7c30f621e24206802904c21604078817f000202340568073011220fc04f87070efa18541a386f50dd20c6408b83910cbe08dc2ce808481e31e9c3e1858104c21ec43c480ad0e0e1d741a3834f024201cc3be86f50dd2063c1b0816f0d3e03c413b87f7038e08dc11e82e908161702078c40d01cb00a403cc09f143501ce13087890f6202b43838347069e04842c0840d19f618a403c824d01ca0a140ef849f0d9a1c040a28073065102b646880ac811b035c1a785cd190902160908227011a02144ba400182fe1604130849f0c522ba43be87070dd200040b3834681af090447d40cb819602ca067c2b9019e03c44b780d681e3033c59287430366035e3fe854b01ad033e06780d98fda00640438028819f0b0c06780d794761fca067c01b060620042c08301016601546c087a68177109c105405383f206d201ec185016500be0358036805300f443181630176014c01e802f10060654014403d805e200c01e88910576152c14d88c0807b02ec4638053005e200c3e282bb007a20e467c8d3e817700bc401803d006220e2057c2bb017501f608180b280a700bc401805310c6059407989c880a700bc06b8802805f00f441c887f0f4602bc05980cf0f8a004c133805302fe1534460807d118e160401680d90b9a18843be870f0dea1ba44648e4f18260e440978237005d03662c0829700721bc446b85fb0bf21b9c3bb82150c520f7c104408984fe17f401c407d807a20e43e280131166133404480a900fa2d32044c0131166384c29b407d828201f2029ca3f002622cc01e8839016621fc3d18053118e0364016819d01661e8c43f803d1072004c4598053118e00b406c80f10bb2022429b40f18f4621fc01e8839002622cc02988c7005a036446b87090eee2f9c18c80f30212213446a856f121e14da016c26716a61c1c46888e50ca633ec57b802c81b3004c459848f02e2040c00e851503ea26dc448405383d2003c2668052804b239401240cf90c602bc05980cf118e036407880a10a6d036601e88390f8a0af468489211165033e43183091606291431f8deb074e044c6da858b01b22302057c0af118e033c4318b0316e614da067c26702be033c3e28165026603cc23782531121033e0c388c102be00f441c88c70f8a059405a8133019e06440cc82af0345061e133803d030e20e20afc267007a20e4463815f1182061e0c38def0f89057e2478267007a20e4007815f048618f43e28899035d057e0b2848f019e057c383870911a21ac43e2803d107202d45088857034722440d7890e81e3218c1c68c70815f154444880af1c3e218a057c03d107221fc3d180af0e0e03c2057c8d1015d066601e883902be1c243588cb50476224465f87c4832304ec5a640d981b2153c11940f192521f12071c0f1016500f63e280e310c600f440181650a9a017429b8169070633e406682a31295043e2c08d8081c7038c16185ed058619c408788c681c70b0c01e880301660c040718a3e821f006c2c080551b0228ec44840c585162aba002c191000a0312017c227005e071a066c0cd00be361a012c36101ca093467d802503ad02ee087827a816702ec05984230f8d02ee3d282bd0f9e004c3ed8199057202ec04f81e081771e943e780130fb602cc3e3826704aa1f443c58141143e1c1c46888e5034632cc33280bb0fc5068e05987c70282099c6bc87d483331f9400c82bd0f9d02ce13181a301ae02cc12740d781ee0a72059c0b301ae1f6a059c0b30345035e0d182c7186e1f940cc842d093e176c51d8e9b0eee1dec3d2840f0e3a1cc43a689ff0a8a0bf4189839906e6035a0d1c7cf00321f9403487a4833306640d58756833b07ac12480a9088a10fc0658567183220e20bdc6bb03b90136026852c82cf08dc1c8414984fe073c2fe849f0ec504a6009809081a3127c71b80dd0efa02c438786f502ce237204dc0b51cb5022e3e180131161018e3da8013110d012613f81cf0dee24242ad81e68037238c15c80630a560ab402481650116006c14f8287190205ec1528b37033a1d7a00dc12904ae0a1c111801b043e) (ReplayFast.packedGroup 6 0x29c400b800d0082009c04c80fd06260292013c017001a009c04c83830149009e4298175004e010404b8861013a208c04c8017001a05841c783890852011c050896d016202a42b7829911ae1ddc4e588d5005620ec3f8891a8143009c00b800d071201040b0809d10460e3c04b8861091e1214056891b0fe220ec05080dc804f010400b800d0396009c051838f016610ec6ab85e2816701040e58017001a02c42af8207124a05ac3af40b18082005c006826b01fa2922051c85d01320972013c09d1046026430b8563004e20ec13f80a3014b097442e40a3812e2184020809d1046026400b800d04d605cc07e86ef091e2202050c0b50f5d01060208282813f057c0f88021007e0b9a04ecb310133005c232800c812f025c411804303762d7404e8097802e0034052809e8083005c5b8800c802f02843f6854700820a84051885d0132208c04b8861002e05cc135856f00820e344e5877d0dea02843f6817f03a20584215804715ea1eba020c0a30082217200bc7af0146217404c8823012e218468482a10146217404c8823012e218405888d70eee1ebc68480bd071a272c078856f04e6005c13540b18132080c41140a7837217aa051c15d0143028442980a302e9028604c8823085a028443081b9144102860508099104634243d740a181422722051c04101262722020c09910461ebc0208099013b025c4114099813a037c04f80990296028c47082c50409028e59f87ec81330ab404e809f01be1ebc2168099031a218405188e1035218dc13540a390c20bdc471863906fd027e42e854b1736214a028c38d00a1027615c8a3b0a8a214a04cc0f502a5025608c80b280cb0194059408d822202ca035c06b0165022e06480b2810f031c0594079820202ca03ac10b016501b60a380b280d31334059406185de02ca02fc30f0165015e18080b2809301b40594045899602ca01fc0ef016500e608280b28053027c0144037866a00a2019c669005100be3328028805b19b4014402b8c2600a2013c6110051009625080fe8047178410d4021852209c200ac287005500460a28d54801b051442c400580120f44014800d010e001404f8181161d003600483d1005201e4002c00900161f0c0118145000a003441f827f0bfa00e43d38a27057e0a6c3da400d80460514004834107a200a4005810d0c2a003412d848c801b00241e880290c2a008c0a2800d010e151c587805708de00542af8230801b00241e880290016008c0a28341021a342c0e48082800b008c0a2800900161f0c1a08011021a0014164822b0312020c09e800c800b002400587c30f621e2441f827f0bfa001401087710efa1bdc38786f5023e1fdc0b68bbd05320a5c0ee8dc102ee1b6c05180a705a201240f74021800a20fc0048023028a002c3e185fd0c46123c46a856f121e2c3a002c00900161f0c41f8023028a0d04008810d0f1214843d380050efa23542b784030279001613f80090e1e1bd40b68299052e1ab436980210009008e004800b0f860d0400887b10f121484000849f0046009441f8e3704fe17f400380dd0ee21df406180b10dee1c3c33c811f0fee05640ad82cb05a2052418d817b08e5009600483d100520ce4004834100160434000822b0ec208a407640238012002c3e18341000210b408687b10f12099c011870717ce0d3c18c812101a21eb40bc822b0aa2018c3b08387033608a4030852d02ae38ea011c8d10049002e0488009803200a400580090026051407989968017050400c80290012002c011825902fe262c0548013028a371400c80290046002400580b3016a0642004c0190052008c016802f004e00240098145071e006401486110796318421385e6805f009c00480190052004c0a2802f071e00da017c0190052008c016c54d004e00bc00c802900461e74439802c805f009c00480190052004c0a280f3013e00bc01f81b507d200ca01fc0190052027c0098145001200fc247843b020602cc05a80dd107e0ce414681e4807f0064014809f00260514045807f01e6026201bc3890852184c12f83c680670f8c022402f8c2601d2004c033005e00240348013028a02d406e848f022900ce0178069002605140598103022900be004802f0282006401480230e0a1c2408b86b117b600b2017c0190052287c0114009803200a4011883f005e02d40598009028200cc247803f184600dc06b403f8026051425d84cb036a00640148179024500de38388e5137500ce0348013028a1134017800900260514034803f003200a441f876b0c2a02d40598179025a08ac0a0834108520dbc03582350236274c0aa8095013a00dc0b9805f0ade0844170831917d63394019405f83620fd413681b4807f050400c8029004609642c0808c801320fc0348019002600240a2402f907e01a400c8013028a00bc004c0290c2a03cc04f844f0896002408181070bc20ce46c98137036900be41f8141003200a40118b4d00d2099c50f898b0e0e1c240b9809b0d6202cc11580e100be00fc0174069803200a401182670152004c0a2806908de03cc0a08b53169a2d843838709107e026c35880b3140e032411240698026051400c80290046099c05485eb013e05045a98b4d16c21c1c41f8de30136123c05980c904560762013c0190052008c5cb8019002605140148023004e0e0c5c940278026))) (q (q (ReplayFast.packedGroup 6 0x1484000c001002a00840018ce90011000e008800b0002006400b800300421fe401d812e8023000400c8017002200cc07b808c8067000400c8017002200e413e80f7006500e641f8021000600e4256803d04aa03042bd81b6807b004400d40398002006400b803d0022000400c8039002d00f601e8800807309d40478033857a01f200ac019002d002e00080190016005a004c001000600242fb8033019e1fe43d3857b002a0952019c0090002006400b80110006006c12a854b006609a44434033800615ec00085f7006a005605e812b0a4630fa004c0010032005c008801b04aa002400080110036095400c8017008a0052008c0030a9a000400c80170066033c00880f711c1004600080330032005c16189210006152c00080110bee00cc0678019002e0b0c01c80030afa221c1328771125e0a1c19f831906622c2c2f881c5051e116414a81ec802300cc0008019002e015401980010032005c1618921000200cc0678019002e00e4008803f111e0c0c0df8b25034e1ce201fc0010066033c00c80170586000c47086710f861e4c02b891300b63632019c003000200fc12a818b0a8200e42a582550032005c01987f2807f000400c80170072002412a403d858e03dc5d285ee8013000c2a58dfd0012223a008c01111c500e600080191c3e005a019c089047e20fa013c801057a010a00ac469014e013c400400b81ee091a004c2c7008500060108009000200b447080ce8013000c2a6800904aa002c4008027000200b43d38dfd1a1232cc3fc400b800200b450d4009800200cc2f682bd0001001e04383c88003005c000800b000e009c09d803f0006002401c857d04c200f4093877d0e1e005201ec54b111d00e600480010016009c09d8007007e000c2be8261007200341628cf8807310b44b38084801300fc000802f11c10006003803f000609540048091057e0004020800c806f04a4006400b807200fc00b800b00be00f40098037001900f602f8d71122600f2005c017001600e600b8007007e009c0018039058a01440658cf90096052c41f80590f86011c06a405984c215f446a877d0e1e152c3da8141002b0d2c18c854100290146162854b1476018a025c2b91ae2011c1534039802e00fc0018255001200e42a58a270f6900e60038255002e0024000800c800f005c003801b0017002c12a4007802e001c004801b04a9001e3e18017007e009c001801b04aa152c2a087b5000e289c00640078f121ec42bd849f19c61df438786f50fee0d8415f81c5007220fc00381d50096053a020c54b19f21ed2013c027008101260148130808b1504001404181ca00fe01080d8807b021c04140218a9a000e051803f00ba22fc010803d094e000c41982c70f7e04d404d8d090e9222b44ff8cf9111500fe706888b1c3e028a01ece23014500ee07b82c7045d00e608e8dac804f0af41a080508043008401d80031066017445f82bf0f7e342449088ac804300ec01c80031066008400c885d004e038c07b877d0f7e091c02c86f5115a018456b88468077028c010800310662a743fe805d117e00e415e80f10aa2222c67c80fa8073028442e802b805a2c8a013c05d03b622fa010c00310660264032802b14922174013806d00fe02541aa8021108e019401e805d117e000c41980a9011601d4477875511ae07cc3bb806f038500ae42e802700da01fc04a8355004201ac423402780ba22fc00188330042211c13f802b10ba00f401d81cf10e61e7401380a911de037437588d70946124c37b892f0eee04944f68cfb042e0af40408aa10431009e032885d007a025c524806510ba1efc02e88bf000620cc010884704fe00ac2fb803d0076073c439879d091e02b44bf80dd000e38c43b8877d0ef602ac05c85530dee24bc37a874d024a036c4f68319007e1ff40bb80410dbe104c09f82d1133619fa010c09500ca217401e802106a201b403f80eb05be00e403c8a4880430254032885d007a008401380ad008a38c430b81fb01cd0086032885d007a0a440f8809f0bb2186430b8e3100920114010820f06ae070c2f48280812b2174046c03d057a0252035c065007a017445f80031066123c0568045011a001c718817303ee034a015c85d005a2174035806d007a00ac10782bd06b101ae42e803d0441019602e88bf007622b400188331a121efa01fc1d30689009e01f808b0ea9008601e89a300420b64013403f82be01ac089402180ca009c089803f011600843aa403b813a00a407b803a813b000c419809d007a038c11040a390ba0286001809910650176001883300ba027642e809980121efa02ec671053a1ff415e855100b901f60a881c100f9025e0228049022501ae0358754812b0544036820f01f101f61ac835b0402053202eca2b1115000e02e87fd000621741618551012d017604a807d117e000c42e805700361604161805d0f7e360404bca3b1115025604c8b2480fb000c516885c80bb000c02a885c8007017400d82b900320d043df8003128a00bc01488bf094e025202ec341000601f445f805f00d2017203ec3410006025c03e801b0c3a1efc1a08003012e21a404a4099834e065c3aa40978196000a023c287008d025603b88be808f002412a4041839e050c092821c806f0adc4b880cd1d2a020a015c03700fd009e0328094802f005c00680270132) (ReplayFast.packedGroup 4 0x4240038545000e33a412a8e1f0f6a221c684888f006219f2003c03b000e002401b801680132dbc003c009000e00540248052800f00ec0048085000e0034256805503261df4387801704c205f2004c01300120b0c2f885ed005a024c01d801b000e009c25080030f86223c05b813513fe1d2446d843906e600fc005801e8007006c0ff85810ee21df43bd892f0d921d3400187b5006a007e2a880ce8007128409c85f7016e04d46b281bd1b02009447e847f00e2171400f80030f2e137c38986b900f627b403340279162221c08787ba80270694004ce1f0011001e01d8027000e003400b801300b2010458780ce800f238c15c804300ae2c945eb803d0072001c02540599736009e02c805300132c8c07b800904aa016c0138d091c59016e01d84c6804f2e4c01340599c3e014a025c36d034101060e28041009500860078020807714ac67480528043008401d842480ab006c029c017000b001412a404b856e012a000c053000100160028000809b01340004051818a0002027c21f0001012e13d80008047008c000404582d20002007c00f0001010e0b08000808308e4000403f8626000201ec96f000100ee2c58000807306cc0004033833e0002001c00306f500862c880008033149c00040118a2e0002005c1a90001002605780008007)) (q (ReplayFast.packedGroup 3 0x5c00c80a9019a004401989290e121ac450b888f001e014448d80210001006600b801500260014023800b019e10b400d8009005e238c00240178306001200ac013001a03a400a400b800a004c00582c50be2005c0268011019900360098047085a0014065800d008a005c06780190037223c00e848f1109006600280cb002600544348076802f002c64740158036001600280138006005a006c05f001e032c03482ab0c86008c00c844c80130054001c10900562c8c00380031c3e0d042a282b08007002415a8921001a18740048287056a013c70f8003004d00360038009056a387c02b8b25007a00e42a287388013) (ReplayFast.packedGroup 1 0x800900520a82000c003000e0004002854500e500165cd80048003001c000801719a500060098047000a003400580cf002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462517 : (runProg 6 (evenMask 217) (s2462517,get4 s2462517 0) p2462517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h52 h56 h58 h60 h64 h75 h91 h107 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2462517 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3997,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1067,(R u101 (R u71 Z1997 71) 101),(R u57 Z3117 57)⟩,⟨⟨Z334,Z4102,Z334,Z334⟩,(R u57 Z1244 57),(R u101 Z2304 101),Z3322⟩,⟨Z679,Z1538,Z2464,Z3610⟩,⟨Z876,Z1751,(R u56 Z2768 56),Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1120,(R u57 Z2070 57),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z386,Z4123,Z386,Z386⟩,Z1325,Z2342,Z3380⟩,⟨(R u7 Z713 7),Z1562,Z2541,Z3663⟩,⟨Z901,Z1818,(R u56 Z2810 56),Z3935⟩⟩,⟨⟨⟨Z155,Z4055,Z155,Z155⟩,(R u71 Z1163 71),Z2154,(R Z3207 u122 122)⟩,⟨⟨Z459,Z4157,Z459,Z459⟩,Z1431,Z2367,Z3449⟩,⟨Z777,Z1606,(R u56 (R u52 Z2648 52) 56),Z3754⟩,⟨(R u91 Z948 91),(R u101 Z1891 101),(R (R u56 Z2883 56) u64 64),(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z284,Z4077,Z284,Z284⟩,(R u56 Z1197 56),(R u107 Z2250 107),(R Z3260 u123 123)⟩,⟨(R (R Z572 u28 28) u44 44),Z1495,(R Z2404 u43 43),Z3527⟩,⟨(R u65 Z840 65),Z1659,(R u101 Z2732 101),Z3830⟩,⟨Z1025,(R u37 Z1915 37),(R u121 Z2944 121),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,Z2022,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z339 7),Z4107,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1268 121),(R u101 Z2316 101),Z3327⟩,⟨Z685,Z1542,Z2484,Z3616⟩,⟨Z881,Z1755,Z2773,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1126,(R u121 Z2096 121),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z440,Z4131,Z440,Z440⟩,(R Z1338 u122 122),Z2346,Z3386⟩,⟨Z758,(R Z1579 u27 27),(R (R Z2588 u116 116) u122 122),Z3690⟩,⟨Z905,(R Z1865 u116 116),Z2824,(R Z3941 u76 76)⟩⟩,⟨⟨⟨Z164,Z4060,Z164,Z164⟩,(R u71 Z1171 71),(R Z2166 u122 122),Z3230⟩,⟨Z484,Z1447,Z2372,Z3458⟩,⟨Z799,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u52 Z2657 52),Z3759⟩,⟨(R u91 Z961 91),(R u101 Z1899 101),(R u57 Z2923 57),Z3961⟩⟩,⟨⟨⟨Z289,Z4083,Z289,Z289⟩,(R u56 Z1202 56),(R u124 (R u107 Z2257 107) 124),Z3294⟩,⟨Z609,Z1499,Z2411,Z3534⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1678 1) 37),(R u101 Z2742 101),Z3854⟩,⟨Z1032,(R u101 Z1936 101),(R u124 Z3097 124),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4006,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R Z1100 u30 30),Z2029,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z344 7),Z4113,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1279 121),Z2330,Z3337⟩,⟨Z693,Z1546,(R u57 Z2506 57),Z3620⟩,⟨Z887,Z1760,Z2796,Z3903⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4027,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1132 7),(R (R Z2138 u44 44) u58 58),Z3192⟩,⟨⟨Z450,Z4138,Z450,Z450⟩,(R u91 (R u75 Z1375 75) 91),Z2351,Z3434⟩,⟨Z768,(R u91 Z1584 91),(R (R Z2593 u116 116) u122 122),Z3710⟩,⟨Z909,(R u37 Z1873 37),(R Z2855 u120 120),(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4066,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1182,(R u107 Z2197 107),(R Z3234 u64 64)⟩,⟨(R (R Z488 u73 73) u76 76),(R Z1472 u30 30),Z2376,Z3488⟩,⟨(R (R Z806 u76 76) u79 79),Z1642,(R u56 (R u52 Z2666 52) 56),Z3764⟩,⟨(R u52 Z986 52),(R u37 Z1906 37),(R u57 Z2927 57),Z3966⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4090,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1219,(R u124 Z2266 124),(R u124 Z3303 124)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1530,Z2435,Z3568⟩,⟨Z859,(R u101 (R u65 Z1704 65) 101),(R u56 Z2755 56),Z3873⟩,⟨(R Z1049 u5 5),(R u101 Z1940 101),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4011,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1106,Z2052,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z367 71),Z4119,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2336,Z3353⟩,⟨Z702,Z1553,(R u121 Z2525 121),Z3641⟩,⟨Z894,Z1765,(R Z2800 u120 120),Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4033,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1145 7),(R (R Z2143 u44 44) u58 58),Z3200⟩,⟨⟨Z454,Z4151,Z454,Z454⟩,(R u124 (R u91 Z1424 91) 124),Z2361,Z3441⟩,⟨Z773,(R u91 Z1592 91),(R (R Z2642 u116 116) u123 123),Z3739⟩,⟨Z916,(R u37 Z1880 37),(R u56 Z2863 56),(R Z3950 u76 76)⟩⟩,⟨⟨⟨Z264,Z4070,Z264,Z264⟩,Z1193,(R u107 (R u75 Z2205 75) 107),Z3241⟩,⟨(R (R Z567 u11 11) u28 28),Z1489,Z2381,Z3515⟩,⟨(R u1 Z817 1),Z1654,(R u37 Z2716 37),Z3806⟩,⟨(R Z1020 u116 116),(R u37 Z1911 37),(R u121 Z2940 121),Z3970⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4094,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1232 u120 120),(R u37 Z2285 37),Z3317⟩,⟨(R Z673 u30 30),Z1534,(R (R Z2458 u44 44) u64 64),Z3591⟩,⟨Z869,Z1727,Z2762,Z3877⟩,⟨Z1054,(R u37 (R u7 Z1971 7) 37),(R u57 Z3110 57),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3998,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1070 u69 69),(R u101 (R u71 Z1999 71) 101),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z335 7),Z4103,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1245 57),(R u101 Z2307 101),Z3323⟩,⟨Z680,Z1539,Z2474,Z3613⟩,⟨Z877,Z1752,(R u56 Z2769 56),Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4019,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1123,(R u57 Z2074 57),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4128,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1328,Z2343,Z3382⟩,⟨(R u7 Z719 7),Z1563,(R u52 Z2557 52),Z3665⟩,⟨Z902,(R u52 Z1830 52),(R u56 Z2811 56),Z3937⟩⟩,⟨⟨⟨Z158,Z4056,Z158,Z158⟩,(R u71 Z1165 71),Z2156,(R Z3209 u122 122)⟩,⟨⟨Z460,Z4160,Z460,Z460⟩,(R u124 Z1433 124),Z2368,Z3452⟩,⟨Z778,Z1614,(R u52 Z2650 52),Z3756⟩,⟨Z950,(R u101 Z1892 101),(R u57 Z2919 57),(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z285,Z4078,Z285,Z285⟩,(R u56 Z1198 56),(R u107 Z2251 107),(R Z3263 u123 123)⟩,⟨Z599,Z1496,(R Z2407 u43 43),Z3528⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1666 1) 37),(R u101 Z2734 101),Z3833⟩,⟨Z1027,(R u101 Z1932 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1088,(R u56 Z2025 56),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z341 7),Z4108,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1270 121),(R u101 Z2317 101),Z3328⟩,⟨Z689,Z1543,(R u57 Z2493 57),Z3617⟩,⟨Z882,Z1756,Z2784,Z3897⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4023,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1127,(R u121 (R u107 Z2102 107) 121),Z3186⟩,⟨⟨Z443,Z4133,Z443,Z443⟩,(R Z1339 u122 122),Z2347,Z3390⟩,⟨Z759,(R u91 Z1580 91),(R (R Z2589 u116 116) u122 122),Z3696⟩,⟨Z906,Z1866,Z2843,(R Z3942 u76 76)⟩⟩,⟨⟨⟨Z179,Z4063,Z179,Z179⟩,(R u71 Z1172 71),(R Z2167 u122 122),Z3231⟩,⟨Z485,(R Z1469 u30 30),Z2373,Z3469⟩,⟨Z800,(R (R Z1630 u30 30) u64 64),(R u56 (R u52 Z2659 52) 56),Z3760⟩,⟨(R Z966 u67 67),(R u101 Z1901 101),(R u57 Z2924 57),Z3962⟩⟩,⟨⟨⟨Z290,Z4085,Z290,Z290⟩,Z1209,Z2260,(R u124 Z3296 124)⟩,⟨(R Z621 u5 5),Z1527,(R u107 Z2414 107),Z3563⟩,⟨(R u65 Z851 65),(R u101 (R u65 Z1692 65) 101),(R u101 Z2745 101),Z3861⟩,⟨Z1041,(R u101 Z1937 101),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z3983⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R Z1101 u30 30),(R u56 Z2031 56),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z362 71),Z4114,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1288,Z2332,Z3339⟩,⟨Z697,Z1548,(R u121 Z2516 121),Z3632⟩,⟨Z888,Z1761,Z2797,Z3909⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1137 7),(R (R Z2140 u44 44) u58 58),Z3193⟩,⟨⟨Z451,Z4139,Z451,Z451⟩,(R (R u91 Z1389 91) u123 123),Z2353,Z3436⟩,⟨Z770,(R u91 Z1586 91),Z2594,Z3713⟩,⟨Z910,(R u37 Z1874 37),(R Z2856 u120 120),(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4067,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1183,(R u107 Z2198 107),(R Z3235 u64 64)⟩,⟨(R (R Z489 u73 73) u76 76),Z1473,Z2377,Z3491⟩,⟨(R (R Z807 u76 76) u79 79),Z1647,Z2700,Z3786⟩,⟨(R Z991 u28 28),(R u37 Z1907 37),(R u57 Z2928 57),Z3967⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4091,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1220,Z2276,Z3306⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1531,Z2437,Z3569⟩,⟨Z864,Z1712,(R u56 Z2757 56),Z3874⟩,⟨Z1050,(R u101 Z1941 101),(R u124 (R (R Z3103 u116 116) u123 123) 124),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1107,(R Z2058 u120 120),Z3155⟩,⟨⟨(R u71 Z368 71),Z4120,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1312 u28 28) u58 58),Z2339,Z3372⟩,⟨Z703,Z1555,(R u121 Z2529 121),Z3651⟩,⟨Z895,(R Z1787 u43 43),(R Z2802 u120 120),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4050,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1146 7),Z2148,Z3204⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,(R u91 Z1425 91),Z2362,Z3443⟩,⟨Z774,Z1594,(R (R Z2644 u116 116) u123 123),Z3745⟩,⟨Z917,(R u37 (R Z1888 u5 5) 37),(R u56 (R u52 Z2866 52) 56),(R Z3951 u76 76)⟩⟩,⟨⟨⟨Z267,Z4072,Z267,Z267⟩,Z1194,(R u107 Z2207 107),Z3246⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z1490,Z2382,Z3519⟩,⟨(R u1 Z821 1),Z1655,(R u37 Z2719 37),Z3823⟩,⟨(R Z1021 u116 116),(R u37 Z1912 37),(R u121 Z2941 121),Z3971⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4099,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1233 u120 120),(R u37 Z2291 37),Z3318⟩,⟨Z674,Z1535,(R Z2459 u64 64),Z3593⟩,⟨Z871,Z1735,(R u56 Z2764 56),Z3878⟩,⟨Z1058,(R u37 (R u7 Z1973 7) 37),(R u57 Z3111 57),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3999,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1072 u69 69),(R u101 (R u71 Z2000 71) 101),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z336 7),Z4104,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 Z1253 57),(R u101 Z2310 101),Z3324⟩,⟨Z682,Z1540,Z2475,Z3614⟩,⟨Z878,Z1753,Z2770,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4020,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1124,(R Z2086 u43 43),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u1 Z395 1),Z4129,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1336 u122 122),Z2344,Z3384⟩,⟨(R u7 Z720 7),Z1568,Z2577,Z3666⟩,⟨Z903,Z1831,(R u56 Z2815 56),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z159,Z4058,Z159,Z159⟩,(R u71 Z1167 71),Z2158,(R Z3210 u122 122)⟩,⟨⟨Z462,Z4161,Z462,Z462⟩,(R u124 Z1435 124),Z2370,Z3454⟩,⟨Z780,(R (R Z1627 u28 28) u30 30),(R u56 (R u52 Z2653 52) 56),Z3757⟩,⟨(R u91 Z952 91),(R u101 Z1896 101),(R u57 Z2921 57),(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z287,Z4079,Z287,Z287⟩,Z1199,(R u124 (R u107 Z2252 107) 124),(R u124 Z3291 124)⟩,⟨Z602,Z1497,(R Z2408 u43 43),Z3530⟩,⟨(R u65 Z845 65),(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101),Z3835⟩,⟨Z1028,(R u101 Z1933 101),(R u57 Z3010 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1097 u30 30),(R u56 Z2027 56),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z342 7),Z4109,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 (R u91 Z1274 91) 121),Z2325,Z3331⟩,⟨Z690,Z1544,(R u57 Z2497 57),Z3618⟩,⟨Z884,Z1757,Z2786,Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1128,Z2117,Z3187⟩,⟨⟨Z444,Z4134,Z444,Z444⟩,(R Z1340 u122 122),Z2348,Z3415⟩,⟨Z761,Z1581,(R (R Z2591 u116 116) u122 122),Z3703⟩,⟨Z907,(R Z1868 u116 116),Z2847,(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z183,Z4064,Z183,Z183⟩,(R u71 Z1174 71),(R Z2168 u122 122),(R Z3232 u64 64)⟩,⟨Z486,(R Z1470 u30 30),Z2374,Z3472⟩,⟨Z804,(R (R Z1631 u28 28) u64 64),(R u56 (R u52 Z2660 52) 56),Z3762⟩,⟨Z970,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),Z3964⟩⟩,⟨⟨⟨Z293,Z4086,Z293,Z293⟩,Z1210,(R u124 Z2261 124),(R u124 Z3297 124)⟩,⟨(R Z625 u5 5),Z1528,(R u107 Z2420 107),Z3564⟩,⟨(R u65 Z854 65),(R u101 (R u65 Z1698 65) 101),Z2748,Z3866⟩,⟨(R Z1044 u5 5),(R u101 Z1938 101),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4008,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1102 u30 30),Z2033,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z365 71),Z4115,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1296,Z2333,Z3351⟩,⟨Z699,Z1550,(R u121 Z2519 121),Z3633⟩,⟨Z891,Z1762,Z2798,Z3912⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4029,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1139 7),(R (R Z2141 u44 44) u58 58),Z3198⟩,⟨⟨Z452,Z4147,Z452,Z452⟩,(R u91 Z1421 91),Z2354,Z3437⟩,⟨Z771,Z1588,Z2620,Z3715⟩,⟨Z911,(R u37 Z1875 37),(R Z2857 u120 120),(R Z3948 u76 76)⟩⟩,⟨⟨⟨Z247,Z4068,Z247,Z247⟩,Z1187,(R u107 (R u75 Z2200 75) 107),(R Z3236 u64 64)⟩,⟨(R (R Z490 u73 73) u76 76),Z1475,Z2378,Z3495⟩,⟨(R (R Z809 u76 76) u79 79),Z1652,(R u37 Z2703 37),Z3801⟩,⟨Z1017,(R u37 Z1909 37),(R (R u57 Z2929 57) u58 58),Z3968⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4092,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1222,(R u37 Z2278 37),(R u124 Z3309 124)⟩,⟨Z652,Z1532,Z2439,Z3570⟩,⟨Z865,Z1723,Z2758,Z3875⟩,⟨Z1051,Z1957,Z3105,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4015,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1109,(R Z2061 u120 120),Z3158⟩,⟨⟨(R u71 Z369 71),Z4121,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1313 u30 30) u58 58),Z2340,Z3373⟩,⟨Z704,Z1556,(R u121 Z2532 121),Z3654⟩,⟨Z897,(R u107 Z1799 107),Z2806,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1149 7),Z2150,(R Z3205 u122 122)⟩,⟨⟨Z456,Z4153,Z456,Z456⟩,(R u124 (R u91 Z1427 91) 124),Z2365,Z3445⟩,⟨Z775,(R u91 Z1597 91),(R (R Z2645 u116 116) u123 123),Z3746⟩,⟨(R u91 Z945 91),(R u101 Z1889 101),(R u56 Z2869 56),(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4073,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u56 Z1195 56),(R u107 (R u75 Z2211 75) 107),(R Z3258 u123 123)⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z1493,Z2385,Z3521⟩,⟨(R u1 Z823 1),Z1656,Z2722,Z3827⟩,⟨(R Z1022 u116 116),(R u37 Z1913 37),(R u121 Z2942 121),Z3973⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4100,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1235,(R u37 Z2294 37),Z3319⟩,⟨(R Z675 u30 30),Z1536,(R (R Z2460 u44 44) u64 64),Z3595⟩,⟨Z873,Z1749,(R u56 Z2766 56),Z3879⟩,⟨Z1060,(R u37 (R u7 Z1974 7) 37),(R u57 Z3112 57),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4001,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1075 u69 69),Z2011,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z337 7),Z4105,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2311 101),Z3325⟩,⟨Z684,Z1541,Z2482,Z3615⟩,⟨Z879,Z1754,Z2771,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1125,(R u121 (R u107 Z2093 107) 121),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u1 Z396 1),Z4130,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1337 u122 122),Z2345,Z3385⟩,⟨(R u7 Z725 7),Z1569,Z2586,Z3670⟩,⟨Z904,(R Z1840 u44 44),Z2817,(R Z3940 u76 76)⟩⟩,⟨⟨⟨Z161,Z4059,Z161,Z161⟩,(R u71 Z1169 71),(R Z2164 u122 122),Z3211⟩,⟨⟨Z483,Z4167,Z483,Z483⟩,(R u124 Z1438 124),Z2371,Z3456⟩,⟨Z798,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 (R u52 Z2654 52) 56),Z3758⟩,⟨(R u91 Z958 91),(R u101 Z1898 101),(R u57 Z2922 57),Z3960⟩⟩,⟨⟨⟨Z288,Z4080,Z288,Z288⟩,(R u56 Z1200 56),(R u124 (R u107 Z2255 107) 124),Z3293⟩,⟨Z605,Z1498,(R u107 Z2409 107),Z3531⟩,⟨(R u65 Z847 65),(R u37 (R u1 Z1677 1) 37),(R u101 Z2738 101),Z3853⟩,⟨Z1030,(R u101 Z1934 101),(R (R (R Z3024 u27 27) u43 43) u60 60),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4005,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1098 u30 30),(R u56 Z2028 56),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z343 7),Z4112,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 (R u91 Z1276 91) 121),Z2329,Z3333⟩,⟨Z691,Z1545,(R u57 Z2499 57),Z3619⟩,⟨Z885,Z1758,Z2788,Z3901⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,Z2124,Z3188⟩,⟨⟨Z446,Z4135,Z446,Z446⟩,(R u91 (R u75 Z1373 75) 91),Z2349,Z3433⟩,⟨Z764,Z1583,(R Z2592 u122 122),Z3708⟩,⟨Z908,(R Z1870 u116 116),Z2850,(R Z3945 u76 76)⟩⟩,⟨⟨⟨Z186,Z4065,Z186,Z186⟩,(R u71 Z1175 71),(R Z2169 u122 122),(R Z3233 u64 64)⟩,⟨(R (R Z487 u73 73) u76 76),(R Z1471 u30 30),Z2375,Z3477⟩,⟨(R (R Z805 u76 76) u79 79),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u52 Z2663 52),Z3763⟩,⟨Z982,Z1905,(R u57 Z2926 57),Z3965⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4089,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1213,(R u124 Z2263 124),(R u124 Z3302 124)⟩,⟨Z635,Z1529,(R Z2432 u79 79),Z3566⟩,⟨(R u65 Z856 65),(R u101 (R u65 Z1703 65) 101),Z2753,Z3868⟩,⟨(R Z1046 u5 5),(R u101 Z1939 101),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4010,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1103,Z2048,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z366 71),Z4118,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2335,Z3352⟩,⟨Z701,Z1552,(R u121 Z2523 121),Z3635⟩,⟨Z892,Z1763,Z2799,Z3915⟩⟩,⟨⟨⟨Z87,Z4032,Z87,Z87⟩,(R u7 Z1143 7),(R Z2142 u58 58),Z3199⟩,⟨⟨Z453,Z4148,Z453,Z453⟩,(R u91 Z1422 91),Z2356,Z3439⟩,⟨Z772,(R u91 Z1590 91),(R (R Z2641 u116 116) u123 123),Z3733⟩,⟨Z912,(R u37 Z1879 37),(R u56 (R u52 Z2860 52) 56),(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z261,Z4069,Z261,Z261⟩,(R u56 Z1191 56),(R u107 (R u75 Z2203 75) 107),Z3239⟩,⟨Z557,Z1487,Z2379,Z3512⟩,⟨Z811,Z1653,(R u37 Z2710 37),Z3803⟩,⟨(R Z1018 u116 116),(R u37 Z1910 37),(R u121 Z2939 121),Z3969⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4093,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1225,(R u37 Z2284 37),(R Z3314 u120 120)⟩,⟨Z659,Z1533,(R (R Z2456 u44 44) u64 64),Z3589⟩,⟨Z866,Z1726,Z2760,Z3876⟩,⟨Z1053,(R u37 (R u7 Z1962 7) 37),(R u57 Z3106 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4016,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1112,Z2064,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4122,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2341,Z3375⟩,⟨(R u7 Z707 7),Z1557,Z2537,Z3661⟩,⟨Z899,(R Z1814 u67 67),(R u56 Z2808 56),Z3929⟩⟩,⟨⟨⟨Z141,Z4053,Z141,Z141⟩,(R u71 Z1158 71),Z2152,(R Z3206 u122 122)⟩,⟨⟨Z457,Z4156,Z457,Z457⟩,(R u124 (R u91 Z1429 91) 124),Z2366,Z3446⟩,⟨Z776,(R Z1603 u79 79),(R Z2646 u123 123),Z3750⟩,⟨Z947,(R u101 Z1890 101),(R u56 Z2875 56),(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4074,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1196,(R (R u107 Z2217 107) u123 123),(R Z3259 u123 123)⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z1494,Z2392,Z3524⟩,⟨Z833,Z1658,(R u101 Z2729 101),Z3829⟩,⟨Z1023,(R u37 Z1914 37),(R u121 Z2943 121),Z3974⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4101,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u57 Z1242 57),Z2299,Z3321⟩,⟨(R Z678 u30 30),Z1537,(R (R Z2461 u44 44) u64 64),Z3596⟩,⟨Z875,Z1750,(R u56 Z2767 56),Z3880⟩,⟨Z1064,(R u101 (R u71 Z1988 71) 101),(R u57 Z3116 57),Z3994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462517 ok2462517)
