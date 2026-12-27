import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 90673421238059478307651620) (lf 123709622460577) (lf 16912539772)) (node (lf 1187857) (lf 1414164371881812010) (lf 9298240007368016167116) (lf 139649520484396)) (node (lf 119307280507017) (lf 1695949) (lf 3449251) (lf 16913031292)) (node (lf 29140078338083) (lf 5973401625) (lf 3539287) (lf 29140078338083))) (node (node (lf 13221568645) (lf 12819226795) (lf 196819561267238) (lf 131951596797976)) (node (lf 1220629) (lf 34638576148527) (lf 70926084202545) (lf 102266795671606)) (node (lf 981871590655615122) (lf 14832771277) (lf 3375389) (lf 17047347326)) (node (lf 125906229469349) (lf 14832853147) (lf 3539303) (lf 125906229469349))) (node (node (lf 2751537157) (lf 132504104607917) (lf 136905372803241) (lf 131951865233436)) (node (lf 99516339658901) (lf 140200551866543) (lf 827477) (lf 117660227125306)) (node (lf 86441664369572614550798358) (lf 62128917192781) (lf 3522863) (lf 16644833376)) (node (lf 3691307043) (lf 139103322218709) (lf 3359103) (lf 3691307043))) (node (node (lf 918820095555379332) (lf 34638441930775) (lf 132507057873125) (lf 131952670539816)) (node (lf 87421443301523) (lf 97926681115943859833552900) (lf 16980476124) (lf 16913006716)) (node (lf 123708011454623) (lf 120960776315076) (lf 3227973) (lf 123708011454623)) (node (lf 1044931881915957384) (lf 69825498701915) (lf 12483354682) (lf 1044931881915957384)))) (node (node (node (lf 1597573) (lf 97318390243469) (lf 1876069) (lf 94568200896536)) (node (lf 10805715085) (lf 12752216234) (lf 9298226494919463764140) (lf 12080144436)) (node (lf 972865490711134356) (lf 1794255) (lf 3178761) (lf 14362001487)) (node (lf 55528357437477) (lf 6510288921) (lf 3473761) (lf 55528357437477))) (node (node (lf 13221666949) (lf 1450033) (lf 860261) (lf 92369446043676)) (node (lf 29139004497941) (lf 69823216672799) (lf 111225898279995991730552880) (lf 13893025846)) (node (lf 86322065875085) (lf 13758931085) (lf 3359011) (lf 131955623329876)) (node (lf 125905692565637) (lf 68725987057749) (lf 3441009) (lf 125905692565637))) (node (node (lf 2751668233) (lf 132504104607889) (lf 15906726059) (lf 94569274638376)) (node (lf 117110136316053) (lf 12953567408) (lf 2040023) (lf 16644522042)) (node (lf 12819095707) (lf 62128917192721) (lf 3506485) (lf 16644866148)) (node (lf 819750800901554310) (lf 139103322218653) (lf 3473791) (lf 819750800901554310))) (node (node (lf 647199) (lf 1396149973103861782) (lf 130307900350637) (lf 98967589650476)) (node (lf 7895918115861830975622) (lf 1026932878448541828) (lf 1720445434923434046) (lf 14227767363)) (node (lf 106113677861009) (lf 1761367) (lf 3457353) (lf 106113677861009)) (node (lf 32438613270563) (lf 69825364451415) (lf 1695879) (lf 32438613270563)))) (node (node (node (lf 1597587) (lf 1062946280693907596) (lf 128108474179749) (lf 12886147096)) (node (lf 11879587985) (lf 33539064504349) (lf 8523751535) (lf 116560312827956)) (node (lf 1269787) (lf 1925339) (lf 3244303) (lf 15302516836)) (node (lf 99517145063587) (lf 136903762043033) (lf 3375461) (lf 99517145063587))) (node (node (lf 319495) (lf 62125695672361) (lf 860201) (lf 102265050841116)) (node (lf 46732801155093) (lf 140200686117051) (lf 132506789224625) (lf 125356540198966)) (node (lf 720662262378037388) (lf 647239) (lf 3457321) (lf 123159664394326)) (node (lf 8412526037914533249156) (lf 68725987057693) (lf 3539313) (lf 8412526037914533249156))) (node (node (lf 756683911430455428) (lf 11363464596172608667668) (lf 62129722712109) (lf 12886278184)) (node (lf 117110136283269) (lf 565315) (lf 1761463) (lf 1572943)) (node (lf 1318945) (lf 1008921229322190992) (lf 3424567) (lf 138554572243056)) (node (lf 89464347826474012186542088) (lf 139103053652125) (lf 10469212167) (lf 89464347826474012186542088))) (node (node (lf 1302673) (lf 105015642742935) (lf 132507057823917) (lf 13087637548)) (node (lf 84628054252200188107210772) (lf 5436399685) (lf 140203706269886) (lf 15033983072)) (node (lf 8264866511433774596240) (lf 12617996333166656798742) (lf 3244363) (lf 8264866511433774596240)) (node (lf 129204227498147) (lf 1843297) (lf 15033491552) (lf 129204227498147)))) (node (node (node (lf 4630683653) (lf 11879702695) (lf 127558718357668) (lf 116558433779736)) (node (lf 10134659219) (lf 33538661785629) (lf 140203773485231) (lf 131953475846196)) (node (lf 102815008792731) (lf 5436448781) (lf 3424537) (lf 2031823)) (node (lf 125906229436579) (lf 136904298930329) (lf 3408231) (lf 125906229436579))) (node (node (lf 1368199) (lf 132503030849705) (lf 7584161833) (lf 13892812828)) (node (lf 117108257235091) (lf 140200686117039) (lf 1085497268139327664) (lf 139650191573046)) (node (lf 990879889489035404) (lf 1695943) (lf 3506477) (lf 138552827412566)) (node (lf 2751782947) (lf 139103053766869) (lf 3219847) (lf 2751782947))) (node (node (lf 86321394720901) (lf 12148048020) (lf 68727060930605) (lf 116559507521576)) (node (lf 30238650343447) (lf 5167947781) (lf 14020102025498287898684) (lf 15033958496)) (node (lf 53328528777233) (lf 121510599237829) (lf 3391803) (lf 139654889193596)) (node (lf 128104984289445) (lf 9298167940976811278492) (lf 11543830572) (lf 128104984289445))) (node (node (lf 1433759) (lf 31339772813353) (lf 139104127590605) (lf 125355869110316)) (node (lf 88520954929301) (lf 647245) (lf 70926889525345) (lf 16107724912)) (node (lf 11476983971) (lf 5973401685) (lf 3359063) (lf 11476983971)) (node (lf 1053937981860438178) (lf 106390194929471084095537184) (lf 16107233392) (lf 1053937981860438178))))) (node (node (node (node (lf 1106053) (lf 90673421238059478307602444) (lf 1013431976714764448) (lf 17046757502)) (node (lf 5435957261) (lf 1414164371881811994) (lf 9298240007368016167084) (lf 100067638165556)) (node (lf 88520954912905) (lf 1679555) (lf 3482023) (lf 17047249022)) (node (lf 55528357404707) (lf 6510288981) (lf 3375457) (lf 55528357404707))) (node (node (lf 10000375941) (lf 12819226791) (lf 1612349146718060582) (lf 16644243480)) (node (lf 15944596496403) (lf 34638576148511) (lf 111225898279995991999184976) (lf 12886392886)) (node (lf 981886983952621714) (lf 15906513101) (lf 3490077) (lf 117661971955796)) (node (lf 125905424130181) (lf 122060556427418) (lf 3441003) (lf 125905424130181))) (node (node (lf 22541666230281) (lf 106114751733905) (lf 131957033566376) (lf 16644276252)) (node (lf 117108525703317) (lf 140200551866527) (lf 827445) (lf 123157785346106)) (node (lf 10805829787) (lf 7584096337) (lf 3375413) (lf 138553498501216)) (node (lf 3691372583) (lf 123709890928797) (lf 3383707) (lf 3691372583))) (node (node (lf 918828891648401540) (lf 31339772698647) (lf 139104396091627) (lf 16644374568)) (node (lf 100615582834835) (lf 125908377247941) (lf 16980476124) (lf 17047224446)) (node (lf 106113677893785) (lf 120960776315028) (lf 3375433) (lf 106113677893785)) (node (lf 1044931881915941000) (lf 69825498701911) (lf 1572999) (lf 1044931881915941000)))) (node (node (node (lf 1204359) (lf 130303739076749) (lf 13134568226422339960868) (lf 98966247473176)) (node (lf 10805715081) (lf 12752216218) (lf 9298240007367613317292) (lf 13087703092)) (node (lf 972861642219094152) (lf 1925327) (lf 3227913) (lf 14362992726)) (node (lf 55528894308389) (lf 136903762043093) (lf 3490145) (lf 55528894308389))) (node (node (lf 13221798021) (lf 26941189365801) (lf 7047258153) (lf 94568469331996)) (node (lf 46731190542357) (lf 106115691405495) (lf 111225898279994892218925104) (lf 116560447045686)) (node (lf 121506572230805) (lf 15906611405) (lf 3391779) (lf 16644735060)) (node (lf 125906229436549) (lf 53332555767837) (lf 3457393) (lf 125906229436549))) (node (node (lf 79790579942186610048679940) (lf 8855234388183685070992) (lf 130857723322538) (lf 98967321215016)) (node (lf 99516339626117) (lf 12953567392) (lf 2039991) (lf 138550948364346)) (node (lf 12819095703) (lf 132506252353741) (lf 3522869) (lf 138553766936676)) (node (lf 1384489) (lf 139103053717709) (lf 3506559) (lf 1384489))) (node (node (lf 647215) (lf 1396146674501730326) (lf 139104127639725) (lf 100067101294636)) (node (lf 7896026205551422750854) (lf 1026937276495052932) (lf 1720445434923302974) (lf 14228676692)) (node (lf 123705863905425) (lf 1540282755513507910) (lf 3490121) (lf 123705863905425)) (node (lf 58827831877675) (lf 69825364418591) (lf 14227767303) (lf 58827831877675)))) (node (node (node (lf 1597603) (lf 1062944631225090188) (lf 130307497435301) (lf 13087473688)) (node (lf 14027071633) (lf 33539064438813) (lf 7584210991) (lf 117659824472116)) (node (lf 32437673631771) (lf 1053962173398220994) (lf 3490065) (lf 16107044943)) (node (lf 125905424130211) (lf 136904298930389) (lf 3391845) (lf 125905424130211))) (node (node (lf 581639) (lf 62125695672337) (lf 7584161893) (lf 12886179868)) (node (lf 29139004465157) (lf 106115691372719) (lf 1085498367919587536) (lf 131953610063926)) (node (lf 990879889489084564) (lf 778319) (lf 3506473) (lf 125358687682646)) (node (lf 8412526040113757855876) (lf 123709890978005) (lf 3252619) (lf 8412526040113757855876))) (node (node (lf 24740957921293) (lf 1482916) (lf 68727060930661) (lf 13087604776)) (node (lf 7822122132367603810436) (lf 1614019) (lf 16712016089) (lf 1695936)) (node (lf 53328528793629) (lf 1080978823360118928) (lf 3473719) (lf 139654083887216)) (node (lf 89464347826477860678582280) (lf 9298167940976811344076) (lf 10470088732) (lf 89464347826477860678582280))) (node (node (lf 1433745) (lf 12819292327) (lf 139104396091597) (lf 13892943916)) (node (lf 84628054252196339615170568) (lf 12101532535098593296452) (lf 70927023841393) (lf 15301640259)) (node (lf 1306066984232058915) (lf 999917878962077846) (lf 3440973) (lf 1306066984232058915)) (node (lf 129205167038635) (lf 70925010329693) (lf 15301640199) (lf 129205167038635)))) (node (node (node (lf 4630814725) (lf 12819243183) (lf 129757741613220) (lf 117657945423896)) (node (lf 10403094675) (lf 68723570810909) (lf 1144046262788145326) (lf 16644472884)) (node (lf 120409073885339) (lf 5167947789) (lf 3473689) (lf 16912449615)) (node (lf 99517413531813) (lf 1117015867454570708) (lf 3424615) (lf 99517413531813))) (node (node (lf 1122313) (lf 132504104607919) (lf 136905372803301) (lf 116558702215196)) (node (lf 99516339626131) (lf 140200686117023) (lf 1024101) (lf 13087752250)) (node (lf 1302559) (lf 1827023) (lf 3522861) (lf 139652339056726)) (node (lf 30239724216359) (lf 121510733455517) (lf 3375485) (lf 30239724216359))) (node (node (lf 95118293082253) (lf 12148048020) (lf 62129722466349) (lf 117659019165736)) (node (lf 47832447000599) (lf 6778691653) (lf 16980476124) (lf 15302393956)) (node (lf 53328528744465) (lf 121510599237781) (lf 3506491) (lf 53328528744465)) (node (lf 792726454291169416) (lf 9298167940976408625308) (lf 12080021511) (lf 792726454291169416))) (node (node (lf 1695903) (lf 31339772813337) (lf 139104127590573) (lf 131952938975276)) (node (lf 84122774184073) (lf 745551) (lf 3195139) (lf 2031683)) (node (lf 93469629776035) (lf 48934106603545) (lf 3424599) (lf 93469629776035)) (node (lf 1417261) (lf 106390194929471083827036192) (lf 2031623) (lf 1417261))))) (node (node (node (node (lf 1204357) (lf 130304007577771) (lf 1013431976446263456) (lf 85772107743256)) (node (lf 82209907429036952849055752) (lf 1414164371814563866) (lf 8855504637150434525356) (lf 102266661453876)) (node (lf 119307817394313) (lf 1794253) (lf 3514795) (lf 14227767375)) (node (lf 29140078370853) (lf 53332287332377) (lf 3408225) (lf 29140078370853))) (node (node (lf 13221601413) (lf 16040452263) (lf 1908841) (lf 138548666662936)) (node (lf 29138736029715) (lf 69823216705591) (lf 111225898279995991999184944) (lf 13087719478)) (node (lf 1286173) (lf 14832738501) (lf 3522845) (lf 123159530176596)) (node (lf 99517413499013) (lf 1810525) (lf 3375473) (lf 99517413499013))) (node (node (lf 1677860873) (lf 132504104607913) (lf 1630363545496281130) (lf 138548935098396)) (node (lf 99516071190661) (lf 9371810785588483047582) (lf 696373) (lf 125356808634426)) (node (lf 10805829783) (lf 6510223377) (lf 3391797) (lf 139653010145376)) (node (lf 100616656707747) (lf 139103322218701) (lf 3408255) (lf 100616656707747))) (node (node (lf 918828892453707908) (lf 34638307581975) (lf 132507057873069) (lf 138549740404776)) (node (lf 100615985504407) (lf 125908377182341) (lf 2089087) (lf 1597519)) (node (lf 106113677893777) (lf 118761551593620) (lf 3408201) (lf 106113677893777)) (node (lf 1400875) (lf 53332690001951) (lf 1597575) (lf 1400875)))) (node (node (node (lf 1335431) (lf 792728653582860428) (lf 130307766132933) (lf 100065759117336)) (node (lf 11879456905) (lf 12550750362) (lf 1957999) (lf 12080242740)) (node (lf 972865490711134344) (lf 1794243) (lf 3162383) (lf 15034081376)) (node (lf 29140078338053) (lf 119311441764505) (lf 3514795) (lf 29140078338053))) (node (node (lf 73735) (lf 62125695688749) (lf 925801) (lf 98966515908636)) (node (lf 29138736029701) (lf 106115691405487) (lf 132507192107217) (lf 117659958689846)) (node (lf 121506572230797) (lf 15906480269) (lf 3375401) (lf 138552693194836)) (node (lf 8412526040113757855906) (lf 68725987057741) (lf 3482023) (lf 8412526040113757855906))) (node (node (lf 92919001391241) (lf 1482805) (lf 1941613) (lf 100066832859176)) (node (lf 117108525670533) (lf 106115624206496) (lf 2089175) (lf 139650460008506)) (node (lf 14966579351) (lf 132506252353681) (lf 3359031) (lf 139653278580836)) (node (lf 89464347826477860678582308) (lf 121510330736797) (lf 3539327) (lf 89464347826477860678582308))) (node (node (lf 9961593105864873607174) (lf 11437260579666835849238) (lf 139104396091621) (lf 12886310956)) (node (lf 1253401) (lf 712775) (lf 14093889002892771967038) (lf 14362001475)) (node (lf 123708011454617) (lf 1540282755513507862) (lf 3539273) (lf 123708011454617)) (node (lf 102816082665643) (lf 9371954918370892693662) (lf 14228185172) (lf 102816082665643)))) (node (node (node (lf 873787397950718084) (lf 1062946280693858444) (lf 129757943210180) (lf 10201194520)) (node (lf 14027202705) (lf 68723570860077) (lf 8523735147) (lf 123157382692916)) (node (lf 32437539397651) (lf 1679437) (lf 3375385) (lf 16107823216)) (node (lf 99517413499043) (lf 123709622493337) (lf 3539301) (lf 99517413499043))) (node (node (lf 1122439) (lf 106114751783085) (lf 62129454227497) (lf 10469531676)) (node (lf 46732801187861) (lf 106115691372703) (lf 1085498367919587504) (lf 16644489270)) (node (lf 990879889489084556) (lf 909391) (lf 3522857) (lf 131955757547606)) (node (lf 1368103) (lf 139103322218715) (lf 3449251) (lf 1368103))) (node (node (lf 24740957888517) (lf 1482900) (lf 62129722662957) (lf 11274936360)) (node (lf 1237015) (lf 1630403) (lf 16712007896) (lf 14228652116)) (node (lf 18143888220177) (lf 1744981) (lf 3506487) (lf 16913465468)) (node (lf 89464347826477860678565896) (lf 8265136760400524181660) (lf 11275395112) (lf 89464347826477860678565896))) (node (node (lf 1302663) (lf 12819292311) (lf 139104396091565) (lf 116559775957036)) (node (lf 84628054252200188107210760) (lf 12101532535097922191368) (lf 70927023841377) (lf 15302418532)) (node (lf 11208532131) (lf 1777753) (lf 3375445) (lf 11208532131)) (node (lf 129205167055019) (lf 106390194929471084095537232) (lf 15301927012) (lf 129205167055019)))) (node (node (node (lf 10000343173) (lf 16040468655) (lf 196819964198982) (lf 123155503644696)) (node (lf 10403111059) (lf 68723570745373) (lf 1144045712696787118) (lf 138550545711156)) (node (lf 120409073868947) (lf 100344827939109294114897932) (lf 3490073) (lf 16913129596)) (node (lf 125905692598437) (lf 1008925627905638552) (lf 3457383) (lf 125905692598437))) (node (node (lf 22541666164741) (lf 106114751766697) (lf 132506789388457) (lf 117658213859356)) (node (lf 117108525670547) (lf 105015911309487) (lf 1024085) (lf 13893058618)) (node (lf 4228128799) (lf 1958095) (lf 3359023) (lf 125359358771296)) (node (lf 3154452519) (lf 139103053766813) (lf 3391869) (lf 3154452519))) (node (node (lf 95118293049477) (lf 1499191) (lf 68726792429613) (lf 123156577386536)) (node (lf 47832446984211) (lf 5704818693) (lf 2072812) (lf 16107700336)) (node (lf 106113677910173) (lf 119311307415701) (lf 3522875) (lf 106113677910173)) (node (lf 1044931881915957412) (lf 1826911) (lf 12080701492) (lf 1044931881915957412))) (node (node (lf 1695919) (lf 31339772715033) (lf 130307497500845) (lf 16644407340)) (node (lf 88520954929289) (lf 876623) (lf 3227907) (lf 2031811)) (node (lf 1351717) (lf 6510288983) (lf 3473751) (lf 1351717)) (node (lf 26941055131685) (lf 106390194929469984315408416) (lf 2031751) (lf 26941055131685))))) (node (node (node (node (lf 1335429) (lf 130303739125925) (lf 1013430876934635680) (lf 92369177608216)) (node (lf 9731940489) (lf 104466155389082) (lf 9298240007368015970476) (lf 12886376500)) (node (lf 720660063086346376) (lf 1925325) (lf 3547567) (lf 14228774996)) (node (lf 24741763391493) (lf 5973385241) (lf 3440993) (lf 24741763391493))) (node (node (lf 11074183301) (lf 16040583343) (lf 7584161893) (lf 139648178307096)) (node (lf 15944596496389) (lf 69823216672815) (lf 111225344864161882050265136) (lf 12214460470)) (node (lf 85837127663781805736230924) (lf 15906480325) (lf 3440927) (lf 125358553464916)) (node (lf 125906229502117) (lf 53332555816989) (lf 3408241) (lf 125906229502117))) (node (node (lf 2751602697) (lf 132503030800529) (lf 16040960235) (lf 139648446742556)) (node (lf 117108257235077) (lf 9371806279240076607646) (lf 2089209) (lf 131953878499386)) (node (lf 12819112095) (lf 7583965201) (lf 3473717) (lf 131956697071716)) (node (lf 100617059377319) (lf 123709890863261) (lf 3441023) (lf 100617059377319))) (node (node (lf 647185) (lf 1396149973103861798) (lf 139104127639781) (lf 139649252048936)) (node (lf 118208171548823) (lf 954875284410613892) (lf 1720445434923434078) (lf 1695939)) (node (lf 123708011454621) (lf 120960574849172) (lf 3424585) (lf 123708011454621)) (node (lf 32438747504683) (lf 69825498701855) (lf 1105999) (lf 32438747504683)))) (node (node (node (lf 1335443) (lf 1062946280693907620) (lf 130307766132901) (lf 102264782405656)) (node (lf 14026940553) (lf 33539064504365) (lf 7584211051) (lf 13893009460)) (node (lf 972865490711117960) (lf 1925315) (lf 3211535) (lf 15301640271)) (node (lf 95119098552483) (lf 136904298930391) (lf 3539297) (lf 95119098552483))) (node (node (lf 188423) (lf 26941055115281) (lf 7584161833) (lf 100066027552796)) (node (lf 46730922074117) (lf 106115691405471) (lf 132507057856689) (lf 123157516910646)) (node (lf 121506840682645) (lf 663631) (lf 3424553) (lf 139652204838996)) (node (lf 8412490009117514285188) (lf 53332555702301) (lf 3506545) (lf 8412490009117514285188))) (node (node (lf 684626317392527492) (lf 31339638464533) (lf 68727060930667) (lf 102265856147496)) (node (lf 117110136348821) (lf 12953452704) (lf 2089143) (lf 1597632)) (node (lf 14966841503) (lf 1080987069898670284) (lf 3408183) (lf 16644964464)) (node (lf 89464347790445215167578120) (lf 139103053717661) (lf 10201653272) (lf 89464347790445215167578120))) (node (node (lf 1187975) (lf 1396149973036613654) (lf 132507057823949) (lf 11543273516)) (node (lf 31337759301641) (lf 113263053914246) (lf 1720444884026638398) (lf 14362894422)) (node (lf 123708011454609) (lf 1540279456911376406) (lf 3195211) (lf 123708011454609)) (node (lf 102815948431523) (lf 9371950412022486253726) (lf 14362402902) (lf 102815948431523)))) (node (node (node (lf 4630585349) (lf 91277957943850287122169894) (lf 129757943210148) (lf 13892780056)) (node (lf 7674638256168252833928) (lf 68723570860061) (lf 8523735087) (lf 125356405981236)) (node (lf 50031738724379) (lf 5436448837) (lf 3408153) (lf 2031695)) (node (lf 125905692565667) (lf 136903762026649) (lf 3359079) (lf 125905692565667))) (node (node (lf 1237127) (lf 106114751783081) (lf 7047258153) (lf 13087506460)) (node (lf 99516071190675) (lf 140200686117047) (lf 1085498367650955440) (lf 138550679928886)) (node (lf 990878240020267148) (lf 1712335) (lf 3391789) (lf 16644751446)) (node (lf 30239321546787) (lf 123709890977949) (lf 3187075) (lf 30239321546787))) (node (node (lf 42334217805837) (lf 12148048020) (lf 68727060930637) (lf 13892911144)) (node (lf 30238247673875) (lf 1613893) (lf 2072701) (lf 14362869846)) (node (lf 53328528777241) (lf 12544200349672429617172) (lf 3522871) (lf 17047683198)) (node (lf 92919941079177) (lf 9298167940976811344028) (lf 11543085063) (lf 92919941079177))) (node (node (lf 1433735) (lf 104465886920854) (lf 132507057627309) (lf 117659287601196)) (node (lf 84628054252200188107194376) (lf 12101532535098593296392) (lf 70927023743073) (lf 16107044931)) (node (lf 11476967587) (lf 53332287348821) (lf 3391829) (lf 11476967587)) (node (lf 129205167022243) (lf 106389051217826615441096736) (lf 16107044871) (lf 129205167022243)))) (node (node (node (lf 11074084997) (lf 11745452199) (lf 196819964198950) (lf 125354526933016)) (node (lf 84672462880915) (lf 1564735) (lf 1974385) (lf 139650057355316)) (node (lf 837756402579759250) (lf 14027432133) (lf 3522841) (lf 17046683727)) (node (lf 99517145063557) (lf 1117015867454570648) (lf 3506535) (lf 99517145063557))) (node (node (lf 1677795333) (lf 106114751766673) (lf 136904835899561) (lf 125354795368476)) (node (lf 117110136283283) (lf 105015911309471) (lf 1024053) (lf 116560715481146)) (node (lf 6375612447) (lf 6510223437) (lf 3457327) (lf 131956428636256)) (node (lf 3691323431) (lf 123709890928845) (lf 3416479) (lf 3691323431))) (node (node (lf 112711552966797) (lf 34638441930791) (lf 59930162339885) (lf 125355600674856)) (node (lf 47832447049751) (lf 6778560517) (lf 2072796) (lf 2031808)) (node (lf 106113677910169) (lf 121510330671253) (lf 3547567) (lf 106113677910169)) (node (lf 1044928033423917192) (lf 53332690034775) (lf 12214919222) (lf 1044928033423917192))) (node (node (lf 927837191354318982) (lf 31339638497305) (lf 139104127393965) (lf 138550008840236)) (node (lf 119307817394327) (lf 12175328519692063703106) (lf 3252619) (lf 16912449603)) (node (lf 24741763391523) (lf 53332287348761) (lf 3490135) (lf 24741763391523)) (node (lf 59926672416805) (lf 123710025212065) (lf 16912449543) (lf 59926672416805))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16722e7c0130b9d179e00980110b6d0d5e0f384fe85bb0b741ab45e58aaa15041b740d98686146406c44ab846212aa2d4c4ab0a5f14bc2d441d1836e05fc0e845e38832105c2eec32705cd1756038824a810b014c1a2808485ab0b541b942358baa0a2a08cc235047e1ee408c807e8bb3043c083838d01d5175608e830c8b9f00442e941b1842208342328471002600240d844ed80ea13b200ac5f90029170e2f885c28b7f18042df45b98b9e16e22dbc5fd0b6d16d62ef85b48b5b178c2d645ab8bba16aa2e9c5ed0dd5168e2f785a28b3b174c2ce458d8bea16322bfc6030afd15ce2ea85728ad717642b543138bd20c4a2afc5e70abd05e601c817885ab0ce416a45698bd215a2189c5e50625004e009831280130024189401180220c4a00ac6f90029170e37880148b7f1c0400a45b98c2600522dbc6fd002916d635280148b5b1b3c00a45ab8d1600522d1c6ef0029167631b80148b1b1bd400a457f8e0600522b9c653002915ae33880148ad31b9c00a455f8dca0052186c30d00290c0e181801485a70b4c00a40018b720002036c5b700d9085e2af82168a6b157c29a453b8abe14ea2b3c5b50acd14362df850c8ab316fc2ac40858b1a02122a0c58d0afd14fe2c6856a8a2716b4289453d8b5a16aa295c5ad0b3914a62d685688a4f170c29341738b8605ca222c5a308890c762b9831c842f150410b45278a7a085a289c53f042d05ce29481728a1b14ac0b941418a4e0502042c513010901b6286806c8a23144403640d7805e035a3f9c0090fe51fbe03887ee8f9f0e0c3fd44ed80f61f3a24ec37b0f690d4e27b84ec85c30b44170404b805a012a173c2d305cd014601a8050809f00d40274351866e0d4a1a7c33706a1087e19b834e81d300dc07440eb806e03aa0bcc21f02f1072601c81c885d30b4c17442eb85a60baa24dc33d09350fbe19d83ee87db0cec1f642ef867a127216ac2d505dd040e01a8102813704ac04d482d8922107a415c2b705991ed606d836c89f7036c360400189f600020f8c1f1041d15762af855c812302443da482983de0a221f5c12105150fa61f583e90add209e0398071058d209619d83370809208e0df8491084520861d0828a903f1b0c36683e30d8120760b1816d07ad0ace15a82b300fd1eb612187ac88bb117422c874687b70d0c25543d787b60c141eb481b831e07bc10645b387be0daa2b0c5b30ac1206606d86a28a1716cc2854817885a0bb4179836b0af706cc2b145018a0215ea40ac47309b5204e11e82c88207022c00e8103009d204622084d4901f0ee41d1480d868a0bda06cc58707f9035e06c80d709fd0a1e06d826882330464143480b887e1062404c1650f71201e218880585da10823fbc23f046a01fa2b8c3890ae1147e1c487f68a3316d428c45078a0e147a287c50f00d91516128854501ed200e176841c8a63033c12a45038a0614c2297c5b50a5d20060d082528fff069c12c47fd8652106a3fdc0ab0fed15c61a183fc85ff15c417f451b8a6216b428d47f987060b6c1ab47f782ae012407b40fd81fa076a3fac47f09c514762c6851c8fe71fa40d181df082e1064193802105cd1fc60df82668fdf01cc11f82c7059910ae21581bf03991fb60df843103a115e61dc83668367170c2bc41ad835a001c0d9409b81360e8409047eb82d2090c16647e983460b9420c47e7847201fa3f2c0c706c91f8e124823b00fd13b624883e309d91f86134826701ba070c0e084fe8a470d2425542bf844a08740f042bd854a09a20f6c1ed00fe046415f828a83db07b415e45058922128a15ec2bd05110b0e282852285830b04161807e8fbf1b6c23686dc8fbb06d40bd47db83de0a323dcc2ad0f711f661f184ea8f9f050c145828d028e1f3a3c7c2b9057601fa0bac1e102ea078a2cbc78f0b2d1f5e1cb80c302151f5626284bf0e591f4e34d84c50e551f063e086910fa3130434b47cf844201fa3e6c47b082d1f2e0ca82528f9311341d284da8f8f0c9c3e2c32509b51f0e1cc84d48f83130c3dfc4c50e4d07160e281da8f7b05b41cc810c8f770834107832d00c11ee6157807e8f67071c3d947b7838a09da3dac21b028e01fa3d9c2b304ed1ec611b81c703c1149628385248f5f14dc2d347ad846e01fa2c9c5bf0b251eae0c882528f5311d426e45018a02161a29bc5bf0a6d1e9e05b82548f4b11ec26e47a3833619e2375c6eb00291aee2f6870700fd178635d85e100291e860d0825a8f3f05b4203479d848a07823cdc245096d1e6621f84d48f2f139c3cac5c10b051e4e3b2852c8f23032412a478f8b8616923c6c0f10a9b15342e185148adf01b417f850f0b7215ba3c5c3c306c51e1e1c987868f130f3c26f478787820d8a2c5c58d0b151e1620883648b7b16f42d347838b8216923c0c0bf04a9166e2da859a8aaf141c2ab477f887e105a2e0c5c30b811df62cd85b50b8d1dee1f183f88ef30f3c27047778b8e15462da85508eeb171c3b9c5b50af51dc60df841e8a97141c2a545458a8a16fc28b476f819e09623b6c05b00fd1dae1d883f882f305e40e4476982d60e6420245bd8b7e16f23b3c5c30b2d1d962e1854c8ec7001400781ae89ff000403684fb0b72143a27ec00109fe13f22bbc5bf0aed1d861e084da8ebf0d3412384b68ebb16fc2a2475b8336094a187c30f00290d061a083af07f9) (q (ReplayFast.packedGroup 6 0x166612f84208a1b18fc06588ec830707040f48183084214342cc4445891e07ac22248fb85da036c447841c91f30d941b1832505d123de0058003001a16b247ac09906cd23ce02d813491d7032c47548ef91de1212478c2a50fb123be18883d491db163405d863e91d7067c12d48e98d3e09ec35c48e7897e12ec34b48e58ff209ec34f48e3854a1bf2470c36306c202fc16948df844207e246ec6ab04f61a4246dc0350072078246cc2ab0591235e0f0817503912356356827b0d25234e347827b0d5102b605686a291a31acc13d869884df12e425b8225088e0bba07bc2a504dd02b6343827b0c2100fe056803f01ed233e028810c803b042400e810c919b1d143a184f30e7d18e60ee808d03bd02d605a80a90c3117a631c85e88d870bb41be83e30d85232e38c846708f2179a239c71908e6118c2f348c980920e2407b417b8442088c0bd48c780f601f416347fd865a1ff2462c2930505230e1d383e107f123061a183f4917f039408648bd821e051408548bb87a2205245cc16502ba01fa45bc01705c122d612b801d009d22ce00f804e83770bb41b841b7837606dc27f48b185ae0d82457c0db07022232456c5810aae09aa3cac4eb0f2a0fe2455c0db05da0dba454c43b09a9228624888a0914f0f941ef856e8a5314a444f48a5804200ac0ef48a3868610b4282476b82ae1daa450c6fd0efa108a44fc42d05da0bda44ec50106d5226e2138491083920b6213882c913303243ff48038922200a448c43b0831223e44a83708f8b0b9c23c87c487f70d0c1fd478d8f1a09a2444c5550a820db2365c6cb08292216179841d0ece158a366c0c104a9087621d8415063e12e4259821d05dd1b2e01582e68d930d0c21c84a88b2f165c20e46c3883a1a862cf854106d5141627b85048d0b059412182ce8c630bb41b545ed846207522f0c6c90bc2183c36186308bc31a842f686cb0d0a131435f80c701721782365c6a10bda031405b85e08d871b0c35f84bd09821b2a361c6c30d0a12fc26186cb8d96225c36246c38d4217b405f80d10bc11a8636486a10bda1b0c36584bd097e12ec35f86850d8a032421d860f0c6318c436346c3910a1b3434284c30d8a137423386c28d9b1b3436385ed019218c430746cd8d4210ec36284c10d7e137423186c38d86137a350c6a10c1e1b34442c6bf098a130434286c50f6b066412946cd8d921b061cb84d48d431ed4364464f86da20c407846318c62193c26384cb09921b3435086c104fa036c21781bf092209ac442841e8f6b1ed4318864f0996132435086c104fa036c44747b58d920dd426a46318d9217b4318843f0f6918c62f686310f6b1b1426184c10d0a1afc05f889104a51b0e35e83b9111118c631886bf098a2004342463189921b0426586a109aa0dd426385ed01420e4c1ae83970fd21b0c20c860f0342064c06d87b50d0a17842c0827b017a141c318881f82ae03c22f6c5ed0d7e131440f489788da137244ac5410b3d224e1e084de9123067c0c885e08bdb17b436284c3103f095434245ed8d92095434284bf0d96224416b85ed07721e1c1b183750716207c42086c6903f1b043618343102e131c40f45ed84aa1a1425f85ed0d95224612a8685097e1b2c2bc85ed89ba1af423384790bd9223e0df888d85da179216ac0d507ba0b52445c41109a922261e585ec8f6b1b0440f87b490ef0a1c43b849c8fcf091c3f343c38786030c1b14887837e1fc421188858a56154a441c02905d100f601e80a701ed220627384a38f06128a2bdc36b0af60bda28cc5190b0d21fe1f184e690fb135443dc4c9073921e612082ce8bcb179413548778a8215523cbc79707e921d631780cb0b6921ce13e86a28eef0a943ec8777050d21c615287f10eee1bf2437c2a305421442436c2cb059e08fc3c7486b834e094a434c70f0de617cc2b74701859e1c0416548678e3a004c00480110b7d173e38385ce8d4b218c352486588ea11fc430486388da11e4430c7150026002400880148d4b1d1c388847300260024352485788ea215a42fc67b08da19e2287c2a9054e143a42ec15907f9216e05d80cb0b712166017802d01e9215e23d8746827f04f409f84ea90ab0cd419984e6909b195c42648538b922146295841c909f069412d484d8012004c00885729097132c3aa4701856a1f8a1d5c15707560d0c380484982fa094a423c49109cd211626586aa8b9f00242e7484389961aca420c46d09b520fe16782cb056a1fda2a3c5470a06075241ec4cb0cd518de36986369077132c351483988f6136a2f4c0090bd11fe626384cb0d7115de26586828a2f02ac1d587cf0a2e15dc3fc483788f2119c329c68f0ca520d604c80e890671aa40098009002216d2418c1b30a291c0638084a8905f132c30647fb89ce1c0e3ba836a8e0316bc2c583fc8dfb124427446f980921fb237ac4c90e711bc615286f08bdb00242f646f184fa1fc22f3c0090bcd1bbe1f083e70add075602481d482e707a40b946eb898e1a02373c4c70e5d1b9611780530405075621c81d48d9f19cc33d84730be300242f846a580221632345c4c90dad19c6263869e8ca7004c00880090b5518de0098011001216b22b6c5350ad9184e06580bb0b6d180605d82548be30044009856a81b3055c1d5838501b21f3a2f7c7f10f2607322f6c013002217822f4c0130022) (ReplayFast.packedGroup 6 0x864333808b0e5e131434f88010359086626387f904321324491873a85371fb42b682f68433131c045872f0432131c129862701160a6c39743c38b4214d40e64219898a1a7a0f1c1e30432072214dc1ad098e06640d587a70afd06b6260874c81c322f4075408b898e03843a6891b035a08e404541ad8116131c264873b0ff200ac0138365072e189c0d6819f0cce09f43c241ad898e038448d874c81c3022c26384c90e761fe417280e1034606ac01386670d3e0d9413c878481c3022c17284c709921cec3fc8419087e134c333836501a2031c34f862704f22482045c4c709921cec3fc80e10536199c0df81ad0d3e09e43c282ed1242189c06183c30e8a0df42f280d50fae022c08441ad835a1dbc07041ad898e1fe414d866709921cec20984c7035a1d34070839701860d8c1e784bb0eb106b60d684c70ff20a6c33381bf01c2132439d8197034e15fc34f82790f0a1e2c3a282ed06fa24642f241ad898e0a6c33384c90e761fe40d684139246189a0d6c1ad098e038406184130eb2245407080c304a906b614d80e10a6206b214dc4c701c20a6c3a688df098e246a14dc29b01c2131c30181a108261d64263891488270f3c1b3841309b5180e14d843f098e095c30186c10c4d180e26584c711d21fa214dc0e1098e132c06780c3017a189c2bf88e903261fa2070c7f9098e1da434f864701c21d14264873b09960a6c31380db11d2055c054891685370a6c30183970f3223e214dc603098e1da434f829b11ca247214dc4c70ff2132439d864701c20a6c3b4869f0c060284403874504a2152428e8927123b189c1cb84d5087e2472494c46b09b9201e0be8603098e1da4403869e924f036c1bf881e924b0d0c21682f2900f131c261874d087e10641ae84d48c07180c2a9852b098e1fe4264873b0cce06fc4034603898e1fe4264873b0ed21a7c33382790f0a09e40df826b01b6189c133829f0c061c8437184d5124a1a0416482cb02be1fda492c42504f206fc0c284c30e9a10ec3a9823105da073429687670841245625f869e8f0b0e5c49086268ed3131c3b487590f02094c2bf819909761d323b4c4c70c8e03843a284c90e761fe426f84dd06560ee4489846708d6118c3a686810ea61e1412a87ab04a60284064866702fa189c11880db06fe055c13e80f10a3610aa14dc4c705361a7c48a87688537131c14d82990eb21a0426f84dd08d60ee41e58912923f052404d4915898e0954129819502ee1a0414e82930eb21b8c2f084df051a0a24157809a81c3131c070891f0d3e131c264873b0ff224940cc82570192189c48a89230ccd24961c984c70e9a12ec3ac83c109b60d8419382e8924709f4490c1bf115d247e48f8393124624841b044ff808213fa490c4c70726135420687611241248e26383c1124312fc3ac491f898e2476261874c907303ac08640e1898e03843a688391237130c34f4839898e15fc1c980bf11f11e1626387698f0215fa070c4c70afe191c48a87690dc6131c3fc86670f0a038405f869f0536224c3ac478584f21e0434f4769898e199c2bf83930ff21b8c3b4827909aa1a7c05f878504ad1da626387f90cce06fc264873b01c2028405f80b90d3e189c06d826b0a9e1d741288185097e1a0441c875881c3131c3fc8667037e0e4c264873b06c60ecc457862702da043c084805101c2023c1f7876890730f0441c4919898e132439d87f901aa036c31380b90212042c045c08b00a1245e176838101e2240428a4915887e0e4c26a478b817a1e2a3f4c0ed087e1fa426384c90e761fe445781b503bd244e3908013002215fa488c5dd0d25237e30087ab11d615fa11ac2ad051a05dc0fc411d823a003c0028311046a237c146490f85160a3415681f8921b0bb4480c1b306dd03be48080ef1217177439b40ef89a203ba484c47b0429241e06685b6920b177443fc4d10e6d1dd63ba887e92070b9420d4901899603ba47fc46709b918e63d881c7046e18e400f81dc8c7301cc02787b083bf18e402781de91fb162c1fd48d587a2138a077c0ef116b1a6c13d86b491630b2416582371171206632f869704f21ac2077c4c90bba2352056c225098e02b437186dd06961b6c07786d9100b177434540ef885a132436b88030b3e14fc2a084c10daa20141c988b101dd20161e0875f89761b82077c2ed070210b417a80ef06dd177621684910d850d2e21f879903421e841378419082e0d742ee426f80521062123c429100908e60688256844b1d7c2208225048e132c0568239036a09bc0c8819f03421b6c2d684c10f021b5211cc4410ebe132c05684c9044a091c26a84c7047209bc0d0861106ea1b5c37182ed0db610a426084210daa167c1c985410db20f8c40c837084df22d40ef42398ebe132c056822504721eac0e44225888213543af84c7044a0e4c137834b11fa132c05681a10f42106401482e684df12e413784b691fb110426a822507261d7c36a88b389821b6a112c441098e132c112475f8882131c12284d509961d7c112c225096a12dc191834f095b01cc256422584de12e447e8073044a22ca47ec2ef060e0d3c256c08f11ad09be22384ad05de09bc03988b3857e22cc0ee48ed896a12dc1918093069d1d7e12288ed03ba078400f804f00e61d7c1a682ef088e12e2476c24504de10041a682cd04460724003804f02e9))) (q (q (ReplayFast.packedGroup 6 0x171c0e484c908f61c2c0bd890f0512026c14f83530e1a1e1c2628706813b003c109871d066e132c26e8465011601f418584c90e16058c0e4843f08f607e44878289013a0a7c0ee86170f860ce438641dd855a1aa20e4c2130e3a1374232868f09861c420b1c3370416084c38e84dd02c6003c26581c9061201ec185856902420a344878207040a1e940ee82cf03b61c44269810300420d941d142ad91a60a1a0bdc2130e3a022c105807d061607e43d287110ce60b12007c2130e3a0cdc18084df09ba082c24f830900f60c2c007800702f60ab4090828d03de121421f841909aa0d6417541c984260cdc105830900fa01ec0e48179001e05ec090828c88cb082c24f833706160c043ad8253034212121b9c2ed12490d261a9870c86770d2442e4329833e1192109c2130e310b0611482c884270cdc04583290e1a0b04383839309aa10fc10942c18da6022c194870d0582185c264870b0416124426586a905da10b430188510af90ca610584c906510cde19b86568673082c19c833b0bba1c2c1c88372866f0cdc38c4235846a0a2a234c1bf10591196062825a866f022c36984650c2e132438582c1066e1c32232c4cb0d521324491870a866f177410542c187320b02105c20b066e0cf626e871c866f084c38c820b0e2a0cdc19e843b096511860c28250879b0d9c208802b05d10ea60df826c83770f8c0dd400183820002105c20b0e310b060b688248417082c38a830906160b0438886a508c2132c354843b09aa132438583a9097a1c1a1d4c3971246185a160c2c10e2a0c2c1808409075212241e684af0996119416486d288cb131c03d88c708ca130c347446589be0a3404d8254879b1024185830109121354261868f09be09541ad83a287531c5418485e7097611921d1c4c10e0d0b8e13c87f08417195c105871485830c2403e830b05c6179c35281f902ee0b02105c20b066e0cf43cd86d285c701f418583010e3a0b8c0fc8489097e1ed434742e38e2a081c23882c10e210b16264870a8583130c129868e842712ec388420b88821c620bdc2130f56003426584c702c6084434382c109861b6c0c9820b02f611e423382c505c618da0b1c4c90116058c38683298bba1c2a171c14f077a0e8a160c28b0512046c0fb87e900250ab60c9818f0909084e370871d001a084634287b91161082e0c9877e83e312f40bac4bb0e4d04a609486dc8233248c36b409192461cca02fc3a9012207bc02f8175023206c20f6c2790d6904660f6800d03de046416741ed801a22e41568828825313cc371409181220ea40f7805f02ea07b4094872d09821d2a0f6c00d03de017c108811909ba1b8202fc05f10510246414878903da1f6c0a4800d01221b7c3fb82ce83db00341d481ef00be05d440481ec832f065c37041ed8dc206c625d86da832f12fc3434175832e084c234847c80bf07bc00683a900be016c00987b905820a340a481ed058a05ec113820b089504b636c86dd0bba1b8a094c47f08d6004a048c76f03de00341d484cb098e0b8c144828d07260e5c269829f02921e2419481f1012205d41e681b1025a04a41b341b1842211dc0d843cd8992131c1e6866682eb001c0ba881b010e013a3b7c1950edd07c60cb81f1082e11f623e8012879b1fb440683cd0e721cd42298732879b131c045880d0e621ce439a83cd06861bf43c18504901b203439e84c30d29203604584cb0bba1884401c9230d65199e32e86670cb51db637e86988653086c19443cd89ea2332194c11905890b8e0f7800d075220a4194819702f60f34171801308d20a3410981490ed90f360cb836108360f342348012865320a40f7800711f202441b0812b051902460f7800d000e0ba4193832506520844048821b023204d40a484cb098e0b123f6c439086e1d1a3f4c4dd0f170cac26f4785808e2032333c6610bba199a35cc2a504cd12d61dc83cb10650ea608d87da865b0cb429886aa865b0494300825510ea1ed426086b082c70f2426f40238bbe1aa4011815102c6059c0b2860d0d5e0cb414f878f0d721e2c35b84f50d6a12d4355838507521e541f18802896b14c4341878509be12fc35b4323896e0c8c25a432d8046177c354815d0fc60b22011c87910ae008a031c1f70519008e16786a90bbe1fb43c287e30596052409a802300c60ca419688d50d6e12ec3f486b08fdb1e1409987ed02920b2a3f6c5df0d521f8c167404382b6010c07a41f5855a07d414447858f0a1a0c3f6825490af09241674785897e1e12403c6b5098e1ae2401c4c90d591fe612282ce8fdb1fb4067878b0d6e12f435547ed8fda1e163c286b68fdb12fc34147e9882a10ec35a47d786be10523e2c449051101660b2805902711e361de84de8f17137c3c2c4dd11760ef4231883288df118c26e446188de11844334769832a06942df446588ee1194433448b873220421d1c11b07450876237821c823b002c08e448389060c1c245474589ee1bf214dc43105350eae1c383aa8e770e0447d42eb8f8a0baa390c27b0f191bbe19988a6836f00c40db43e986660fa2367c3330ddd02160ac80848ce7109c401460386f222aa0f8c46903e102b607680ac8be3179c36744ed80e213b2060c0c110b5179e23588648bcb119c431456d90ae217a209c6730be1086638c85e683e3065c0f841ad8e420024489408b898e) (ReplayFast.packedGroup 6 0xd8c45483a502521362136c26d0cda0a7441f426d84aa09b4129491587c60dc2489c1ff0951199e1dc8666891f123c20e490f840a1f12483c22303b523f60558926851307dc14448fb8916217e263809e8e2b217c26f4197832e23ec36f84df09ba0d6c20784d4832f1c540cb48fb8e2a1b6c474c4c30d0d2396182831109091c5638a80c90dbe238632886110233132c26481190d451c5605f871491bf0f041b048d58ece1f86248842f0ee1078e01081e281c3038408547d7828a03a2365c3b910990ce63eb833909b91a9606d89168be30674142434992520d221ddc46f069104de1dd8860826704dc04481328bcf179c2f884630cf5179606d87208373198c3f0864282ff179435284630e8d05ce0bf81b902e507a60f48280882f1b2c20b48d3831a09420e0c26704d2070c0e080d68ef70dfc3bd48cd81b61cda463c78110c6094a45ec0db06fe22f2460c015032a19ea45ec07b050d22ee224828c9173119c2e748b18c7a248c317454581521512456c4d511570d6420a473181a202fc2db46178f02185a20cc25706ba1062357c0d1017e170a019c73112461aba016c033005a0bda16ac5c10eca0b5415e47698ed219fa453c78101a216fa014c02911c11ee606880bf0029115e05c87b8889f12443b3859b0b4a171c25284a9108e113c22b834707d122961cc809e912b220c414488f88e6136a445c0d1017e16e23f0c6010c2d0c963318623064a1a6a222c451088900be01787e08fb313d43ec4465878211923f9c0c5016e16fa0efc43f03421fcc0ef441388f2104a10ec3070439222649186b091070e6445448758092074a436c25304aa18043da80270029219e25b84b908c60bba0f1c1e3114909be0d0843f10ce09bc12b4867834210fc2f14865809a043a431c1a5032a16da0ccc1990356005242dc3790c6120c61bc82ed06de2254211468f8d1e198a416c629033e16723f2c1a10fc9184e309819b0322067c2b546138c9206940ca857280bf19f4321805f0c251fb61e887ec81e70dbc41880f2904b067c0c880148fdb11e427047df88d607cc10747d787a21fd204fc09f0dc51eb606283298356096a096c7a70b85027e194809f104a1b5c36f8397102204b23cac0c90d091c363ca863c8d0b095c0d086848d9b1acc2ee86ac86531b5404f884f0f561e9c19485ac864b1eac130c6bd04a906c6386825a813f1b643eb86e1105a1b7c32887ed0fbe1a1c0d880c90dc213d41b28363064a1eb435181bf0cae132412b81990dae16b41f1837d08620bb404f85cb0fb209843f38370884314ac21045cb90b6172a04fc3e3019206fc36683d90742027c06a88ad06e11f7e3eb84bf0dc11f5e41686df0fda1f5c34380c906ca1f7c414c7db04ad1f7e44582568faf20b436f88250dae218c26186db10521b743ef843b0fae2102431c7ed105a218c26186da90c70d8c42fc3b9079623fc31b485d8aaa216e2a086a986fa18c2275c3e306fa1aa216ac2d509d5215e1dc881b8512206c1464851897e1d52427c4c50d0d1f3624887cc907f1b34319482d8dbe1fb441686d50dba135421d88b2905b132436b8829893e04b2412c4c90dbd206e0a48120901b031442746539176137c26e83bd08c6194a404c2590ffb06640d585b688cb0ee423247f7837e091a3f6c6d906ea1eb435186510dbe0e4436b81bf05da10c436987e7912a1082136c1a5016e06542d64031898a1b52017c02f006209b23f2c1ab033215ca3f1c7070e551f6e47c802b06c91f363b3841e85d7110417581e08f73031c2db47ad89961b7a3cdc24706fa0bb444747958bba19023c7c6770bba19ea3c1c3e30f291dfe03e863a8edf1774394471d92221a6238cc191033e170a38ac191033e16b2388c191033e174a386c191033e168a385c3550fa51c1e26087488e031cdc1cb87228247048c0a481308da70f8c1b546bd816e03142db46a989ee2302347c191033e16da342c257033e23e230bc7ab04aa185c12946678796122600480130911195e17287e48c2f009c2db41a985ca06a420d45e982d2057c03f447788ee190a2b4c1a3032616da259c19d0f99122600885b881cf042408780e7009a01fa23ec0090022004c2c6438387060df439140bd817a241a23bc3bd07a20862142c4670835083614281e5041911961e58352835b0f2c1dc81ac8747002400880130b450d4e00880090026170a1a4c1c909bd0cf6260873c8673137c23583bd0b9d0cde1e0817a8423103426d400f801e084202fc00f00bd0c2e00787ac8613003c45c4301801e21b2175c00f0fcd0b9e0078700858b003c41f4009801e0022008c00f00210ace00787f68027003c00942ad801e0aca109c00f0f1d082e00787e2840b003c3dc407f801e01fa091c13102720e8409141dd91fa1522014c36100520d8a0e4c3b9079608620bdc36106c61f1c4414095811e02540f04025804a1ff417341638e56190c1e7875480fb0f3c1dc83cb0bd1003e007871880f70f8c444400f8da6003c109833c801f003c35e83370116082c24f830b060201ec4098485087e132c26a84c90d52200438582a50d1e01f430b81dd098a154438385c707260d2203ec33709921c2c21f808b04161f0c2ee870c80f7003c04584e500fa01ec04ec4cb058d003e109871d0116082c03d830b09ba137c232868f001e02742a985510a56)) (q (ReplayFast.packedGroup 6 0x1a6212cc007000a1ee412c8199034a120a182c4bf0ea10b963a7813b0c4104de224813703f3137c1e583b910c104de22481f905ca0cac09b42e5819a11241b382e5064e12020fcc7510892001c002830f090e07e4182807904420faa187c20704a60c4a0e7c4bb0e8d000e00181ce8487000c12140ff800603fa11fc003047d08ee001823a861b000c1f2430b8006243a084c0030211060e00181828053000c01442eb80060baa181c0030bd1039e00180e6801f000c007430180060c2a173c00306010b1600182e68567000c16242ad80060aca109c0030619082e001830e840b000c181413f80060ab208ac003042501fe001820a80ef000c1024075800601fa01cc08b0e9d00de1498114806b0a6423040238d4618bc01186b2801b0f9c09f83f8801702a440f4003801a000c00580350b8600dc01c845f066e15fa037c4c900ed00de006800b000601d400a806f0bfa00dc2dc86c108761e442c684c30b550cde2cb80778bba168a03ac00d0016000c2cb85a3006a177c2e1406f801a000c005806f00ee01d435d85fd066e163426485a30bfa0034001800b006a170c04585dd002a225c25e85be866f01bc03b807509821aea01bc003001a002c21b40358bfa0034001800b006a0e3c1cc85a30b7200dc2d68572806f17f4006800b000600d4037807700ea0e4c35d84ff098a16aa01ac0350bfa0034001800b09aa10fc2c68545066e12ec2df4035801a002c00185fd006e00d447b87bd0b7210de2b984371246165c2d145f58886135201cc0390bf1177e00680030016177422f857e8b5b248c21b4597899217f227fc5fd069613fa2a2c00d0016000c2e985fd09aa10fc27fc4c10be9117e26385fc80730034001800b0b5a17f42208039006a1e720adc15b07f910de2ef84cb0bf9108624783e8882312fc34d440d8c4219844018734829b053400e424383060b2c121820485df089c17741c58326071207fc5e901fe1eca11fc2cf059608fc102436189ee022a184c4d509b610341b0423b87ca0594184820504750f9616582cf049208121c5c38d06c50e0e1c480490a890d961cb80c900410abe22c84aa8057095c1b2802b082223e204dc25504a60abc04d88bb04690d5e0aa8126863701c40468838847708ec16442dd82be0b2a0e7c2cf05960ad41854183859e0b240b48204822b0a0c1408113022a0d5a09dc2dd07160ba409d872708761f0c263808b09921c9410e872307c6105c2e5846d0fb21cb209dc6590276131c39784c909961c8c35582ed0fee167c2a082cf02da1c941c186d28277092411d86bb02be04ec03a82410cea08a432c84c70e5e0b9c16586ab040a052c35f8183003b00744674183837e062421b85eb0dd21c141ba839907221c9439183e507c60bb43fb80f70636060c2d0859f01ba125c29a853f039e1e1427f435f89921c8a18fc169059d0ba61cb84c90996135421d802101920ba434184c30d610ba61cb84c90116135421d84cb00420ba41b08425063e130c349864b05da1fdc2cf854106be12ec34e435f87821a541be86d2863f197c3998697037e0b8c17684210aa50ba606382e906be1f1c18f879f08be122e473874a88bf117c261869c88bf130c34a86930c961fdc3be87d8804323e41b2800500410e2e39484c70ea60e5c330838b09aa132426587350d66110c3c8869905c60f9439f8761081a237a1f2c3e310b90e2e1cb875109aa110c1c583650822095c189438b81920c4e25f869885bb0b7439482450882122c46d83128637214c277431385920b3c2f4822711d90b761cb84d510220b5621f87950e8e0b4e261869884df02fc342426d8626004c004801105a60d820e6c45f04060c6c20541bb83660db20d5c4910b2e1292084c2a505a902b60c281cc813f14bc0914045808a056c07a40318992027c30884cb0061027e36e88fb021100c636b809f0d0e1a8c056803101b6027c34386dd0212110426a83750726131c36c86e307c60bb41b885810a0e12fc37087890c66065e0548926813f027c12a41098ca21b7408484d508761b6c07088e882830f9408983710ee60502084c4d30ca2042434380e189961a8c070861112461a2a057c0af05b905ae06d88fd0a2a04a63b2826a824710c443a410989aa042426388a48213184426a8109124620ea084c6d7071600c204fc1090246131c265809f015a1842091c6dd02521b6c21d816b09aa065c36d835d024505ae084885f021204a436d86dd087621f2094c4cb02121b6405086a309861a1c07086110712132436b84c101b61b540678633124e14540d981bb0115042609486db02120384474410982121b5409488b282131b741c9810882531b7409486d5072622a2094c1290696213a094c4c90dae194442780e10996184449186a28247224436e410b828e048a056c0ad10e61942084c81111c1038608486d501920e5c42f80e1112a1b72070c10b01c21b6a085c10b0dc2042436a88990cda116409440e182161b84229812880430084070410b82121b5406484c70f0e027a084c85f11660d5426586a309921b5c26386e30732220c36e849104de10b432881bf1062035408480b7018a1ed42d6410984ae042408581ab02d60142094c1290b761d9c25e84bb0daa1b6c04584cb01920e5c35187a1115219443f086dc825309b425e84bb0daa1b6c26380c9072e) (ReplayFast.packedGroup 6 0xb2414f813b04cf186426586ab0493248c1af423b837e09f437c879304cd024e04986bf00f610ec39384410cb21094263872f093e08a4120807f0cea062411d82cb058a0a7c355813b05f6186211dc22902be186426582fb0d55024e03d84410cb210ec348825304760c3412a817d004e0284049824100fe1d8c0af80d281270544164818311b201dc30c86ab02de09f4464851b0df101ee1a6837100f61afc03b830d0492024c25b407b8992127c1b8829f02760d3426a807b0cb2091425b87f9073a0faa1b8c3ab0d7e01ec1b5865880f7132439184cb0d56127c263872f054a04ec30c80db09aa0dd41bb827d00f60ea21a6c4c90e46132c35584c70e5e127c1a6836b0cb20eac35f82a502760dc21d5c30d059213b403f4377861e0dc6491861886d70914164434d891a1a44264872309961aac26a84c70e5e127c14f82ef0276111c30c80db12461964122822509720d2c1ce82ed0e4e0d342148077083a1afc2d0855705790886110807486cf0ed41e2863686cb023c0194035815200d21a9c08703b50cf62b082fe866f0efc1d98832866b09f4438433389ee0eaa169c4c90f1d004e00982d2806f004c01b41c1802607020dbc013036d0cc6009886e865f004c287431b802615ba036c01300d90bfe00982fe8627004c28840d78026035a017c013005d0bf60b7813e85f70a940df827d0bdd0be63c986f885ab1ae413584fb0c1d084603c85d4806b09fc01a406b83421e8a034c493045a12a2009c0130e2d019e0b080748027132438484cb0d4e004c3828333066a0cc41bc885b00ce15f432a852b086206fc211406784221a34009870506960c4a009c71704221a3400982fd05f60be4035806900ce0ccc19a833101161324384837d0d421b0c19e843107cd008606483971051004e009871b05aa1c3c38b839306360084212871308a6004c38d832f01150086108868d0996204432a83370192132401043378d4e185426489230e110c6e26a871685ab0c6c38982d50e2d0c6e38b839311521c5a16ac2d5066a0cc41c984cb0f321a9c32a81bf0846166c2e3831b10aa0eb218dc01307ca1c6a16ac2d508661c3a16ac42f0e2e19541c9879880271c5c26482d50e261c5c009870905b7177404542d5912e1c5c009870906fa132c353870900260b6c16a859f0a820c6c382871704221a34199833106e2036c1b2861486370ccc198837706d50b6e16d842d0e250b6e44b84290e1d004e38b8709066e1b44108868d05b618541cc87a702da132c26a8033059e0b2c18d821b0962094c26e801303b211ac12542db84221a3417e82fb05f201ac034806706ce0dd41c9870506a60b6c1f3c655069621a21b3c2110d1a135412984dd09be103c1e0870f09821c1219bc3670da2137c1da83e7066e0fba009c4df0fd20ed400942d385260b4a1ffc4f3089d06ae27981aa8283054c0a0438384fe0e0a0cbc27b032d01161c4804487e309ec143439b87e20e6a0b8c3f102e10f661f883d887ab0fc41ea43d387e20f4a1cfc3f1073d0e761f8839c869f0fc41a7421f87e2087a1f6c3f107d90f5e1f883d68067101401943fd880600ca1fcc407006505be0b7803282c3058401943b7876e00ca1dac3b500650ece1d9803282db05b401943eb880200ca1a6c34d00650f9e1ff8032877f0efc01943c7878e00ca1e2c3c500650f261e48032872b0e5401943c1878200ca1ccc39900650e3e1c7803287270e4c019416782ce00ca009c013002200242af432f86660cd419784f311010f9627983ad898e1c7a1b3c4c70e2d0c4e16d870e861f1f0c0194211897e1c5c18982110c2a0e0418742118e2e0d9c3e1836706260dd438b871b04221c141bc830e84230f0446f821102f50d9e189871700660df418743138626131438242db866a0cc4197842905b6221219ec42905a90c4e38b808b0e360c4c449803309ee0cf4389435386660cc41978049086215ea19ec4c3112e1c3a189c71b06260cae449803286271c6c26f8717074a022c1998335065e1e5a187c4c90e110b5619883350839071e19f83ad07f904b61c0889e81fb0c0c0e380fd0f6500ce096869500661d020a1c16910c904b625f812c806700cc30e8791028503160628254806700cc0a1c725097a04b2019c12d006612ec39e403389921ed435787a10cba132c019412d85aa04b439e81430d2a1e44260872485ab0c4c18781430d2a1d043a1861d0656132c26a84c904a613743f4840f0066197440887ab0eb60b54477432b865621ec3a04337829e0b2a195c31302861a54194c35b04a90c4e26f8742861f1d0c26f8743079e0f441de872506a61374233833c8613057c03f412d82861a543d387b50b860ca40a18695018a04b216ac7810b861c6411c42d383d200da056c2310159050e0a184c50e49098e13184228287050c3a14259872e0c220a1c14308ca137a0a1c4c311fe1cf201ac1850462151c01a413786aa04dc1cb862109921cd406d8842826f1ca4264873509961acc06d862105aa1b02090c0c50f4e005202cc6c7019a1d4402c831304a61e040cc88c103f6120a066c6c703f20c44224812102fe0334169412188920c443a88313019b1e04298881a80b304dc14686dd061e0c44002825900b204840a1814905961b7202cc3cf019a0162185c4c90e9d016602c830a861f07e412cc259060a)))) (q (q (q (ReplayFast.packedGroup 6 0x132c2638681084a19ac33785d7022305b4083c49109e60bb421188a1053e0a9c166822907fd03ee360867c80d719f4375867d00d610fc33c844105a603ec07fc4c10ce903ee1cc8679097619fc05ec3c102f501ae33e80bd00d6131c34084d509920e5c074c78f0cea0154260867880d719fc25d80e900d6094a074c67f097e19a205ec30f0cf90156236843b043a105a01bc05500a600da033c6630f021eac34780fa800703fc36f80670005021e176887e80cf09cc164405b817a019c1664003820e000c3e9404f833a0d4c4844003820e198c36f80ff0006188c08f875500b6021c13b84d1059a05143eb8075106a001431c804f03b603a41e081d111ea0c9c1e640e9828a05c4074840f0ef1021e311805b0eaa02f40388277010e03a6268839f106a03a400288f8810f02f4043874f09a2133c16e8736817b05bc166405b8eaa061c1dd805a810f10f423680950971016e34d82ab0bc20adc3ab813f053e1d541aa874f049603bc08985cd0a961574043867d026a0a44321816302ca016c09c8133017a04440c7820c826b0a0414181e5022204cc32180a904a2130c0be874908f6083a099c3cf02ca23ca043c2ab0bc204fc040829f06aa17ec37d828f09860a0c3a481110346190c0b18165026a04cc04381c50179068e14780a911a6004a0c9c2ed09221c0c277411f820e104208bc4b70972111c1774113853e0adc37e8756820f198c08386170e55041e331825303421c1a080c3dd006503fe33186df048a1d3c2688737099e1d5c2ee818681f71cc412b40038cc6000c36f401188f2119c00840e5822e044c18d40e3876a004200fc16d072a043a001c4d10006072c08380e3003e1a3c34d856909861d2200fc107003e040407f80e50602038c00183991056047c07d81a30326005416f85a281f7041c072801f01fe040408f830110560e641cb80fb01f213040f4411f86020bac13882cc81f7007c38084c10e65007e265801e81f31d342ee8746803f007c08f83030f62041c07c816d01c6000c0e587370d1e1a6c2678757098a1774395874f087a1f6a00fc10701c6000c00f80fb099616dc0c9874911f2130439541d78416084c10283d904d9047e08382750519041e3d9830303ae04342658107072a1cac00184c10e9206843e941078996000c3d9830303ae041c26787570e6e0e6c2ee835b08ae030c05c874f03261edc3a482b5055612ec1f6811f0eaa203c44741d78006075c026813f04ed07a63b7872e81fb1c34323403783d200da001c0fd00050b7e2ee857e81fb08dc07e428d851a0b3216ec5dd0ead0a3645f830084971d3c27b8756849303741b64237846e0c0a117c4df09ba20840bf420788c61b2a100c4dd09be118c33341878006061c0b08301059107c6196862e83d713e41ed41ad925206b426f401b81161d5a00cc01b003209420e8c3c109b501ee03d81eb03a218643d387ad0ba507460e886ab03e21964124872a83e31cac1a5807a83d71ed403d41d189961caa03dc07b0e55070604081c081070f1426d407b840e01ec39586d503e21cb404181d10402094c12a8763004e131c26581eb104e0b3c10d824a840307c439686d500f6020c165825304aa1d8c01381eb89be13743f4812f090a034c18883d502d9074636a81f10e5a01ec26e822f0fd21f1424240838daa07c404186bf045e0742041c1750daa1cac39487271092020a0bac6e70e55020e041822905920a7c03d8675046605d431d842708aa17ac37484c90e4607ac2c8840b05be19cc009855d0b4107ae3b38672839b124425186fc8107124403d867502ea18ec149842708aa17ac3748083094e16942d885a70b8214ec2c98201040607340f581e700a60b72041c42700f619d422a80830b2a168420582f11135020e248807b0cea05d431d829308aa17ac374855d0a76080410181eb03ce0c640418055051a170416ec2dd09ee1b3c42342dd8bd61ba426481150e460a7c1f484ee851b124421384550b4a129427b8013053e0452117c07b0e5a137404d84de83a30b2416584ed0601061e09f816f000505d612986010e21045616482cb02c20c02012c025083501ee12682670e5605d436a807b0e52061c39784dd05ce1cb427c816102de0ab408a82c8830f13cc146417582ea1b5413381870cb2066c409823d01120b3a0c3c72b0f9608bc30c827d108905d639581870d7e074439786d502ea08f432c824d00f61ca426588710d5505d636a826705920b3c04481a702ea0a3626e872c8113085410780890443051c110426784ce1cb423f846b0b9e0ce431d84df076a0e9423a8729030e1afc39582dd051a18643e5822e85bb13dc373428d82ae132c35584c90e460a342c1877b0dcd0a362e088f10dcd099e43581f0845f20343d385d2840f024c36a418790d607c4396818709ba137c1d0828d040e094a115c16102de01d20e8c4c70e55061e39684dd0fd211ac2e740d7837e012437c812303a2061c115822f01ad024e24f809302760a7c1648093093e04ec14f818b85ba01fa049c0930316099c32c418b853e0daa049c0930cb2110426a818b0c7613241ce81670ff1062e0498659088213541ba861900f602d442284c90e4617940a887f88127186403d80930e4e062c422827f05f20b8a049c43b0996132426a86ab0e460e741bb407b80f6110432c849f0126) (ReplayFast.packedGroup 6 0x10e439441bd8f6a1e9c35e8808833b248c39c41678462061407481bf07850586260874b02bb0d2c0a7c4c5001d05260ce806a82631234096c4b70646041e256834e81eb132430d40c188b20abc2de84d880bb0174083807b103a03d41eb84cb02c20ab4164829f04a621ac0be819b018212f431240c1821608ec060410b8982197a07ac7cb02ce1804097825b034a03d2083c53100ba041c164829f0f021e443e581fb04aa0344445810b0416132c0b7833704421eec0be823b0c25041e3c087cb055a05840ae812c80bb21e417382b3059e08fc16587ef055a053c0a4805d020e04c41df839306a200ca098c7810f9604b612a810b81a20d6c0eb4107819e041a07ac20504260f4a02ec2b300ba01ec167823d05960a7c1738879099203d4060410784b6082409840f581ea12f43a840f5897a17fc37f86650e721d6413e80db025a21da060c4bd0d6d017616582cf047a08fc17387ef049603041eb80f500ba1832060c2ad0f961804060810b0412096a02ec2cb059e0ab411e823f05ce1fbc12587cb01ea041c1db83c70c020304085848900ba082a083c23f05ce092c3f782cf047a03d431288790c42189c27985e10c0e1814438807b059e08f411f82e70fde092c09283d701ea12f4312827d0d6d03d61cc801c81ab003c34d4095854a0a02007c2a7001e182c06a8699012a11040de400f801e1a5c138839704ad02560078697012a182c3608256812b035434c84cb0d06003c34b809509921a4c491864b04e6204204ac2a701aa1a64263869f0d0e132c341800f0d2e10a41f1892301b61cec325879b091a09140da84b7064602541a7400f81aa1a64263869f0d0e10ec2658683020e097c1ba8259048a132434982ed04da182c11280db122a16042838557057a1784007862d02ae03d401d81e1036a09aa136c4c701aa1a6421d826c84b3131c06a869908760964305826d8d820154148869084bf03544548698820f035434c843b09aa035434c84cb0d060e641c783930c161a4c34889230c96089414140d5856a0354136869681ab035430582b504be1a441c984cb0d061e64083425f81aa182c21684c70d3e124413a869d09e6132434984cb0d06180c06d87731062171c274825f055506f632589230aed04b602482ed070e10b4248890106de20c42b1857d037a04b417a852b062e0d1c2104275856a0a3212cc4cb0d06041e3258923054d035621684c70d3e124434382b50d12176c13a839902da132426a84cb0d2610fc34182ed0c9606fc07481070b3e1a742a082590d2220c442d80d507ba04341b2801c84b30f0412c42b5898e1a7c2648910836f06dc13542ab85060a9e264869285070a0c1468291897a1a72146c4dd09be0ed441b87d08507131c34f83e3097a127434e85810366137c2838583074a23f4275862d0ca61a62120c24100d509de1e5881484eb0e64138426d84da09ce1c9825684db102433886970866127c34384cb0d0609c430584c909221a4c136838101b619cc34e890d0b36114c27985a50b8e1db4252829f058109c62658270829b01c40af814c84e31a0c139808b0d0e1354473869d04e20a942f084dd095e060a139c27301161a1c264871d048509ce14f88e70d3a19c4138c6970d0e1324136849f098204ea136c6970e3a02f412bc4c10d2103fe2ab80fe84970b2c16788270296086c03a424382da0b2a106c1cb0f56083211bc4c90c7908363c0882d0472167203ec4df125201f20f4c2d1067a0b820edc4fd01be0c4a0eac3e109cd07461198522831f1e240c741c589861c9a0c7c07b0d22130c39384df0fda13741de88b882cb22d431141458b52075207cc0f90e6504ce00186b4823f08dc12141138792137a07dc2cb0592058403f40e9885e208a035c11f0cf603ec33f80e900d603b433e81330cee044c32484cb044a19b4335808b09ea1ddc45e81398bc204d614f83aa8267132433e411f893e03a408f867c81ff06fc13540fb81f619e40998669026a19243d5825501fe1e04068856a826b072c09a81330cd219f407d80e90272127c2fa84dd09be1fa4242831106520f5209cc0fb0cf2137426f85e7077203fa09ac0fb0cf213043c48674826703ec261867881f719f4074806b027218ac0ab80fb087e022c26a883d09920dd440086770cd2036c0548721053e0a942f084df09ba208409a40fb8cfa04e431580e900d61924099866b04fa137c26e81bf026a0ee433a816b01f504e626e84df077a04d2074c1390cf203fc074832b0cfd04e6074867f027204d409fc3b509bd04e607484dd0cfd04d6233841281d319f407484d50226192421f84bb0cf1044e33e806b0996132433589230ced03a633e838f0cee044c0748648822719f408983930cea0d2c2628668822719e433e839301fd03ee264867681d301ac09989230cd501ae33e808b00d619f408980fb09ca13240744133899619f2035c11300d603ec33a84dd098215b2035c67d0dd6182433e839901f619d403586490cda05b426584c909aa19ac33b8425092206fc17688310846040606a859f003a04342a0808f0202216a08fc4c90f1e022a089c67f01f612f433a40fb8c1219f407d81130cf610ec33c8021098619a2089c1130cfe19f426384c90d020cac24f878e8227127c30480fb0cfa132c335806b0c9219b426384c90d0206fc3c784c90cee)) (q (ReplayFast.packedGroup 6 0x1ac4399820901b6180c17680ab0b0203cc283803b01e2078446b815104460b32000c49f0062008404581310002082401f80450c3e0e14052863f02ae02ac07f865f044a132c26486b104421cca07fc131000200fc022849f0062029431f80210c3e082404584dd036e04140cc84cb0d6209f4378854d0f9d02963c6817f09b901162638054807f127c01880010412022c0108625070a132c26486b70e72036c1f1816106da19942c0827d01fd000624f80310262022c01084c70992060c312874b0bfe1bfc39c843b09960dfc35b821d01b6040c1768665122a08941a58245020e160400781170a0e155c1348151008a03c4135832f007e02940004183899204c401081f90306080426a84cb0876066a100c4df026207e40c1849f099200841dc835902fe0802082c1850209080626584d3082a066a0c1c65f033a210423688ac8263060c2608131093e00c404981f904020f2c26f420189be081c26e41f9893e00c401084c708820914265878904ee041c08b825710cd04c624f8031099207e40c1808b0cca1ce4220824509960f8c35b842902621cea0fcc183004218943038811099207e41aa839c83f300840fc41838042060c31284c103f3080430c41ad8996040a0c1c4c90996127c01880210206130404987e909ba137c23183b9096a248c1d1410582ae0a641c14021893e00c4010843b098e127c36082090996135402a83990116087408281830cca1adc15a86f48307008421d86c1093e12f41044105848a041c08b84b70606041415f4021898e127c010825d030611040188811048a06b41cc826d0606091446b8117009a0d3c18382ef064506b60c1881107320914220802104ba06b41668105057e04b20d6c18310220e64122844100420974113812c830706b401081f905d2022c14f82a5030617820fcc021035a13240fc84c7093e0824148874d0cbe1ccc15ac431037e0f8c17687e710b50666007802909ae17840cc82b389be026c26e4291893e06ec0d641f9893e00c41cc816d09aa07e41674273800a014404c41f982da01fc258814d006506ee2608208835b127c018418385960c240c1402189961ac426086ab0042130c00741a5836618c20cec43b0882197a0cdc2b50e65045e08b82cc816f0054330409189be1fa447f83b50c6d00a60488029055d024604881a304aa094c10781a50c3e02dc2c64091805201ec26084cb0992094c10786b10122069c0cd865e832b15c428c88c88053131c0ca81ad0f220d5401482a703461e04264829103f213dc0ce83a5079e0ee41e5877f0cce00241d1815707c60dfc3bd8583099616d406d81ba833b137c0cac253034e06940ca87810ed212ec2c6413782ae1dec28c892682071adc0ce862480bb22c43024029826e09cc129819b0206068c20485f50522017401482ae84e70e4c157810280530e4c0144137820604dc3af4103856609542648103041e1ccc32f827309960ad6444861e84e70e640b682730be90ace10786da845712f43324103833604540ef82cf0456040c48342af898201ea09bc4df054e0d9a035c06b0c8221b409b406b826e1d3c0908621002a198426584c90d661cd413e81bf02d5017602e806a809f013c03541fb83f62392156c90900d501f603e806a85571fd403541a9835201aa133c26700d506b60d6806a81130224035421183f6084204dc1fb01350a9e494806a852f07ec3b142918f5201aa146c34900d50a0e2f8806a84df231c035424790c601aa11ec7df00d508d63ff806a842b07ec11a411d83f60472107c86b00d501960fd806483e707cc03541ef83f612120f2c1ef00d5077e11e806a835f07ec0d741cf841e01aa0e0c21500d506de23a806a836b11ec0354195832a01aa0d2c1a500d5066e0cd806a82f705ec3a8419784fa145a0bdc4bd0e5104ee09087468087010c0db40f7853e070403b40158e9e1b7407b8699002a0d2c3a340158982005209bc4c10e8d03de2628015802a08240bd869900b2137418240159086005404540b5866205041894015802a19041048137054a0b9409d80b5052e12fc34c819701ee06d40ef81ce832f0a9426487350a9e154c2a885590a56171c04a87d903ca0e4c13787990d0a20943a382470fba1ee205ac25d09921cd43a8817b0d3223441f8854d016905ee3d587810f72209412d40b5832e0f041c980b502f5005610480150d3212fc3c4875084f70e6401983fd06420d4200ac6010f5623ac00a42758eb601aa0afc7a500d5047e264873481cf01e40af80e6821f047c0c14099821a0264087427390f201aa138c07b0d2106660cc86c484bf113423d825f094909b618182cc84bf08c4035425988aa12aa12bc07300f205c2117c4df045e187c1e084c10c3108be26f88ff045d08fe0458622845f0ed41e28488834f069c03541a38f9601aa0aac47100d502d612b806b01da10fc262818f09aa022c2648375054a08bc31d8723016a1ba42f583f10bca153c0aa875d0ab2068a117c393045e1c3423688ab108108be1c982a506ea02a40ab822f04b20ee41e58359047e105212cc4db1082113439a84f7068610b40e64257887e12ca125c74b087e199211fc157015208bc1d1846709861cca117c27b04430f8c06d864e84270bdc45b82f2833308bc3a541218f4e1ed40cc812104b508260498728840b0ed41e2821883af) (ReplayFast.packedGroup 6 0x77c0274111900a022a087c43504b1043613e86f8821700542064103805209ba057c387015d017e014805e820300a412340fb800211ca067c029019d03e610486d4803b131c00e40f388ce112a078c5fb000217da075c62300021882072c6fb00021bda071c3cb05550346267801a816302a405880f0806f00dc1ab8012819f068c13040a7858a0bf407d40a38a620172021c3b109ea0f8c1bf827d01b604dc45e876b014e028c15485830b1e1d942838042819b0a542f040c9877a017205fc0bf01a2168a04ec4bb0ea9024639180db0d55023e09f846f000208641e2881480e70a0446281e701c90146067805c8057198c045802b0cb2014403985e109ca0074303802b0cb2000405b808f0cca094c048838509ee02743f284df0c020e94265805d099219340ab865b054a1e0a04ec253013a00a2048c029012202760d78099804e0952048c7e509be23fc3f480e2811f00ac25e865880e700ac32c802904aa094c01380730ae606bc008822a80e700ac32c80518f6a042a015c02b0f020954298825301a215cc0bb80510cca215c26f405180a212ec32f402b8f2200ac114865100a2197c16482cf04aa033c03984bb0cc901ce0a3807302e20caa039c073011b131c04e402b898e00aa028c7810f6a1f9411c85728057006c00080b700a21994014802b0992196c216807985da06aa028c01b0992000405b8051065500ae00080b7089a116426e8664803f044c02e401d803a130400f401d803e000400d801d07220e64015813b00f212f40194079803a0e64000839101f2007401587a70732006c000813b09ee0e441ba834b0f6a137c248842d09ba01441d2825f0b5e162c1a183f507c61eb42d1407189961b32015c00f098a007a00ec01f097a007c000801b0056007426a84cb09921b3403c80f90f3201c203cc00100d6053a038c15f084a13dc2488051037e016e11886c90f9a1692028c5dd0cb50076015801d01221b6a00ec02b003e000400d816d0996132400e8015021e1e642f086b10e660a941bc819307ba09ec41387ea803b05b426a80010886057c00e805101d60264139801100e60234413805a80a301e40a5821100b500760b6801d021a0234167402b803e006c00087510dc21d2c2168491020605b426484cb09aa1e6439c86b701e6092a00fc071072e007c01540338bba1ce200fc0c900e20e5c02881cb00660004076801b019a007c08884d50996132421286cd020209e4047815f092203fa088c071072e01440e58033019a007c081c00100361d442ee86f4820309340e587470d62206424880ff054e137c3f483b908f903fe0df80ad0a5a1d9c3b840cd8dc21c5436d40c980a201c42048397039602e600085f4811f000436e82e50ea20a9406684dc80e300cc00d872d00a200040eb84c90e4609c439481cb0bba0bb418784cb08861aac0af827902cd014600d8001016e014432c84c90e4617741cc80fe80a3000405b8033003601443708715100a0e5c05e40518066014403884c9011e196c1cb8001016e006c2ee801e811f0e5c26480010f3202f426180f880e31b04261824a80a30e5c015403380360004019839707220e6439485dd0e0100ce25f802a803f132426584d502da00042218657003e02e4019810d01d601c40a6827a80670144038808f07f200cc1d983ee803f05b400f836300a20ecc038808f07de00ca015c4d5001e09c4064802a81ff09c43cc81c48187030c02e40fd853203c60c7805c812708c422c8092814b0df41b94093887207aa02ec05d0c8500ee01d80fa80bb000426380a501e2191402e832b0c75017626386470c66132431e80010c8212440498629085e01741cc816d099618bc079c1bf05da20c408080e881e308dc00084c70c8e01741b480fd012618a4265862f037e18cc0008641085e18d42e8811080bb024c31484cb09920172049c0930c7e130c260800f041a18ea049c0010126131c00380a5899203f2003c43f09961e641c9880b0bc6001c0f140938342003c21f84c70c8e13540498393098a18ea049c00109921c32008c4dd023a0042044c491085e129446a85a480ab00041dd403f817e08d2010c1030cc90006264802100aa20bc045802100aa186c000803f09ea0f8c24f80310b961f64478813880ab000425d805480ef0b3c04482c880ab132c0458001007e13d41c4849f0062008402a819d09aa13241ce80930a6201dc0ab83b1014a0d2c122812d0e6612341f182ed0ff502961c4864d0cb60bb406d877b0a022452049c045000101de1c4863d0c5e18a417680db048a04b448a848d0ee901562648001007e00840cd843b09aa0e7402a83b100ba14c40224055807e008424f8031087613541ce808b000212fc007853100ba055c03b841904fa05f40ab805500ef13d41c486ad07c61dec0d2858280ab06fc37c852d0eca1fc409a82d4808b12fc007403f893e00c4010803f012613241c984cb09aa10ec022819b0339011625d8000807f12f4000403b80ee05bc1864001804200fc40880010cca13240d64001893e00c401f803b0812000405e81ba807f000424f803107260824260803b8002127c0188021098e00ec21d84cb099213541c9820900aa040c0ae86648077127c00080210e96029431f803b099613240cd403b893e00c4010861f0cbe06741128811048a132c26483750726))) (q (q (ReplayFast.packedGroup 6 0x1704283841f09d2099400540f78bba1cdc27b84df03be04bc1d281c90ae208f409b85830bc20d6408440cb9226228a05fc165030e052427b86fb0c46035439586b5085a0d0c03e814501fa02c422680af0a0a16942d887650b82152c47182510bc2063408d80f680bf031c3a781b9066a178402f80bf015e138423b81f5026a03cc0fb80ca8293031c00a40f781ee0a2a094c27d037e04a42dd40bf8622052205dc25304aa02ec05f4155827e02bc26e41498236085412940838f16020a04cc7a7016e1fcc04c40c989ba02bc06484de80bf017c03141478142018a04cc25b013216fa061c147018505160a384e280d701ac00a4139830a17b2009c841002503ce0798012800f001c009403f807e004a008c011002504de1418012825f0524009412b836a004a092c1a7002504860af8012822b06f4009403d807a084a088c1a90025043e10780128207048400941018f32004a027c04f002503ee156801281e300f40f440dd91fe004a063c897002500960128012817f1ff400940bd850a004a05cc903002502de3da8012815f232c00940a38696004a04dc8010025023e20a80128113106c009407182aa004a035c43d0025019e236801280c708d4009403d8812004e044803d025e004c081405981aa00a43aa82a7040a137a01cc0dd03b500de031891f0511004e02c801300ce00dc0e5812f01720e4c157401380d6004c01c8059093e1324038406b8072004c27b8067006e0d0c08785a50ece11a2033c145025e00ac02c8067022a0e4c34280bd02b9019e01c812f00b200ac08a8013099217743d58781017e06c202cc1450fc61d5419580130072016448286b480b300e409b80d5006e004c24f816700b2062422a823109ee1f8c3c8809a80b31f8c01b80670255009e01382b3048500f603d87c0804f05b412182cf0422086c09c4013828a004c097809d011e1d3c00a801d0656009c00f8013806e12ec06380eb0146055c01b80af016e062401c812f0e9e03c4072824d013a01ac26e82710992113402c873506fe049414980b704ba09f4152816f0a9e155429b85590a3a1b9401e8012814704bc05780fb09ae028c0bd40fb849a0274035814b04e1031e057801d0e9d02be01b80af09760272057c001006e1304055c18f0e9d0146028825b0f02040201cc145007202bc0148755018e00e406884dd0052044401b817f01b602ac35a819704cd031e01c8275005502be05781710072022c14640af815e05d2055c2a708ee137a04dc09b0c4502763aa80010ea1017626b816309bd001600280c70bb100e601b803901390156222859b091d00e6068805d006e08fc0558055007208c404586b504fa06240df842b0a5a1d940458113119a09aa02ac037022204bc068805d047e02ac07d849f000201540bb807b04fa06fc0b5811c81f7137c0a382ae815704bc088802b01f6062c055808b00cd062e00080550fc503ee3f484dd01f607bc3d580cb84aa02ec065820a830f214406a40fb89ba137c06480fa80bb00dc02e809d8116027202ec031025e044401b808b00ba1e44055818680bb01740c582c8831f0154395418789be135c260816280bb04b402e81188307015c19f831c82ff00a414641778d6a00043594111822204bc195808900f505c6045875482df1acc14387348223022c0884145897600da09dc923023904de2618036825f00dc095c4c301a904960008842822b00dc15787c081b700a40678622811b0ed44264089898200da03fc22f0c4900de03f8037091501fe044807f0e9102263a480370d2e1efc1c980bc80ff00043a384c905b61cca02ec07f063d00de3a4800100521d1c01b874b08ba017432f823100021d1c04584cb09e60224358405d80ba05bc129405d806e1d2c3c084bd0e4d00de01b87ab00ba1e040b782390b190176046805d00520004055c4df09ba1fa40fd8124806f197c26f8255074a1324399801d0c3e023402e80370142132c04586b104fa04da04dc27d06860512046c6db000200a412a8253017614340b784df019204ec095812f08fa0b2c16780630422086c046405d803e1b6c264873300520cac03d801d0c3e00dc02e829f004e061c35886030ee6171c00087470dfa022a02ec0290656007408a8026806f137c36d817709921ccc0b8807b003a187c1bd80290de617cc1d2805d0156137426586b1004e036c08a829f0136180c48686c50b0214842ba82930aba00da0bbc00106c21d1a0b8c0010e8e0d84195416f833e06442c641678e9e10cc3a44161803a1d520aec7ab114d05461528072829b034435a411d82261cda057c4c501a900de0578036823304b408e807482231d5425d8748819b03343aa40e18bc20a3c06a402784a6095414b802701a500c601886de8187030c1c54031803a184401881190ca100c601886db01c21e62018c0310ebd038607086d502220e4a018c08b01c21b5401884c90dae1774195414b828e137a088c1110061038642788b3069603843284125824a0f52069c12501a50196092806480c30494030405d87920172095c12b00b9032e065805c825f04bc02e4147879e017205dc0bb00b904ee1e8805c8237046c02e413989ca0b1a09ac4e50935006e278801a8263126400d412d8576006a08ec2b90035045e158801a8227133400d4073852601ca07fc27901fd035e21880d6809f) (ReplayFast.packedGroup 6 0x41d8800709ea000c01480db0d6a055c13e81470329003600083b1000e13d400a829d01ca05dc07581bf04fa0034086812301ae07fc09484d8801b0e2413e83b1086213d429685330ece170428e858b001a003c3b840158002001c27a80030052049406d80e502ee1d3c021807104821cdc0e781c1004a000c06d827d024a00a401f81110b6e022403181e506ba02842f0851f02121452007c495092e0ec427a815710b200540e388c306350006003843100060004248800f012616943b3877103e1003e00184bd00a201ea000c003000e008c0df80eb04fa22bc05d8001023d002e13e81bf0bc2033437882a50a9e154c11d85590a0602540fe8122800f000c01580058136000e001808b000a007400140058006003c005802d0006132c001800f006e001426288dc800b0064001800f0042002c248802f0066007c01a80050106137c06e808c800b00dc001800f0042002c00c8491005e00cc00f82990162001c08084c902fa0dd41288543098a02440024037803200840058491005e0cac019c42d0006003c019827f027214b43b384cb0ee21ada019c003001e199408083930fa900be02280028043000c007812100421f52016c4bf00fd0086001800b072604042658121001e12fc00dc4c90041005e00080168033000c00084cb002f1324085400b802e17740058003001e13141af40178016000c07c814f0005002e00184cb0015004e1f181b30d51002e001800f00021324366810b092213dc0098017053217741a1842d0c361bb41c480ef015200b43ae800b0196094200bc00300021324085800f097e052c019401380060004264810b001e12fc09080328007000c20881550ea9001648687228007004c01b85fb0df603541a18187024201742f08003000a1cdc1be814d05da06142168279037e0a6c03380ad111a0104023852d02e600e2002c0130225000e0c3801301aa00dc02e812101c2018402780ab098a01742f08121085a0bb402a837d0266000c33180c906861bec2fd872b003200f4002808102b2046400b889d07ed005e21682ed00aa0f741ef801b091a02d40ac805304660d0c21682c30a7e021409380a5002e093c078845b04061ebc2534005885a0d0c1768055007a0df403680ed093e01f4039859f0b5e14e418a805708b6087c047802f05b2012c0968119060201340b48097000a0192017c45b014a159c0c140198e5601742f08121085a0bb402a837d0266032407683430df617ec034802f00ea160c2c785870366152c292853b0ace16cc44f80a505ae006403580f10466014c0ac831508b6080c093817d014202f42bc8218805f0df4176806d053e0464040807d0aaa152401780b311a501b615180be809701b418985090096227c2b181b3015e1234250801b04060f740c0824909f902be176842d04c62432047c22d0926129a039c07d0ab6167c21682ed00aa1664039407d885a0bb402a837d068614fc2a0889f014a16cc00b804b01e21424285845b066202fc036822d03ce124c0e185270b4a129a01ec2ed06fa00f203ac05d0bc2048421682ed00aa0df409980c901da0d0c37d85fb00d201d42cf8549083a123400d83dd07ee18c440b81590afa0064035852880eb1cac02e85e1024210b4176805506fa04cc33180c901da0d0c37d85fb058614fc2a0889f014a16cc00b82d701e20c5402b806b02b20fdc09383dd0142006c2bc80af04320224047813103b209b2035c04b0a160cc405f8313005e08b40f384930386144c2a9406985da0df437d803d874e0ebc1f982ff0ac200f40d28562809f061c00980d5006e018405584c500ba1784090842d05da01541be81330006198c06480ed06861bec2fd872b00d6160c2c385890366159c29e85b3113e0294034801701e2116c0e8804e80d7048421682ed00aa0df40768343093e01ac2d7806900ea02e414f812d02320c040268169000a02fc03e83f50dde0c5410f8065012d02fe06f8140817310b41a185af00d2015405a848d00360f741fa83fb074e0ebc0a9831a816b167c20e40ab8026047203ec3a7075e0c6a03ac1d10f920cea035c42d05da01541a1853f0a82227c05285b3002e03c41d783410676054c02585090a1601b4198822d03ce124c03481c3042e16c2033c2a10926221a030c03701aa004c3118187024203240588157006a000c09981650d4a047202ec11709ba137c41080ae809f012c284850b00da037c05a4037806e061a009c70b002500b621684f70aca16142d385c5005900de063874e805b12440ea8343114600b4254806908b61144119874506361b3c09e83fa802b0d140ad4013830e004c48280aa80271cac0c3805d01aa004c00a849f085a124427b86b50cc607b443880ff0bc2137c0e481f303ea04d407940158156061a009c013092213dc2fd86fb0e561ad421685dd0686013c39b80c3002a178415288e3039a17342e4845b08a2157429e8151046612a200ac01508ae137c01b81c8802b0e341c580e7028607240fa80748027005403580670026091425c8321020d013e095807d01c6077c09780fb0172073c0308179009d01760c380bf01aa188c331805d020a048205fc165030e02fc06a85fb0df6188c39586b5071202a40ab8149092213dc1a1842d01ee03f40058505095201a422d8451046607fc36781dd04a1002e2d285b10ece)) (q (ReplayFast.packedGroup 4 0x406880010996003400084cb000a1d54063874f000e242a002c0030176188c0ab84f507620014003c4d10001001639b877b0026160a000c001003a0034000c001100e00040458003000a00ac000813b0c450006000800702c2001c00481cb0006033c005849f022a031401387a7016e01ba004c0ed0006093401580a30649001e00584910002000c00386b503e2183435b8029085a028c26f80dd0fd2193425a8833046201ec199813e800f002c0008003049a001c0e581bf001e01fc02c827d0462048c29687650de2178400a801f01060cac09f801104aa037400480d2802b006c3aa400f885e06fc248800309ee003c00a805b0051005600184f7037e1244311805f04fa0364395817f0462027c364400f885e06fc3aa8625005209f4024823103a614bc364400b8002002c0018099018e040a005c001013a031c185810a8003000c0058007000210bc001800f0d6a00a42648459046201e4356400f800e000421784f30922000c007817d024a116411884a50b4a16c43b3853501d2043417680f50c45003e12980028003000c000800b803a0452000c0070002135c0bb80eb001e005c3a7803b0015003e00180290e9e000c0388125048201da000c001003a003608a80028003001c21884f500020ec40068343001e0a74060400f801a) (ReplayFast.packedGroup 1 0xc400280010006132c0aa40038006212c00040038002034400084cb000e000412e81330862000c087874f08b208c404381aa800f00140538000800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h36 h51 h58 h60 h92 h94 h100 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1098,Z2479,Z3936⟩,⟨Z334,(R (R Z1469 u25 25) u61 61),Z2800,Z4016⟩,⟨Z581,(R u101 Z1889 101),Z3333,Z4100⟩,⟨Z869,(R u36 Z2232 36),Z3724,Z869⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1169 71),(R (R u51 (R Z2618 u49 49) 51) u59 59),Z3956⟩,⟨Z440,Z1564,Z2868,Z4034⟩,⟨(R Z647 u69 69),(R u101 Z1933 101),Z3451,Z4131⟩,⟨Z905,(R u101 Z2311 101),Z3792,Z905⟩⟩,⟨⟨(R u36 Z157 36),Z1223,Z2691,Z3976⟩,⟨Z478,Z1594,(R u58 (R u57 Z2954 57) 58),Z4057⟩,⟨Z728,Z2025,Z3543,(R Z4150 u60 60)⟩,⟨(R u51 Z932 51),Z2367,Z3880,(R u51 Z932 51)⟩⟩,⟨⟨(R Z295 u69 69),Z1347,Z2780,Z3995⟩,⟨Z520,Z1737,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4077 u32 32)⟩,⟨Z794,(R (R Z2164 u105 105) u122 122),Z3635,Z794⟩,⟨(R Z1021 u92 92),Z2385,Z3908,(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1114,Z2541,Z3941⟩,⟨(R u71 Z362 71),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2804,Z4020⟩,⟨(R Z595 u92 92),(R u101 Z1895 101),Z3351,Z4116⟩,⟨Z877,(R u36 Z2241 36),Z3761,Z877⟩⟩,⟨⟨(R u65 Z70 65),Z1182,(R u51 (R u36 Z2650 36) 51),Z3960⟩,⟨Z452,Z1572,Z2884,Z4040⟩,⟨Z683,(R u101 Z1938 101),Z3477,Z4136⟩,⟨Z909,Z2341,Z3828,Z909⟩⟩,⟨⟨(R u36 Z161 36),Z1228,(R u101 Z2736 101),Z3980⟩,⟨Z482,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u123 (R u121 Z3028 121) 123),(R Z4062 u60 60)⟩,⟨(R u71 Z745 71),Z2031,Z3569,(R Z4155 u60 60)⟩,⟨(R Z969 u115 115),Z2371,Z3884,(R Z969 u115 115)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1364 u25 25) u59 59),Z2786,Z3999⟩,⟨Z541,(R Z1761 u100 100),(R (R Z3233 u59 59) u61 61),Z4085⟩,⟨Z801,Z2170,Z3656,Z801⟩,⟨Z1028,Z2394,Z3920,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1126 u94 94),Z2583,(R Z3945 u32 32)⟩,⟨(R u71 Z368 71),Z1506,(R u51 Z2811 51),Z4025⟩,⟨Z599,(R u101 Z1901 101),Z3385,Z4121⟩,⟨Z892,Z2259,Z3775,Z892⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1195,(R u51 (R u36 Z2657 36) 51),Z3964⟩,⟨Z456,Z1583,Z2904,Z4044⟩,⟨(R Z699 u94 94),(R u37 (R u7 Z1971 7) 37),Z3512,Z4140⟩,⟨Z914,Z2345,Z3832,Z914⟩⟩,⟨⟨(R Z190 u100 100),(R Z1309 u25 25),Z2757,(R Z3984 u32 32)⟩,⟨Z486,(R u37 (R u1 Z1666 1) 37),(R u123 (R u121 Z3041 121) 123),(R Z4068 u32 32)⟩,⟨Z758,(R Z2059 u100 100),Z3575,Z4163⟩,⟨Z994,Z2375,Z3897,Z994⟩⟩,⟨⟨(R u71 Z320 71),Z1384,Z2792,Z4004⟩,⟨Z569,(R u36 Z1819 36),(R (R Z3261 u125 125) u128 128),Z4090⟩,⟨Z806,(R Z2195 u59 59),Z3665,Z806⟩,⟨Z1056,Z2435,Z3926,Z1056⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1161 71),(R (R Z2591 u113 113) u122 122),Z3951⟩,⟨(R u65 Z415 65),Z1517,Z2847,Z4030⟩,⟨Z628,(R u37 Z1909 37),Z3434,(R Z4127 u60 60)⟩,⟨Z899,Z2268,Z3786,Z899⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1215,(R u36 Z2666 36),Z3970⟩,⟨Z470,Z1588,(R Z2911 u128 128),Z4049⟩,⟨(R Z704 u94 94),(R u101 (R u71 Z1997 71) 101),Z3533,Z4145⟩,⟨(R u51 Z921 51),Z2361,Z3868,(R u51 Z921 51)⟩⟩,⟨⟨Z284,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2768,Z3990⟩,⟨Z499,(R u36 Z1725 36),(R Z3182 u61 61),(R Z4072 u32 32)⟩,⟨Z773,Z2154,Z3591,Z4167⟩,⟨Z1009,Z2379,Z3902,Z1009⟩⟩,⟨⟨(R u71 Z330 71),Z1396,Z2796,Z4011⟩,⟨Z573,(R u37 Z1873 37),Z3278,Z4096⟩,⟨(R u65 Z849 65),(R u36 Z2225 36),Z3716,(R u65 Z849 65)⟩,⟨(R Z1072 u69 69),Z2458,Z3932,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1102,(R Z2484 u128 128),Z3938⟩,⟨(R u7 Z338 7),(R (R Z1470 u25 25) u61 61),Z2801,Z4017⟩,⟨Z583,(R u101 Z1890 101),Z3335,Z4102⟩,⟨Z871,(R u36 Z2234 36),Z3758,Z871⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1172 71),(R (R u51 Z2619 51) u59 59),(R Z3957 u60 60)⟩,⟨Z441,Z1565,Z2880,(R Z4035 u32 32)⟩,⟨(R Z651 u69 69),(R u101 Z1934 101),Z3456,Z4132⟩,⟨Z906,(R (R Z2325 u105 105) u125 125),Z3805,Z906⟩⟩,⟨⟨Z158,Z1225,(R (R Z2696 u100 100) u115 115),(R Z3977 u60 60)⟩,⟨Z479,Z1595,(R u58 (R u57 Z2955 57) 58),Z4058⟩,⟨(R u71 Z733 71),(R u36 Z2028 36),Z3563,Z4151⟩,⟨(R u51 Z935 51),Z2368,Z3881,(R u51 Z935 51)⟩⟩,⟨⟨(R Z296 u69 69),Z1349,Z2781,(R Z3996 u60 60)⟩,⟨Z522,Z1755,(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4078 u32 32)⟩,⟨Z796,(R (R Z2166 u105 105) u122 122),Z3652,Z796⟩,⟨(R Z1022 u92 92),Z2388,(R Z3910 u32 32),(R Z1022 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1121,(R Z2564 u49 49),Z3942⟩,⟨(R u71 Z365 71),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2805,Z4021⟩,⟨(R Z596 u92 92),(R u101 Z1896 101),Z3353,Z4117⟩,⟨Z879,Z2252,Z3762,Z879⟩⟩,⟨⟨(R u65 Z71 65),Z1183,(R u51 Z2651 51),Z3961⟩,⟨Z453,Z1580,Z2885,Z4041⟩,⟨Z685,(R u101 Z1939 101),Z3479,(R Z4137 u60 60)⟩,⟨Z910,Z2342,Z3829,Z910⟩⟩,⟨⟨Z162,Z1231,(R (R Z2748 u113 113) u125 125),Z3981⟩,⟨Z483,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u123 (R u121 Z3029 121) 123),Z4063⟩,⟨(R u71 Z748 71),Z2051,Z3570,Z4156⟩,⟨Z970,Z2372,Z3885,Z970⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1365 u25 25) u59 59),Z2788,Z4000⟩,⟨Z545,(R Z1762 u100 100),(R (R Z3234 u59 59) u61 61),Z4086⟩,⟨Z802,(R (R Z2191 u41 41) u59 59),Z3658,Z802⟩,⟨Z1032,Z2401,Z3921,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1127 u94 94),Z2586,Z3947⟩,⟨(R u71 Z369 71),Z1508,(R u51 Z2813 51),Z4026⟩,⟨Z602,(R u101 (R Z1904 u69 69) 101),Z3397,Z4124⟩,⟨Z894,Z2261,Z3776,Z894⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1198,(R u36 Z2659 36),(R Z3965 u32 32)⟩,⟨Z457,Z1584,(R Z2906 u128 128),Z4046⟩,⟨(R Z701 u94 94),(R u37 (R u7 Z1973 7) 37),Z3514,Z4141⟩,⟨Z916,Z2356,Z3854,Z916⟩⟩,⟨⟨Z261,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2764,Z3986⟩,⟨Z488,(R u101 (R u65 Z1692 65) 101),(R u123 Z3086 123),(R Z4069 u32 32)⟩,⟨Z762,(R Z2060 u100 100),Z3577,Z4164⟩,⟨Z995,Z2376,Z3898,Z995⟩⟩,⟨⟨(R u71 Z321 71),(R u123 Z1385 123),Z2793,Z4007⟩,⟨Z570,(R u36 Z1839 36),Z3266,Z4091⟩,⟨(R (R Z833 u25 25) u49 49),(R Z2218 u105 105),Z3674,(R (R Z833 u25 25) u49 49)⟩,⟨Z1058,Z2438,Z3927,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1163 71),(R (R Z2592 u113 113) u122 122),Z3952⟩,⟨(R u65 Z418 65),Z1519,(R Z2857 u115 115),(R Z4031 u60 60)⟩,⟨Z635,(R u37 Z1912 37),Z3436,Z4128⟩,⟨Z901,(R Z2270 u100 100),Z3787,Z901⟩⟩,⟨⟨Z141,Z1217,Z2684,Z3971⟩,⟨Z472,Z1589,(R u58 (R u57 Z2951 57) 58),Z4052⟩,⟨Z705,(R u101 (R u71 Z1999 71) 101),Z3534,Z4146⟩,⟨Z922,Z2362,Z3873,Z922⟩⟩,⟨⟨Z287,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2769,Z3991⟩,⟨Z503,(R u36 Z1726 36),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4073 u32 32)⟩,⟨Z776,Z2156,Z3595,Z776⟩,⟨(R Z1017 u92 92),Z2381,Z3903,(R Z1017 u92 92)⟩⟩,⟨⟨(R u71 Z331 71),Z1397,Z2797,Z4013⟩,⟨Z574,(R u37 Z1879 37),Z3319,(R Z4097 u60 60)⟩,⟨(R (R Z859 u89 89) u113 113),Z2227,Z3719,(R (R Z859 u89 89) u113 113)⟩,⟨Z1076,Z2460,(R Z3933 u60 60),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1106,(R Z2486 u128 128),Z3939⟩,⟨Z360,(R (R Z1473 u25 25) u61 61),Z2802,Z4018⟩,⟨Z590,(R u101 Z1891 101),Z3337,Z4114⟩,⟨Z875,Z2236,Z3759,Z875⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1174 71),Z2647,Z3958⟩,⟨Z443,Z1566,Z2881,Z4037⟩,⟨Z652,(R u101 Z1936 101),Z3458,Z4133⟩,⟨Z907,Z2329,Z3826,Z907⟩⟩,⟨⟨(R u36 Z159 36),Z1226,(R (R Z2722 u49 49) u61 61),Z3978⟩,⟨Z480,Z1604,(R u58 (R u57 Z2956 57) 58),Z4059⟩,⟨(R u71 Z736 71),(R u36 Z2029 36),Z3564,Z4152⟩,⟨Z945,Z2369,Z3882,Z945⟩⟩,⟨⟨(R Z298 u69 69),Z1358,Z2783,Z3997⟩,⟨Z525,Z1758,Z3211,Z4083⟩,⟨Z798,(R (R Z2167 u105 105) u122 122),Z3653,Z798⟩,⟨Z1023,Z2389,Z3914,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1123 u94 94),Z2579,Z3943⟩,⟨(R u71 Z366 71),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2806,Z4023⟩,⟨(R Z597 u92 92),(R u101 Z1898 101),Z3382,Z4119⟩,⟨Z881,Z2253,Z3763,Z881⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1186,(R u51 (R u36 Z2653 36) 51),Z3962⟩,⟨Z454,Z1581,Z2888,Z4042⟩,⟨Z687,(R u101 Z1941 101),Z3508,Z4138⟩,⟨Z912,Z2343,Z3830,Z912⟩⟩,⟨⟨Z184,Z1288,Z2753,Z3982⟩,⟨Z484,(R (R Z1657 u92 92) u128 128),(R u123 (R u121 Z3037 121) 123),Z4064⟩,⟨(R u71 Z749 71),Z2057,Z3572,Z4157⟩,⟨Z992,Z2373,Z3886,Z992⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1366 u59 59),Z2790,(R Z4002 u32 32)⟩,⟨Z546,(R u51 (R u36 Z1773 36) 51),(R Z3236 u59 59),Z4087⟩,⟨Z803,(R (R Z2193 u41 41) u59 59),Z3660,Z803⟩,⟨Z1051,Z2433,Z3922,Z1051⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1128 u94 94),(R (R Z2588 u113 113) u122 122),Z3949⟩,⟨(R u71 Z370 71),Z1509,(R u51 Z2817 51),Z4027⟩,⟨Z605,Z1905,Z3432,Z4125⟩,⟨Z895,Z2262,Z3783,Z895⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1210,Z2660,Z3966⟩,⟨Z459,Z1585,(R Z2907 u128 128),(R Z4047 u60 60)⟩,⟨(R Z702 u94 94),(R u37 (R u7 Z1974 7) 37),Z3515,Z4143⟩,⟨Z917,Z2358,Z3861,Z917⟩⟩,⟨⟨Z264,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2766,Z3988⟩,⟨Z493,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4070 u32 32)⟩,⟨Z769,Z2117,Z3578,(R Z4165 u60 60)⟩,⟨Z996,Z2377,Z3900,Z996⟩⟩,⟨⟨(R u71 Z327 71),(R u123 Z1386 123),Z2794,Z4008⟩,⟨Z571,(R u36 Z1842 36),Z3267,Z4092⟩,⟨(R u65 Z840 65),Z2223,Z3707,(R u65 Z840 65)⟩,⟨Z1064,Z2456,Z3928,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1165 71),(R (R u51 (R Z2615 u49 49) 51) u59 59),Z3953⟩,⟨(R u65 Z424 65),Z1520,(R Z2858 u115 115),Z4032⟩,⟨Z644,Z1931,Z3437,Z4129⟩,⟨Z903,(R Z2271 u100 100),Z3789,Z903⟩⟩,⟨⟨Z155,Z1219,Z2686,Z3972⟩,⟨Z473,Z1590,(R u58 (R u57 Z2952 57) 58),Z4055⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z2000 71) 101),Z3536,Z4147⟩,⟨(R u51 Z924 51),Z2365,Z3874,(R u51 Z924 51)⟩⟩,⟨⟨Z290,Z1341,Z2771,Z3992⟩,⟨Z509,(R u36 Z1727 36),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R Z4075 u32 32)⟩,⟨Z787,Z2158,Z3596,Z787⟩,⟨(R Z1018 u92 92),Z2382,Z3904,(R Z1018 u92 92)⟩⟩,⟨⟨(R u71 Z332 71),Z1402,Z2798,(R Z4014 u60 60)⟩,⟨Z577,(R u37 Z1880 37),Z3321,(R Z4098 u60 60)⟩,⟨Z864,(R u36 Z2228 36),Z3721,Z864⟩,⟨Z1077,Z2461,(R Z3934 u60 60),Z1077⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1109,(R Z2487 u128 128),Z3940⟩,⟨(R u71 Z361 71),(R (R Z1494 u89 89) u94 94),Z2803,(R Z4019 u32 32)⟩,⟨(R Z593 u92 92),(R u101 Z1892 101),Z3339,Z4115⟩,⟨Z876,(R u36 Z2238 36),Z3760,Z876⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1175 71),(R u51 Z2648 51),Z3959⟩,⟨Z451,Z1571,Z2882,Z4039⟩,⟨Z678,(R u101 Z1937 101),Z3463,Z4134⟩,⟨Z908,Z2333,Z3827,Z908⟩⟩,⟨⟨(R u36 Z160 36),Z1227,(R u101 Z2729 101),Z3979⟩,⟨Z481,Z1605,(R u123 (R u121 Z3026 121) 123),Z4061⟩,⟨(R u71 Z739 71),(R u36 Z2030 36),Z3568,Z4154⟩,⟨Z948,Z2370,Z3883,Z948⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1363 u25 25) u59 59),Z2784,Z3998⟩,⟨Z526,(R Z1760 u100 100),(R (R Z3232 u59 59) u61 61),Z4084⟩,⟨Z800,(R (R Z2168 u105 105) u122 122),Z3654,Z800⟩,⟨Z1025,Z2392,Z3919,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1124 u94 94),Z2580,Z3944⟩,⟨(R u71 Z367 71),Z1505,(R u51 Z2807 51),Z4024⟩,⟨(R Z598 u92 92),(R u101 Z1899 101),Z3384,Z4120⟩,⟨Z891,Z2255,Z3764,Z891⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1194,(R u51 Z2654 51),Z3963⟩,⟨Z455,Z1582,Z2898,Z4043⟩,⟨Z691,(R u37 (R u7 Z1962 7) 37),Z3510,Z4139⟩,⟨Z913,Z2344,Z3831,Z913⟩⟩,⟨⟨(R Z189 u100 100),Z1302,Z2755,Z3983⟩,⟨Z485,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u123 (R u121 Z3038 121) 123),(R Z4066 u32 32)⟩,⟨(R u71 Z751 71),(R Z2058 u100 100),Z3574,(R Z4162 u60 60)⟩,⟨Z993,Z2374,Z3896,Z993⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1367 u25 25) u59 59),Z2791,Z4003⟩,⟨Z554,(R (R Z1814 u100 100) u115 115),(R (R Z3237 u59 59) u61 61),Z4088⟩,⟨Z804,(R (R Z2194 u41 41) u59 59),Z3663,Z804⟩,⟨Z1054,Z2434,Z3924,Z1054⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1151,(R (R Z2589 u113 113) u122 122),Z3950⟩,⟨Z386,Z1510,(R u51 Z2824 51),Z4028⟩,⟨Z609,(R u37 Z1906 37),Z3433,(R Z4126 u60 60)⟩,⟨Z897,Z2265,Z3784,Z897⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1213,(R u36 Z2663 36),Z3967⟩,⟨Z469,Z1586,(R Z2910 u128 128),Z4048⟩,⟨(R Z703 u94 94),(R u101 (R u71 Z1988 71) 101),Z3528,(R Z4144 u60 60)⟩,⟨Z919,Z2359,Z3866,Z919⟩⟩,⟨⟨Z267,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2767,Z3989⟩,⟨Z496,Z1712,Z3158,(R Z4071 u32 32)⟩,⟨Z771,(R Z2139 u41 41),Z3579,(R Z4166 u60 60)⟩,⟨Z999,Z2378,Z3901,Z999⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1388 u89 89) u92 92),Z2795,Z4009⟩,⟨Z572,(R u36 Z1843 36),Z3272,Z4095⟩,⟨(R u65 Z843 65),Z2224,Z3708,(R u65 Z843 65)⟩,⟨Z1067,Z2457,Z3931,Z1067⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1167 71),(R (R u51 (R Z2616 u49 49) 51) u59 59),Z3954⟩,⟨(R (R Z436 u89 89) u105 105),Z1553,Z2859,Z4033⟩,⟨(R Z646 u69 69),(R u101 Z1932 101),Z3439,Z4130⟩,⟨Z904,(R Z2274 u100 100),Z3791,Z904⟩⟩,⟨⟨(R u36 Z156 36),Z1222,Z2688,Z3974⟩,⟨Z476,Z1591,(R u58 (R u57 Z2953 57) 58),Z4056⟩,⟨(R u7 Z714 7),(R u36 Z2022 36),Z3540,Z4149⟩,⟨(R u51 Z926 51),Z2366,Z3875,(R u51 Z926 51)⟩⟩,⟨⟨Z293,Z1346,Z2772,Z3993⟩,⟨Z512,(R u36 Z1728 36),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R (R Z4076 u32 32) u60 60)⟩,⟨Z790,Z2161,Z3620,Z790⟩,⟨(R Z1020 u92 92),Z2383,Z3906,(R Z1020 u92 92)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1408,Z2799,Z4015⟩,⟨Z579,(R u37 (R Z1888 u5 5) 37),Z3322,Z4099⟩,⟨Z865,Z2230,Z3722,Z865⟩,⟨Z1089,Z2465,Z3935,Z1089⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
