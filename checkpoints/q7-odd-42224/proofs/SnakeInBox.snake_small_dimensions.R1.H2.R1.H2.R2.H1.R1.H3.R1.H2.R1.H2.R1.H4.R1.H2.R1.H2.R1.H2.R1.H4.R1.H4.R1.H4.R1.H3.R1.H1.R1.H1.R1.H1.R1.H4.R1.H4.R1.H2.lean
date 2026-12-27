import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1396149973036711974) (lf 61029808136231) (lf 3457387)) (node (lf 10403111059) (lf 117111478853765) (lf 69826438324271) (lf 85772107743256)) (node (lf 6375596055) (lf 101553310987325458780586000) (lf 3514795) (lf 1597498)) (node (lf 15503581351) (lf 12765570287955625000986) (lf 3440961) (lf 14228111444))) (node (node (lf 11074183301) (lf 483373) (lf 66527500755017) (lf 3424633)) (node (lf 117108525703317) (lf 44535120437257) (lf 9445818464107210014896) (lf 10201579544)) (node (lf 53330676293663) (lf 1744981) (lf 3277079) (lf 13893107776)) (node (lf 1062946280693907620) (lf 14832803997) (lf 3195211) (lf 131956831289446))) (node (node (lf 13490135177) (lf 69823216672815) (lf 15638241481) (lf 10201653272)) (node (lf 7896026205551422750854) (lf 5436448837) (lf 17249018073) (lf 10470015004)) (node (lf 123708011454621) (lf 52232641470487) (lf 3309861) (lf 15301640259)) (node (lf 1450033) (lf 53332555735073) (lf 3424599) (lf 1450033))) (node (node (lf 2214731785) (lf 811075) (lf 13429720636300764741676) (lf 1695879)) (node (lf 10604470418) (lf 647239) (lf 17248821441) (lf 12214288438)) (node (lf 3020201989) (lf 123709622509721) (lf 3522869) (lf 14228774996)) (node (lf 16174817457) (lf 57731139264581) (lf 3514795) (lf 16174817457)))) (node (node (node (lf 1597573) (lf 104465886920854) (lf 130857454854342) (lf 3309935)) (node (lf 46730922074131) (lf 8412670172895966150788) (lf 1974385) (lf 105563317338136)) (node (lf 12819112095) (lf 132506252353737) (lf 3211529) (lf 14227767354)) (node (lf 1908913) (lf 51133398294557) (lf 3547567) (lf 131955757547606))) (node (node (lf 73735) (lf 532509) (lf 66528037642313) (lf 3539321)) (node (lf 954846693886673028) (lf 12101532530700077006856) (lf 9445818463007429755056) (lf 105563585773596)) (node (lf 35736342700049) (lf 1531274456545771588) (lf 3424537) (lf 125357211287616)) (node (lf 3288719399) (lf 69825498701911) (lf 3342667) (lf 16107159664))) (node (node (lf 918828891648401540) (lf 4362592305) (lf 7449976939) (lf 11543830572)) (node (lf 1261025489527685140) (lf 7315628109) (lf 1941725) (lf 11543273516)) (node (lf 8265006124671624741008) (lf 1540278906820018198) (lf 3326247) (lf 16107044931)) (node (lf 62125695672337) (lf 1585320401323032608) (lf 3178845) (lf 62125695672337))) (node (node (lf 5436088337) (lf 46734412161093) (lf 15906676941) (lf 15033171975)) (node (lf 6241394717) (lf 1695943) (lf 3187075) (lf 109963377180726)) (node (lf 11611185315) (lf 136904298930389) (lf 3506487) (lf 15435874383)) (node (lf 417827) (lf 59930162274341) (lf 3391845) (lf 417827)))) (node (node (node (lf 1597587) (lf 2039991) (lf 1071984270166769830) (lf 3441009)) (node (lf 46731190542357) (lf 98531217785703672605851654) (lf 62129856716849) (lf 10201194520)) (node (lf 14966579355) (lf 8855378520966094717072) (lf 3211535) (lf 15435874362)) (node (lf 58827831894059) (lf 12839366271999406604316) (lf 3227975) (lf 126458870415456))) (node (node (lf 1237127) (lf 69823350956091) (lf 15638257893) (lf 3359103)) (node (lf 30238650343447) (lf 8560226109437932765320) (lf 203416228479026) (lf 13892812828)) (node (lf 87045020344130017658339344) (lf 1531274456545656852) (lf 3195163) (lf 12885934144)) (node (lf 7449468967) (lf 105784551419033653416149022) (lf 3342675) (lf 7449468967))) (node (node (lf 1187975) (lf 17248559281) (lf 1941613) (lf 1105978)) (node (lf 119307280507029) (lf 14832738501) (lf 210015244632126) (lf 116559775957036)) (node (lf 6644097059) (lf 122060287959190) (lf 3244337) (lf 1032259)) (node (lf 11879702701) (lf 8302034753247350751392) (lf 3277151) (lf 11879702701))) (node (node (lf 11879587985) (lf 55531042086981) (lf 1957999) (lf 15435874311)) (node (lf 990879889489084556) (lf 53331750395977) (lf 3260675) (lf 123157516910646)) (node (lf 15369281669) (lf 136904298930377) (lf 3178813) (lf 1032271)) (node (lf 3691405331) (lf 13134568224772871192612) (lf 3359079) (lf 3691405331)))) (node (node (node (lf 4630585349) (lf 136352328237208) (lf 66527500755045) (lf 3391859)) (node (lf 5704491029) (lf 8486430125394151096454) (lf 13577312605488510992432) (lf 125354526933016)) (node (lf 1318945) (lf 6107619411) (lf 3326223) (lf 12885450816)) (node (lf 7315234859) (lf 15101305037) (lf 3424585) (lf 126459138850916))) (node (node (lf 40133852274697) (lf 34638576148511) (lf 15638257865) (lf 3473791)) (node (lf 84023517546408279781031942) (lf 12175328519692063703106) (lf 3080313) (lf 125354795368476)) (node (lf 123705863954589) (lf 118761551593620) (lf 3522847) (lf 14362001475)) (node (lf 11745452199) (lf 1843297) (lf 3473749) (lf 11745452199))) (node (node (lf 1433735) (lf 1597507) (lf 62129722662989) (lf 1105987)) (node (lf 50031738707987) (lf 14832738445) (lf 17249018081) (lf 126455380754476)) (node (lf 93469629776035) (lf 119311441764553) (lf 3391797) (lf 126457259802696)) (node (lf 11879686289) (lf 7181475939) (lf 3408225) (lf 11879686289))) (node (node (lf 1812111379) (lf 97926681079912863791333380) (lf 69826572574823) (lf 16643981319)) (node (lf 4228128799) (lf 62128917192777) (lf 3350935) (lf 136351656640566)) (node (lf 56628540203047) (lf 9150593986187708924056) (lf 3326269) (lf 125358553464916)) (node (lf 303125) (lf 127558718357668) (lf 3539303) (lf 303125))))) (node (node (node (node (lf 1106053) (lf 1396149973036711958) (lf 13208364209916567371846) (lf 3309933)) (node (lf 84672462880915) (lf 125908377247941) (lf 110620845065368920025317422) (lf 94568200896536)) (node (lf 86441664369572614550798358) (lf 101553901283135817486237712) (lf 3547567) (lf 13422362682)) (node (lf 15503646887) (lf 1810525) (lf 3473729) (lf 123159664394326))) (node (node (lf 13221666949) (lf 483357) (lf 66528037642341) (lf 3449251)) (node (lf 117108257235077) (lf 12101532530700077023300) (lf 8892402629997261095088) (lf 94568469331996)) (node (lf 18143888220177) (lf 51132995625029) (lf 3326231) (lf 116561118134336)) (node (lf 1062946280693907596) (lf 14832738461) (lf 3244363) (lf 136354877866086))) (node (node (lf 95118293049477) (lf 69823216672799) (lf 16712081641) (lf 10469212167)) (node (lf 1253401) (lf 6241787981) (lf 140754200363224) (lf 100067101294636)) (node (lf 123708011454617) (lf 52232641372183) (lf 3211559) (lf 15302418532)) (node (lf 62125695688749) (lf 1585320401457348688) (lf 3490135) (lf 62125695688749))) (node (node (lf 3288473609) (lf 1614019) (lf 16175177957) (lf 14227767303)) (node (lf 1286173) (lf 778319) (lf 141303419248833) (lf 105565330604086)) (node (lf 6778363941) (lf 136903762043081) (lf 3359031) (lf 14362992726)) (node (lf 132504104607889) (lf 59930162520101) (lf 3539297) (lf 132504104607889)))) (node (node (node (lf 1204359) (lf 1581239) (lf 130857454854310) (lf 3342703)) (node (lf 46731190509587) (lf 1630279) (lf 62129856946257) (lf 10201096216)) (node (lf 14966595743) (lf 132505178546321) (lf 3260681) (lf 14362001466)) (node (lf 1044931881714614408) (lf 53332555767885) (lf 3178821) (lf 136353804124246))) (node (node (lf 188423) (lf 368669) (lf 132506789404901) (lf 3187075)) (node (lf 1237015) (lf 128107668906183) (lf 811091) (lf 10469531676)) (node (lf 53328528744465) (lf 1531274456545771540) (lf 3473689) (lf 126456722931776)) (node (lf 4228259887) (lf 53332690001951) (lf 3178833) (lf 16644030584))) (node (node (lf 253969) (lf 4362592289) (lf 7449960547) (lf 12214255623)) (node (lf 1261021641035644936) (lf 14027432133) (lf 17181802716) (lf 13087637548)) (node (lf 1335331) (lf 1540282755446259734) (lf 3244331) (lf 16107724912)) (node (lf 62126769446929) (lf 141302345441489) (lf 3277149) (lf 62126769446929))) (node (node (lf 5436219409) (lf 55530505183301) (lf 15906676909) (lf 15033491552)) (node (lf 85837127537679366701088780) (lf 1827023) (lf 3195139) (lf 13893025846)) (node (lf 15369281699) (lf 123709622493337) (lf 3522871) (lf 16107823216)) (node (lf 417811) (lf 13134568226422340206660) (lf 3424613) (lf 417811)))) (node (node (node (lf 1597603) (lf 1581209) (lf 130857387475110) (lf 3457393)) (node (lf 1677893637) (lf 98531217821735768159698950) (lf 62129722499121) (lf 13892780056)) (node (lf 12819095703) (lf 5839167571) (lf 3244303) (lf 16107044922)) (node (lf 10994736874783114616866) (lf 12839352759550854397980) (lf 3260743) (lf 131956428636256))) (node (node (lf 1368199) (lf 69823350956087) (lf 132506789404873) (lf 3383707)) (node (lf 47832447000599) (lf 8560262138234951729288) (lf 2039929) (lf 116558702215196)) (node (lf 87046200935750735069642768) (lf 119311307415701) (lf 3244315) (lf 13423370312)) (node (lf 7449600047) (lf 105785658223678075989245982) (lf 3375445) (lf 7449600047))) (node (node (lf 1302673) (lf 17248559265) (lf 62129722712165) (lf 12885426183)) (node (lf 119307817394327) (lf 15906480325) (lf 210015244501054) (lf 117659287601196)) (node (lf 87650737709102135901454371) (lf 118761685827734) (lf 3309873) (lf 1597566)) (node (lf 132503030849709) (lf 9445746397716005191840) (lf 3293535) (lf 132503030849709))) (node (node (lf 14027071633) (lf 46734412128261) (lf 62129856929895) (lf 15436144742)) (node (lf 990878240020267148) (lf 62127843418185) (lf 3285391) (lf 125356540198966)) (node (lf 1368103) (lf 123709622395033) (lf 3244349) (lf 1695870)) (node (lf 3959840803) (lf 13134568226422339960868) (lf 3424615) (lf 3959840803)))) (node (node (node (lf 4630683653) (lf 4228341803) (lf 57731273498697) (lf 3252619)) (node (lf 5704425477) (lf 8486466157489704943750) (lf 13577312605488510795824) (lf 126454038577176)) (node (lf 18144022470681) (lf 5839151123) (lf 3358995) (lf 13087801408)) (node (lf 3288703013) (lf 15101304989) (lf 3457353) (lf 131956697071716))) (node (node (lf 9739988966106397196292) (lf 69823216705591) (lf 136905372803301) (lf 3506559)) (node (lf 118207768879251) (lf 1679555) (lf 25233924200) (lf 126454307012636)) (node (lf 123708011454623) (lf 120960574849172) (lf 3178785) (lf 14362894422)) (node (lf 12819226795) (lf 53332690051153) (lf 3490133) (lf 12819226795))) (node (node (lf 1433759) (lf 565315) (lf 62129722662957) (lf 1597575)) (node (lf 10404224882845128286226) (lf 15906480269) (lf 17249018049) (lf 131952938975276)) (node (lf 1351717) (lf 136903762043093) (lf 3424565) (lf 131954818023496)) (node (lf 16174686381) (lf 6778806307) (lf 3440993) (lf 16174686381))) (node (node (lf 1812127763) (lf 117111747322053) (lf 62129856897071) (lf 16644104312)) (node (lf 6375612447) (lf 53331750363153) (lf 3416479) (lf 12214845494)) (node (lf 10847144907794593103878) (lf 6376104027) (lf 3350935) (lf 126458065109076)) (node (lf 169328146415636) (lf 129757741613220) (lf 3359083) (lf 169328146415636))))) (node (node (node (node (lf 1204357) (lf 1396146124410372118) (lf 13208364209916567371814) (lf 3211631)) (node (lf 1220629) (lf 125908377182341) (lf 132507192058031) (lf 100065759117336)) (node (lf 10805829787) (lf 132505178579145) (lf 3383707) (lf 647226)) (node (lf 1368229) (lf 53332555817045) (lf 3506497) (lf 125358687682646))) (node (node (lf 13221798021) (lf 3959791645) (lf 62129454227529) (lf 3473785)) (node (lf 117108525670533) (lf 12101424440460528091144) (lf 9445818464107209818288) (lf 100066027552796)) (node (lf 53328528777241) (lf 46734814781461) (lf 3375385) (lf 117660629778496)) (node (lf 1062944631225090188) (lf 1826911) (lf 3260747) (lf 15436071014))) (node (node (lf 112711552966797) (lf 105015575691422) (lf 16175145161) (lf 10470088732)) (node (lf 13745439023113) (lf 6241755205) (lf 2105581) (lf 11543199788)) (node (lf 123708011454609) (lf 1540282755446358086) (lf 3227943) (lf 15435874371)) (node (lf 62126769446959) (lf 1585320401457348640) (lf 3359067) (lf 62126769446959))) (node (node (lf 5435957257) (lf 1630403) (lf 16175177933) (lf 14228185172)) (node (lf 18143888236565) (lf 909391) (lf 1157561459784024256) (lf 12214362166)) (node (lf 6778298373) (lf 119311441666201) (lf 3408183) (lf 15033172047)) (node (lf 450611) (lf 55531981545509) (lf 3342691) (lf 450611)))) (node (node (node (lf 1335431) (lf 12953510041) (lf 1071984270166769830) (lf 3375473)) (node (lf 5704425491) (lf 56630687899719) (lf 62129856913489) (lf 13087473688)) (node (lf 10671579287) (lf 132506252353681) (lf 3326217) (lf 15033172026)) (node (lf 1400875) (lf 53332555767837) (lf 3195205) (lf 14362329174))) (node (node (lf 319495) (lf 1423172670513840156) (lf 136904835916005) (lf 3219847)) (node (lf 30238247673875) (lf 119311039013001) (lf 811059) (lf 13087506460)) (node (lf 53330676293657) (lf 1531270608053633044) (lf 3490073) (lf 131954281152576)) (node (lf 7449485359) (lf 69825498701855) (lf 3342673) (lf 7449485359))) (node (node (lf 385055) (lf 35738356162593) (lf 7449960491) (lf 12214919222)) (node (lf 1261025489527685128) (lf 14832771277) (lf 69826438225983) (lf 109962706092076)) (node (lf 2617548835) (lf 122060287959238) (lf 3309867) (lf 16643981379)) (node (lf 11215908654132681342992) (lf 141302345441441) (lf 3162463) (lf 11215908654132681342992))) (node (node (lf 9731940489) (lf 55531042054213) (lf 15906480301) (lf 15301640199)) (node (lf 720662262378037388) (lf 1958095) (lf 3227907) (lf 116560447045686)) (node (lf 11611185285) (lf 136903762026697) (lf 3359035) (lf 16643981391)) (node (lf 3959873587) (lf 13134568226422340206628) (lf 3457381) (lf 3959873587)))) (node (node (node (lf 873787397950718084) (lf 2040001) (lf 1908841) (lf 3482023)) (node (lf 46730922074117) (lf 127008023060679) (lf 62129454063665) (lf 117657945423896)) (node (lf 14966579351) (lf 6107603027) (lf 3260687) (lf 16643981370)) (node (lf 11678343330) (lf 15101305045) (lf 3342663) (lf 136354475212896))) (node (node (lf 1630343) (lf 69823350956079) (lf 16175145191) (lf 3408255)) (node (lf 47832446984211) (lf 8560262142083443769480) (lf 25233924200) (lf 117658213859356)) (node (lf 87046201075363972919820304) (lf 120960776315076) (lf 3277083) (lf 14227767363)) (node (lf 11879702699) (lf 123160269275294) (lf 3391829) (lf 11879702699))) (node (node (lf 1433745) (lf 141300197630113) (lf 62129722712109) (lf 12886007872)) (node (lf 7969714099905612644488) (lf 13758931085) (lf 1720444884026638398) (lf 123156845821996)) (node (lf 11476967587) (lf 122060220711062) (lf 3326257) (lf 123158724870216)) (node (lf 132504104607919) (lf 9445746396616225063072) (lf 3318163) (lf 132504104607919))) (node (node (lf 1204243) (lf 55531042021381) (lf 69826572574827) (lf 16107044871)) (node (lf 990879889489035404) (lf 62128917192781) (lf 3293443) (lf 126456051843126)) (node (lf 30239724199971) (lf 9150593986187843240136) (lf 3277117) (lf 117661971955796)) (node (lf 3959840787) (lf 129757943210180) (lf 3457383) (lf 3959840787)))) (node (node (node (lf 4630814725) (lf 11584834533905444192282) (lf 66528037642343) (lf 3375481)) (node (lf 117108257235091) (lf 1646665) (lf 13577312605488242360368) (lf 131951596797976)) (node (lf 35736342749209) (lf 6107586579) (lf 3211543) (lf 109964048269376)) (node (lf 7315267629) (lf 14832804045) (lf 3490121) (lf 136354743648356))) (node (node (lf 9740205138888510980100) (lf 69823216705583) (lf 16175145189) (lf 3539327)) (node (lf 118208171548823) (lf 13826097346) (lf 25233924200) (lf 131951865233436)) (node (lf 106113677893785) (lf 990910679573102740) (lf 3457315) (lf 15033172035)) (node (lf 16040452267) (lf 53332690051105) (lf 3539285) (lf 16040452267))) (node (node (lf 927837191354318982) (lf 581699) (lf 62129722466349) (lf 13422362631)) (node (lf 10404368998033204142098) (lf 8707854109071898083468) (lf 17248952545) (lf 136350985551916)) (node (lf 3020202019) (lf 119311441764505) (lf 3473717) (lf 136352864600136)) (node (lf 132504104607917) (lf 106993846205060452603936802) (lf 3473761) (lf 132504104607917))) (node (node (lf 82814444134824463330082835) (lf 125907840344261) (lf 69826572574767) (lf 1032199)) (node (lf 6375596059) (lf 62127843385361) (lf 3449251) (lf 12885426234)) (node (lf 12282290339) (lf 6241869907) (lf 3375425) (lf 131955623329876)) (node (lf 1499191) (lf 1062977070777794724) (lf 3391851) (lf 1499191))))) (node (node (node (node (lf 1335429) (lf 1396149973036613654) (lf 13208337187768711561254) (lf 3285391)) (node (lf 1677893651) (lf 8412634141899923931268) (lf 131957436039342) (lf 10201022488)) (node (lf 10805829783) (lf 132506252353741) (lf 3178761) (lf 1695802)) (node (lf 1908901) (lf 53332555816989) (lf 3522881) (lf 126458199326806))) (node (node (lf 1105927) (lf 532525) (lf 66527500738633) (lf 3506553)) (node (lf 702645114753925252) (lf 12101532530700077023240) (lf 9445818464106941382832) (lf 10469457948)) (node (lf 53328528777233) (lf 51132995510293) (lf 3408153) (lf 123158187999296)) (node (lf 1062946280693858444) (lf 69825498701915) (lf 3293515) (lf 136355548954736))) (node (node (lf 918820095555379332) (lf 1581121) (lf 16712016073) (lf 11543085063)) (node (lf 18143619751945) (lf 7315497029) (lf 2105565) (lf 105564659515436)) (node (lf 8264866511433774596240) (lf 1540282755446358038) (lf 3309863) (lf 15436636262)) (node (lf 62126769446957) (lf 1585320401457250336) (lf 3391835) (lf 62126769446957))) (node (node (lf 3288604689) (lf 1613893) (lf 16175177901) (lf 14362402902)) (node (lf 51129505521691) (lf 1712335) (lf 3162371) (lf 13087719478)) (node (lf 10773348923200854310916) (lf 123709622493385) (lf 3424567) (lf 15302516836)) (node (lf 483379) (lf 57731139018789) (lf 3375461) (lf 483379)))) (node (node (node (lf 1335443) (lf 1499289) (lf 127558852591782) (lf 3408241)) (node (lf 1946361877) (lf 98530627489893313900199942) (lf 62129856913457) (lf 109961363914776)) (node (lf 12819095707) (lf 8265082710607389065360) (lf 3162383) (lf 15301640250)) (node (lf 58826892337187) (lf 53332555702301) (lf 3211591) (lf 125359358771296))) (node (node (lf 581639) (lf 1564735) (lf 128108608659657) (lf 3416479)) (node (lf 47830433718291) (lf 8560262142083443769540) (lf 679987) (lf 109961632350236)) (node (lf 53330676293649) (lf 12544200348022960848916) (lf 3522841) (lf 136352327729216)) (node (lf 4228243495) (lf 69825364451415) (lf 3277139) (lf 4228243495))) (node (node (lf 9961593105864873607174) (lf 1441187619047604256) (lf 13355938164705535475754) (lf 475143)) (node (lf 1261025489527668744) (lf 15906513101) (lf 210015244632158) (lf 13892943916)) (node (lf 2886000675) (lf 999917878962077846) (lf 3178801) (lf 16644595832)) (node (lf 11216124826914795126800) (lf 9445746397716005191888) (lf 3211615) (lf 11216124826914795126800))) (node (node (lf 14026940557) (lf 55530236715013) (lf 1080994217999302828) (lf 15301927012)) (node (lf 990879889489084564) (lf 1712209) (lf 3252619) (lf 117659958689846)) (node (lf 15369347237) (lf 119311307448473) (lf 3440955) (lf 16644694136)) (node (lf 3691405347) (lf 13134550210374361710628) (lf 3539301) (lf 3691405347)))) (node (node (node (lf 2483101701) (lf 2039961) (lf 62129454243941) (lf 3359091)) (node (lf 5704458261) (lf 7896134315035445444742) (lf 13577312605488510992464) (lf 123155503644696)) (node (lf 14966841503) (lf 5704933395) (lf 3293455) (lf 1032250)) (node (lf 1417261) (lf 123709890928797) (lf 3375433) (lf 15033417824))) (node (node (lf 1122313) (lf 69823350956063) (lf 16712016103) (lf 3441023)) (node (lf 84023517438318590189256710) (lf 745549) (lf 25233924200) (lf 123155772080156)) (node (lf 106113677910173) (lf 120960776315028) (lf 3522845) (lf 14228676692)) (node (lf 12819243183) (lf 122609909481630) (lf 3424597) (lf 12819243183))) (node (node (lf 1302663) (lf 1153027620231053472) (lf 59930565189677) (lf 1597447)) (node (lf 1269787) (lf 15906611405) (lf 17249018097) (lf 125355869110316)) (node (lf 11476983971) (lf 123709622509781) (lf 3375413) (lf 125357748158536)) (node (lf 12953460909) (lf 6913040483) (lf 3375457) (lf 12953460909))) (node (node (lf 1543675923) (lf 97926090784102505085681668) (lf 62129856929839) (lf 16107233392)) (node (lf 2214846487) (lf 53331750395921) (lf 3326211) (lf 131953610063926)) (node (lf 56628540137507) (lf 9150593986187843141784) (lf 3309885) (lf 123159530176596)) (node (lf 417829) (lf 129757943210148) (lf 3506535) (lf 417829)))) (node (node (node (lf 13221601413) (lf 532539) (lf 62129454243913) (lf 3408249)) (node (lf 117108525670547) (lf 40136939708425) (lf 13577312604388730732592) (lf 136349643374616)) (node (lf 53328528793625) (lf 102157552558725185994768402) (lf 3227927) (lf 12885549120)) (node (lf 7315234853) (lf 121510330736797) (lf 3162443) (lf 15301853284))) (node (node (lf 13490069641) (lf 69823216705567) (lf 16712016101) (lf 10200743943)) (node (lf 6715326495144419672198) (lf 1679437) (lf 17249018089) (lf 136349911810076)) (node (lf 106113677893777) (lf 1761367) (lf 3178789) (lf 15033983072)) (node (lf 16040452263) (lf 53332689952801) (lf 3359063) (lf 16040452263))) (node (node (lf 1140957193) (lf 680003) (lf 59930162339885) (lf 13422878792)) (node (lf 10404369013426501148690) (lf 663631) (lf 17248952513) (lf 11543756844)) (node (lf 6778298403) (lf 123709622509769) (lf 3506485) (lf 13422805064)) (node (lf 132503030833297) (lf 1876069) (lf 3490145) (lf 132503030833297))) (node (node (lf 10134659219) (lf 125908377215173) (lf 69826438324327) (lf 1106046)) (node (lf 4228112407) (lf 62128917192721) (lf 3482023) (lf 548922)) (node (lf 15503515811) (lf 6376087579) (lf 3408193) (lf 136353669906516)) (node (lf 34638307680279) (lf 1892455) (lf 3441003) (lf 34638307680279))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd841a844a58e0e21f2166c2cd05ae12922acc097101a1562448c4270975223e0558354911b0c94194488b84261a1229dc53b009d04c602781310a77143c315853a848b11c4250405380aa014c12245158c0e1452444c70d0e2e0ea43854887852a0d323f5c3130fd612e2192c4ab064a0fba442c3130655220e23884d09103026442d487f86260d2243ec65100b921ee05583a506a121e613684290bd121de31584e7000121d60d4849890e702cc06547eb8fd60ca2023c2d9008d16a62d482b890e30794102486f86b2208a436c359066d21ae17d82a690d3025c067486780820aca432c29508111f0605880ad0f81214613688508b6b0be415445598ab216d43fec1fb095e0caa3dfc0b30405153e0e6854f009d185e17c8529824a0f2227fc6230a51034e38b87730ea60af427f87730ea614bc3cf871703ce021442b84c5057a088c10f86c10e62034c26f87a9084616ea297c857098a1dcc3a980bd0f021efc15e87170cfe0a0c1fd833b00421ff404f86168a07140c29745118a22013a431c28d10bf0f5c2014111822203820d2c0450349158e23681b88a0b158c282861d09710b3e16782cd0995216e18984bb0fd60caa42cc2d507f51f2e17c83c88bd31f2c2f445a38b460ae22f4c5b50bd21fda2ecc5d90f19214e1c184ca90a30f5c1f540bd8ea61dcc15e8717017a13fe27f87aa90970ef4064484984da10941f94847825a032241dc081108d1ece04c87b28fef1fdc1f747ed888e130a3d9c38d0f1b09b419844ff843e214426d873089f7136c26540bd8ea61dcc15e8717101e1ecc05e88610e6212e430f84fb0ab2216c27f815b01a61fb43cf44ff83ce07ec1108085012e1b7c350804504ab04f407a40d382b6058c42440d188820fda05ec7530ee6203c12a878d09661c5c190867f0ebe03443d28299109e187c27d855910b602f442f40d18ea61dcc38b82bd10b21d7c40782550f1a1d4c3b987b310c21cc441d87a9085212ec31284ff0b36187c27d855909660c8426584e10f2e0be442980bd05160a8c13684310f3d02f63a987730f66132c270871703ce034409b80bd106e03bc425808502b607ea05ec34d06aa02f41bc40d1876a0d341aa837901a2034c05d80e101dd214e3b9885305460a2c2078409037e121a429c26704da214a430c21f0e2d217e10f873090bb025c196483b89be20ea42dc7170ea61dcc15e8859898a2142407c80f0d81213e21084ba901f088c38b42558e2e095430bc2230d81095642b84c50e2e079c12a8085062612e430e861f0a0a13ec30b85590b6a12c40fd87e902b6099c427425590ae131c262871703ce1d4c3b982bd043e088439886df008a03d412a813d034e1a840ad8097101e07ea42bc7170ea61dcc42882bc90ab0784254485387ea1e7a428c7730ea6088c11086c10dbe1ecc23684ca909f0f941fd879e909b11a41fb484b8ea61dcc38b82bd0442212636f80450b4b075c0d344f3857213cc2d241b9808a069a0cac27b06b20cd20abc1b902ae0652423c10d01c1211625e80c90c4e14b62f0852c90870a54217840e908300ac01682048b7f20ec16882bc8b3f18cc2df417182e20a141fc41e3888a12a20eac1e303aa0172274c4e90b3e0ae241fc3d707d920f631684ea85370bfc24f4297853610e414b483b8996119415e483980c60184127444b8892112c1f5483782220ed241ac313068d16de31185b6906708ec101483188f2125a417c29506a920b62d082b8905710e4395482984261952413c6e104421b0a412c0a110470e8419b48218752134a06ac36f0142035240fc227103b087c362481b8fce1a2440cc2150d3d205e23583f6902b118c1fb481383b6119c25445938c0e164a408c29506a518863108802901f1564406c4fb0c3e12e2405c27f07f120262b081fa900f07942ddc5bb03f520160f281fa90070f5c20c83ee900300540dbc26304ca0aca084c1b70212017229bc5030a6d1ede3db85e88c1f183c3ffc62f0bd11ff60b5801485130ad415982cb05111fa6189832c8c4317a427d861f0fd113f627e8621096d1fee21184b68ff31474298c62d0a611fde255832c8bb30f242ec85b48feb1fd40eb81db0e591fd636381e10db51fce3e585e88fe3084c36347ef871a0cc23f6c27d07f51fae3de861e8fd3106425b47378e6e00523f3c21704261cba3f2c41d096d17ae31185ea8e031c0432880148fc710b426147e18476134a3efc0c90ac618cc29247dd809e0ae4288862d0b41177e2f085de8bb318bc2ec45f38c4617ca2b5c5030ad518c631986308fb7188c31047d98862102a3ebc10d010202fa3eac6370acf188c2b347d38c6e170631185c08ac3140c2b045278ab218bc29347d18a02157a3e7c61709611f36027803d0a1e18ac28345198b2a13e602784f90a311f2e27d861f096d1f2609d814500b916ee2b084bb0a0618a2280c5010b751f1e0d381a302aa06522f8c6330be11f162be87c38c66158a3e0c001009e13ac316851089df0004276c4ef09d917b630a85ec8b0f140c2c347bf873a0af23dec62f0b691eee13887b980020ae4276861b0b45156e27e855a89ef000427c84f68f6f18bc30f47b58c5e15622a7c50f0c56153a3d9c3a3057911ee0bc847b08091ec61a384af04050e3e17a838f07911ebe13f83348f5b1eb43cc841d0f351eb621184190f41) (ReplayFast.packedGroup 6 0x8e4101476b914a22c422c85c28ec3116422983e90b5213dc18b8089065917d63b085f48cb31a4c00486588e371dac38d48e58d96119439648e388ce11b43b3476b88c611a43b3c76b0026002400880148e371e6c3b384650026002438d48e18382095a309c6130d8d237e12182410a2119663498658824f049c1e4474b893e1d2c17f8510918b231419585cb072111de27584ef0a2211dc2d148dd917207b437248db870a0f1246cc4e10f2d235e16182c1066115de00085768c3716a427484f70b1607cc30d827891ab0bd41c583c28b970cac162832c872313cc2e583908fd3231428785150b92174418883130fd20cac162839091a713ac2a148d189c2137c3c948cf918a0c42466c25f04b60cb2465c7311193137c3d448c7917a227c064411d823a040406448c5862a0dec19548c3875202e21c0c315070a0e9c1c048c186260c5c41ec83d017101ee1bf807a913f040444f48bf8a1e14442c584eb062e0cac19682c504f122f607c80fb09a504d629d813480f701ec27648bb85ca0b8c26748b984be09840ef48b7875a227a3a5c49f09320bd43a548b5847a22ce23e84d0916322941f982710b8522be238840a915b11642d148ab84621d1a454c479099d229e1e3849109a9229622983d907d9228e18a83850655228623a84530931227e11f84d2913b1dbc265889b88ca18ba44cc27d085e0fd243cc037019d17d600485f48d971c84365464580121912425c02b0052032a41fc28b08e21022419c5910c5a0a3c0fd84030b4e1572416c6eb0026002400885fc8a4b167c29247f981220e34195442d885a0fda176c409081e06fe0df82ec8fa7133c3e983448ea713dc3a7c385071616a2178c2fb05e21cda3a5c4750b851d1e23c84d08e8713d42c882908e7f02cc18985570abe167c2968501112a212c19546498012192239dc467099518be004862e8cb71dbc335865a8a9b013c28a854d0a6a064c06e821c8e6f0e9c1d687dc80fb0c5c056807c8c831d8433586408e671b3c36d84650ccb0024332471b8022174a373c31706551b2e0098011001217ea309c4cb08da1c8433580130c251ab63ea84d08caf1c1c32b468d88b6212233fc363098514ae2cd852a8caf19ac32b467785ea1f72337c0010a9a064a335c4cb08da0022332c0110026171a330c07b01ba1fe405b40c18f7e080c060870a8cbf0c9c1e4465b899611b43174659802600443004657899611b4324c01300221c02322c01300221752320c4cb08da17d600985f48c670dfc276462f802600442ff451989b61364393410d85c2146414940c1815620ca040c10d01020302316c1e903d613ba315c2d705a60cea311c3a7075216a4279851309ee186e1ed81de8c330794101461583ca08022fac0110be9184e00885fa802b19dc00a46078cd6181a300c6410c0117fe33d85fe8bfb19342fe45fb8caa17ea2fac6650e6d179633385f48bc319cc2f245d58c8a17822e9c66f0ba9173633f85d28b8f19242e6457b8cbe171a14bc2e9052d0af633082bc804f009c2bd4265806a099212cc65904b10a66174829885270b84149429185c20a42147c2e1051d0a4e12e829285230974148428f84ba0a3a15ec65b0579004e00982bc8013002415e401180220af200ac74b0029181e39f80148c031a3400a45ff8e9e00522fec6e7002917ee38d80148beb1cec00a45e58e8e00522f0c6ad002917563a180148ba71d4c00a45cd8d9600522e3c733002915ee32b801484cb099400a425984b2005215dc2bb0029098e13180148af315ec2bc45558af615522a4c57b0a91148e2bd85228a1b15ec28642b98baa0ae2027c5d5009d00062ea80008b8b17542e944f18c0e13c2285c6070a15151630d85448a3f186c28f45918c3616422e1c62d105913ae31684ea8b1b18b42c6450f8c56143a2c4c62b0b99040e2c481028b33188c2cc44b18c5e12c228dc62f0a35145e31785168b6317842e1459d8bc2167229cc6150a71054e30a81528b5f185430945a78c2a17d22cdc6150b3514f6319853c870318cc1c0407d8c6601f2258c6190961113e2ff844e8a7b17ec22745398c02113a28dc5fd089d0f762f283dc870317141c045178b8e0e0218fc5b1063d144e2d7831e8573169c15c41538a7a054a081c539020501f628d807c809f145c027450f8a1e013a27ac513009d000627a800089e313c400047c180561f022dfc09710f1168617285a08513098c2df41b7836e0a223e6c0290f9920ce1b18810890f106441f429784ca0a5a241c1ed106505ee016817a863f097c18f43dd84c20f72181c2df060509e612d827887670b9424143b185c60eca188c2e3076109de12d8276807b00a401e403b805200ea149c02f05250a460178290851f00bc147430185be0c0205cc02b017102de01580b685cf0b9c188430f85ce0c3a060c031018102fe01880be876b0bac1da428784c60a1a176c2ed090d0ede17583b68533099414c483785d620da3ebc0310fad225e23c83d70809225618980b3068d219e14a88668a2b1454027483d800220f428e47cf88620fe2275c4eb000115b631285ed07e514fe319856c821301c408444e78002059c273862b0a7d181625681fa83bf18cc3e741d383be074c02e44ed81ba000427685328b430ae424185a10c5a1812449c6310c3921f61d2834c901b0b5c16c81a286c3)) (q (ReplayFast.packedGroup 6 0x1c340958514855b10540eb82130d0e082c370818b015602cc38583890e26137c40980eb0e060ab4408438981821c54214842310850c0638588890426082c34385b10dc109161ac834c838b030425c871481d7105406087150e0e109c214870f0bee1c4a06fc2290dfa075c0f280c10e2a246438480910c9e1bfc38284b90c52187c2b087bd122a20140ad815f00be1c4c39d8467070606841958331031a12ac18b831504da09c41f484f70b521c0c28d807d888a091202fc091097218a42b0880502be079448a86250b5e187c3ff87bd0a6e140c21181c500fa21dc27885070b5614d41c4832b06620c5413883e900be0494091811b060211dc24b405f819e032401e80b100be037c0754389812203a41c480cf0ec200f4073c06300ca127a03ec4b90c3e1ef430e8091062e02b403e832b01ce21122dfc06500c20f1a243c7f3090d00fe01f82b08b6302cc3e1859f0c620d1c1a58909095e0a2c238820502e6100420687108b0b02ac14583528afb0d6c48b45698196022404a84ea8acf103c204817308e21ab430a456588fa11d43ee44ff85f2107c41844bf91fe0aa224ac41708f2217a216c417112d0d3e23c8862838f16c41a541c5885209b42df815f10ba12ac18a890e8183247410886e112561c5c10a86fd046624a426b87130182071438684c1025a0d3c40f84950e12071c15280ab06a50a963ef8618838f24ac38b82150dfa0844370823301820a7426b871312521c34328828b05320ffc216870f04da10940e3407f86a60d3408a807f017d071e09682f9054a0a8c0e385990bb60f1a24ac2150dfa24a4386892b0e2e0844370823304521a9c40f80c109ae1c4c25f81c505f20a742608651122e0a2c14c8495066a0cdc1338023085a1c3c04f84250e020a8c0bf8597081618c44414495842a1bf41d08934869f24ac2608085012e023c38488230d4d071638682f90e2e1c2c444821704221a1c370812d016608cc1e386190ad6178a060c92b0e2e135c38982150dfa24a4386834f042e084434386e1025a08cc060870b111202cc2c283c7092a1f12060c2110dc207944958717042a1bf411989290e1a085c343812d069e1c0c26084d70e261c140e2870f082e1c4406082950aca15a43e18567122e1ed429685df0afa18dc384824f126e025c0e588a7122a033c1d687cc838b24ac38b82150dfa0844370823312521c3410b8687025a1c0c26b871309fe1c443d781cb038a24ec31e87468f5f24ac26b87130e2e085437e82110dc208cc494870d042e1a1c096824f0afa15fe318874689ff085437e842d124d0d3e3ea87031256130438b84d70e26085437e89290e1a193c37f8705042e084434386e1025a08cc0f287af0e12025c48f857d0afe16043e186310f6a13fc30a8619127e07ec06780ab029a005c1a783a51225247e119812d049e24dc0e5891e8f5f24ac38b82150dfa084437082331252130426b8713122e0a2c14a871108f224fc31c85a7080608a41eb86a70e1e0e843d7491786a6245c08a83b4927f0a543a38710923f193c37f87051276178c31e88a7074a24f41e484d108f211d43888737052a0e2c48f493d8922134249dc1e50dfe1c142b085030ad6185430c80c10e2205dc3e0809303f624e600b80ce8fab1c5c3858929042a1bf410b870d0d0e084437081e504661f52499c5670c6e208248fc9170e11197e17c83c68b0b175c2f186310b0e1354247824e885b11ac21642a5825a0be40e58039049e16042c284ff0b32177c067865f0549177618983448b070a8c20185f10b2d071e38286ff0c9e247c17c83ad07521c4449985830bba0f241c58937021a1cdc15185990c22127424b81c708a2114c362870f085b05bc2164937846a071412749338b3616bc151849d038a043248fc2f9075a0ea423c847d08ea043439b838b04d20f2448f82a2915b114c456467785fe19da495c2150dfa08a440f86a7126624aa3e2c24f0f8a186249ac2290d4d24ce383846d0c9124c632b86c492471c1c49184650c9124be20185f30c6e2422495c7071256132a2ecc2f9012217623e8c7d10f191766092838d0bb124b6496891b099524b6383892b87461922494c215124a1bf426c8657124f089c36249258e0e0e6432449199232195a491c919099514961a385250191246638389189243049406445f788c60a241fa45b18b6217da48fc59b0bb9247610b868692371c1c234864892330e743244815887a205248bc35b069924560b281fa922704b405684eb0a12244c12785810b0a13fc2ef80cf078e019417c803c922706a40e587c092071efc4818894922307941198202921f1d841f5490d851e16442d1490b8a5a177c064887b07890c6e18c831b0f7107be0f781f109d524261d484ce907f167c3188345107e133a483c331114609a43ee490587d612ac19449038b6215a2480c097065523fe2cd85b891fb08ec0f687d590421f543df47838eaa0a543c148fb862e0cb2421c70f10861c0a080c89309a503de07b8101078907ce0f983db096107d60fa8317096123e61f281de91ef0f641f5423983da02c411c48f58b460f6c27748b38b86237c45987dc91e707b447748f184761342477c23b0439120624084d091db11d426848eb85be0b8c1e148e984be096c19448e79082192a217c42f07ed22c642588cd0fb911ce23984028473) (ReplayFast.packedGroup 6 0x1c0249ac723125f087c384492d8dfa088c354492b84161cba494c22b0db1249e10586f0924b082c37c491f873a0a1248ec91d0f36109c3ad491d8852108c3ab48bf86b222fa48cc8610e61245e14982a29227002400880130bc90a1600880090026181a141c2850506243e15e890d8022004c13149078022004c00485e092070a0419e48c1802615ea447c2830675211e1ce86ca800b00141a945998b320a8a069c0bd01a6131c19b878085d30ba4460428985d20a222fbc2e90bed0026174800880230ba4008466b85d219aa009c2e900250426174810883a70ba40e941d585d2075202ec2e900b903b607080ec8fab088c38a4773812e211a32dc65b0db9008e19a8023066d1dbe1ce862e8ec70f1416183c68e430e841ce85128e0f087c38a42e985d21c1c25c876e8c1f1f5430784968aff15fc3064707842a240c39042e98e0e0ba410f8720824f0bfc09346eb8626026419546938af208b2174c2e90e0d0bae27b859485d3082c375861d0f860ba417581ed0ee6084c34987bf0406223c3b1477384761dca1c3c38709dd240e10f8706917307b445c456d84da15b425d48ff8832121a47ac1e504660802471c1f1015a0812248c4990922125a3f9c41d0fe614da308c16b02d211ba2f5c849084a17ac30882f9092d236607f80c890fb17c4318849511520a2c43e487b90f6134a301c8e9011a13aa230c0970d3d0ae615c860308c123160f287be918311b400948bf84f60e7c19a48b984760802459c0df03f5060604b8915030207ea044c0890dcd22be245847d07920f0c0958736914f0e9c267848b0785226e213889784da0ab219cc33909be132c444c4651059220e0f082568ffb134c0d984ce8a771ef43fe4339874620b2099c53b026500161a6807f022a0ce400280be90c705cc45748598b3a0a8a311c8b90c4520de46688368d63097435847df84be1f7a019c033006a1032311c2e30c45186e12d861a90a3233445f4843917622ca248c2df09210cbe19789068fd30b8c3f4483785c62312201c42508050bc617182f08acb0b942b2467785be19da39bc2e30e6d1ac617186b084ef096c13b431b84be0c6a3efc02b11810d3e20b834e8fab106c428410d805e0432399c8e30e6503ae23180ea8fa7236439846cf89be1cea332c6cf0cc9192638386488c5f1dbc3174297806a0a5a14cc03505311c56060871489271dcc004849288e70c5418b84f70b2a16a414784728f9309bc0b283ee89271dcc00980110b99124624984908f8b0ea448147af80d2019c24d470584421b720c2c09703091ac61d483a712191ab61c1878c8be717cc31b87468c831904368418182be060232bc3a3099514de0b1845b0a6d12f620f847909790bee17d82a8897f20dc1aa440384da0be425f878c838f0a3405981c708050ce619c833705a20a1a328c23b10411916238840c8c0b136c26b872c8bc7136c39145b184761d1a2d5c8df0a2215c61d684d28a6f0f5c20b83ec87fb11ac1fe432f84be096c19744918cee124429e428988c60a241fd42ab88160aac209453581420dbc19e45138d62191225ec28d075224bc25587d2820312e4119810088ef1dbc234862e88231dbc44d438f88720a5420842db85b621621c3c08703f50ab619684ab07d506061f48761062a0cb206fc4ad055a12ea02fc1810e1a08a437e80c10e2a193c37f870504561b1429a8687011e049402984bd108a187431486270ac2177c23b86e103ca037c40380ad0166245426f815f09e213bc38b871300be0e3c1c385a307b2144a1c3c387074e0f12289c51303bd11de114820b0df90e2617c83c2838b0f6447a4181838a030438a8389082a109c21187030e260c240c08476871314d41c486868a6b08a4251c2130df911de11586c4871308a437e84e1011e0e240b186c5124a195a1c4c61f0ffe1ef4314856103f60e2425684af0e120fb4195842f88a2214a215c335066e099c042860507dd0e26115830192321b1213bc8770b1609da156c7b707d90616136832c83031374409413f82be13ba075c42b07e9014e20a80c10e2a014c075870f0846109c20c8713027e119c40f413f8e221c0c38987070c920c1449a881f03b6011425184850f8d03ae02980c10e2a03ac3898429083a1c0c388881f08d605bc21740eb903e05bc40a4053882a030438a87070dfa014c388841d08321c4c38784df0bed014e0e2861f0f7a18a42b0861d0f86014c0b9818103061b840f28615040a08bc075870f030a105448d83f681d71bf406087150e0e194432786ff08461c4c26f81e104ae1f24109870d0d0e02b407589230e1103ae0f28097100a24540b1815f07ce21dc3f785710459014e37e81c50c52158430e859f0f860ab4362822b0d4e03ac496805302c61c3a075c41509c2137c38687170e260e241804053882a030438a80eb125a1c0c38784230e26078423b8535094e1214252813f04ae082c02945358e0e1944184830b00ba1214206892305160a54384870b1112177223bc2130d0e04dc12b820b045e044c3708619100a02cc04b870b0e120d6440842ad8dfa105406087150e0e0ab40b7870f0846109c389870309be204c1828648855b1bf40eb8197038a18a4281861d0f86105432787050316082c10980370dc21a1c0f282ad040a080c06680cb035e08bc08c80f9011e095c11684e10aea))) (q (q (ReplayFast.packedGroup 6 0x195c36541858096013434487270e4607ac04b86030e5a181421d844304221ca437181e50f8a2014392855f0aba19fc28085ed0e3a09b40c2878d095610ba301c04d0d121c9c0f586030aae157c3e186310a5a14042ef82110dc6079402686890e4e025c0f587530716228c3e282010e4a05cc0f7c6530e321d1c26984d103de1cac1de8471071e033c01c871c8ea7228c32987190e3e134c26883ad08fa11d42b886770e3a0f24095832e8c070134344872703d6025c40285bf84221b8a2d0c2750c5907be26881ef09a515c6442872509a61d1c1b183a5110e1caa0f5c0970ca61c6439784b90ab21874314861f0c62158428187bd03f6201425781e903d6134c410885d075a0ef443480c9003220f2066c5bf019914ee18b81de8a1702cc4994509862a0c5c06e442f885e0fc2134c017012e0cac198831509a211f42b282690f990bd6138833084330e2c17a83c883df0eb42b241cf87461962025c04b025b087c06040b98f6a14ea025c70712aa013425c861f0f7a147c314850303de02e449a8383043e0134343881f025a1c3c02581fd043104b60b7846b12d1012e25c86270bbe04b404b86290a061dcc434861f0f7a158430e804b06ea07ec0af8509046e1f7c0e74509897218a42b0809703f6057c1ba85030ee6187c3de861d0c62073c2b887de839f23e442e404b895e07a40f5818510ba09d427585090a3a00f40258121918616fa05cc21f044e013425c86290a0607bc31385df0b0e187431887c3017208cc47a8121025a1a1a090c12111d6073a05cc04d0972189c2ef8121043e187c3de86290a061a1c3848053025a21a43b980970112156442d83c9002e019419880b905421484285803c8b27057c3ef4541874e134a28fc25f04b61cd442e868a88970b144ac41ef8056198c3b9863e809b246402689550e4d013610b804c80ef109c225404d80ee083c02687250dc6147c397810183de12e2026c04d06ba040226bc10b076901de03b804d020320944964077809a01dc1ae821f0e16168438a4077841e24f2026c217126a04044b080770a3e013226ac41910bd013639784b90c3a18c4410804c82cf05340bd404d8e5e12e430e87c30c3202ac30a861f0f7a18a42b086310ca61c6438f80c30e4a2594363816709aa0e3404c8553100a1fbc00e804c89ab1b1c39784b90c3e1ef431485610c3a18c40f286530e321c7c354812f0e520dd4026808d062e0b8c47c880482cf07940a6817702ce1cac408871c839f093c0e783c8820304043834121875a04820e7c1a9039d04064b0810112c212e430e823300ee11ba1bac09b122901de49a896712c201dc39784b90c3a167c26a83750e4a177426b851f84761bf226ac72f0972187c3de86290ac2187431887c30ca61c6438f81e501860cfc1b2871d02ce05d4394826d02be0594171804d09061bf2171c08d11f5013627884eb0a4202dc026804b0b5505d6097892c82cf1ffc39786530e321c7c0fd809901360234354812f0e52109c136888d0ea60fba097c46b02de25a41d186ca80ef1c1c03b8961020316844a540778e0e0d9419f896112ce030c03b812f02ce040410f8702820312e430e87c311ea244430f87bd032e030c0ba8101011a0c5c196826d12ad05d60fc88cc82cf05944ab4101829a08cc25c861d0c6205d43e1820702020004213854102cd04be11984b90c3a18c40ba87c311ea2444314856106ca0cfc0f2821f03f6026c046812f0e0505d617282e309a904be06180530972187c3ff810104b609841f78740820308cc25c861d0f86081c313859d0c52161c09783ad020104be05b851d0a42147c275859302ea05dc14984f5107221aa03bc4b90c3a1f0c47a89110466065c235816f025e053430e87c3040e189c2ef861f0f7a07e44b483830aa603dc19880b7003a01dc28e412f8c3a1f0c47a89110466081c31385df0c3e1ef431485610b0e18c40f281fb013602344b4838311d603dc05b851d0a42180c0ba8515025e093c0e783c892d30fdc265843d09c9259e4b1882b844e259226bc3a90c621f0c30a84d509ae100441544d7875218c43e1861509aa135c200872a92cb088437e4963903a1b1a4b0c20f0dc624f610f86e08c17089c371446f8f8618c443d861885a70b4c23745a18752040217bc6770766168430582f709f124ce499861889af1f0c2cf863109ad1b9e2b284d08c8b0c4c18b80b68aa7023437344d78c2a177432284d48877135c21d41cf80d6013c49e8553039d06de0db8025056510ee21d85f6840f00ac016820692bf0a0c19d401f803e0a1a3a9c3db07b21d4a175c2eb05211fae13887eb12b30b241f9413380d204ca033c06712b1257617882a283df1874318882080ef187c3de88e90c3a1f0c27581ef062e080c03b832a897f08cc11886e0810712fc041495b81fe0d1a4acc06b078d236e1d388da92af087c3874015897a00524aac21f0e191ce612e825f0e720ea41a2495380c204ca4a8c02b005e0d2a4a7c229044e1a8a375c38d0dd51d0e02f870e8bbb0ea42ee42e185c21d0a446c26d0ffe1ef4446878c824304841e2494d843e1c4a4a5c21f0e1525261058688928f087c3434945876a0d524a1c16f102d25061ae88248ba7002400880130ba524fe21b8447053119160b9828b0c890a5e2098297081524b6496893b8452087c3534937843e) (ReplayFast.packedGroup 6 0xcea307c0610269181603387308c0723f4371460187520d2a2f4c4df0511171603388568b5b0e8426545879196215a010c0210b0b2594363458187420ba617484ca8ae314641b484c28adb12f43924021804205a42fd809f12590d261ad8334816b0c4c2b683af0b461ee42c880b505220d222b6c313106a0d1405a82ea8aa3029404f85fa85fb09b421384bb0bd2187c046809b0ffe110c44642b9893a127c22482b885e70bcc17e86e6827f059409f41758c52187c31385030f7a177c0ba444387160e1419384428a9b07cc13c415182a205341f6451d82c6212217ac38b05e9146e0f281e70dc113de21384bb0f6e225a1b0c361017912fe048838d10b5124618a832a81f303e446c4273812a09ca221c1c507dd0d8610d804b06c1101e26884d303621fa21b0c227129a137410f893b073624c2127c26d084e1434125c1f90559092600580030c0105e6100820302f205dc3e0402380460cd413d890e846f007c19d4235814a03d2014c02f00520a9a118c09f014a181a099c6310f8621ec24140a38146240a012c02504c50476141833480a700bc0168406809704cc02580970e0e08a408e404b82660c84123822f046e08d411884bf0e2a193c04b804b097208a427b83b90492092c029861d0c52187c31280ab0c62140c3de85af10d2093c388829783060822127c4791152127403287e88397237437f412984b609843a0842307dd047609984b90c52140c4258133097218a42c381290c3a18c430f87bd0a06086c1dc811c826704cc2c087db09721c1a099c54d0266087c28e86c48267124410d813303961c1c25b861d0f8623d40b98619015618c43a384d309a20e94238821f0e220d8414b41cb8a3624f2099c12d0a9a1a7c3418133083a108c34d85390d3104ce343851b0d0a07b4096869f0922086c1dc8229096e187430f86270c4a1f0c318859d0b5e22e424188b5115605cc44f869b0886072c099824e8a9b065c40f44438c621a4431f804f0a2a151c29087470c8a05ec0a884b082671a4431f813308861274238840b082610e414582a70d1d09ce139833081fb18c407e84d28a7310c44a1451d8e2a105421189430e1d146e107894688e70c4c239450d884e15b220fc4390a190bde23a88ae85cb0b9417b42df883e183a099c2df0265071613081c48a1b0d9443342e1805e0b82284c395123d034e0698856803f0b5400f4491846208cc3708231041e1a1a08ec4d3023a124227bc097097218a4281824b019113b621883f6825304a40e5824e89231344269847d0fd1110e014895287fb161424a43638f6a1ef40c041ef83de05ea191c01100122302181c46d10590b360a7817a8587096c13083ea854b0b0c1c842698e8e08fe44987e4847b1f0c31888b910c6134210dc2470642019a0f7c5c50a8d07ae40682d9059a06f60de87c682eb1fbc0678019007904be1d1812188ca132a033c04b00ce06140f58175009a012c39387230d12025c32987190e3e07bc314861f0c4e140c3de85df0dfa24b411d823d047e0884363812f0e52057c0b283fd09d61474288812b019e04840644191835e1012033c17500960644025872703d605d402687230d12025c32987190e3e1cbc0f7861d0c3e189c31287bd0ffe177c2d788a30dfa24b411e823f04360884363812f0e52057c0b284230ec20ab43a583e50a9e019c266849083ef11b436541ef89721cba0f5c04b0e4607ac0c8817483d7013434480970e5e12e4314856103f6079c37e41918dfa08ec2df4175809606440ba81858c0a07aa0bac04b0e4e1c8c0268185032207bc1c68689012e1cbc25c861f0f7a228c31485030c3a18c429f872d02b6194c38c81f70dfa088445b84d30d8e1fd41de846702ea06840678729031a005c0af83fd09da08720f7c04d0d121c9c04b872f0972187c3de86270bbe18a4281861d0c6214fc396815b0ca61c641958331011207dc00e84d3075a00f409286fd04421b1c3fa846702ea0684394818d02be087427785330a1100f619883c9019e019446b82a1060600f428685ac832307bc0258727009a06140ad87230d1207dc13486fd04421b1c1b1872902be059415286350f7a057c0b282a50c6a1ffc31e856b0c720e141c586530e321c7c3b083fd09ee00040e2874f0a8e12c423a8539064606441f5841702f618542df43fd83ea0f9417142a5812e194c38c871f09a2084426984750dc60ef43a782a5015a13da1b1c43f102d09a60fb8727009a1a2432987190e3e1bf4110822304d216cc2db87c30a7e18c42ed88b7116a134410884d308ea1b8c1d386770906080405683c9029a04ac2a642698d8e056c04b86530e321c7c451832b0662022444282690956099c00e87250c6a18ec31c85af07fa1ca40af878d0ec209c41f384f709de1c742d4855106c611d428d88a11216064409581cc87fb10fc1fe443b8ae608b2217c15f0f7509a6198874709a208443a985710e5611c437185d70e3a1f0c13682010e5205cc3ec41ef80961c9c391804d0d12061439784b904d20e2c04b861f0f7a228c31485030c3a18c43e188210e8e1c9439581ef02e6060c30a86e2865f0ab41f28323096109a604b861f0f7a228c31385df0c52140c30e86310ca61c6438f88850e4a134c2688747074a0eb423e84750e560bdc1e4812b065e09a438e80cb015620ba0f5c92d11ca)) (q (ReplayFast.packedGroup 6 0x60e0c18062843310d403140ed8862018a066c43700c502a621c8062810710cc03140578826018a028c40d00c500d620580628063103c031400d8812018a005c3ff0531000e00187070caa020c001c00d0006002c38082b90caa093401a803102820034001800b0e02015c11080ed0b8e011415e4035806a0034001800b0e0202a410f8828806b0034001800b0e0200c411185d5043e195411085c709c209e2018c035042600c201ac04d006100ce0cf849e806300cc3338057006a00c44a24033801a092425c861d0c62167c3e180510006002c30384b3067e0ddc01985cc80b304ac0664033843202cc1d48601068e12bc1028909080211c433984390065014600680030016181c17b82490b9a00d401883530cce086402c805700a223f4252431f8126245216bc67702560f22160c0b1023e211215cc00d0016000c49b424d8446175210cc219049909e61d084cb08da0af2126c00d0016000c11ac9370bf50866105864c8107085433d406380c609e4395406381061dec0318791072a138429a408380c61e441b0872b09c2020a0f4c7bd01720cc4248855302ca10ba08dc45b026d020e0318791023614d2031c063063e1a6a031c1e90f4608640318083070608d43bd855902b6241c1d182d90d7608ac2d286d8846b0e74483408381061caa10cc06305ae241a0f4c06303d21aec1d0850e83d308a41ee408386c208a43bd83a10d75018e03187a30a6a136c11a40638f4a07a43bd83b109020ae43d684b50c4a16bc31385df0b3a187c3ff861d0c62167c16086bb0f320864041863b00c504de0b188b281070b0435d82b90f3212cc10c84810f420ee4228845b0db216b441184e5120e0cec022827b01ea03cc14c813d026e038441d808306ed018e24087a10ed21d1433883f311ee0fac0b1816502be12ac1dd82f90552127c24b8063035a1cdc32f84d3117a09342a743bb87721d14338875910de1e1c1d480af05ee1a6a1d8c2bf120d07a615c879909021eb405e81e907620c841dc806702b60ae43cc81630db2075c16086bb0ac6241a1d8c4810f4212d430f87bd11461ffc3fb82710af907a624087a105721e643d682c10d760c8405e83b900ce12d430f87ff0f7a187410c87690e8a19c404b808d01361a6c09e80ef01ae0e040fc88a5064a110c19482710f7207140f481de873f13d434887dc8573086415c877b111e241a15cc711063e1a6c04b82b90d7612e43148561073e1bd4402815b06c21cac11086d903ae11ac0dc8906873f0d841d8431f87720bde109804c857324a4114872b09021e844a18415088212d43ac862705f2177c1cf85e0843314a43d18481043215243d6816f082a205a10cc7a5063e1dec29487a3010a12043d084b50c3e1ef445186250b5e189c2ef86290a0615241dc87690e8a19c4033858b05ee08641dd83c9071a1aec15c879904161bd40f285e1019e0d8c24f849700c6159239dc0630a9d15f625a861f0ffe1ef431485610ed21d1433888a50fee168c13a862d03f50ae60cb87690e8a0f7c23582b9120e07040b781b887770c7c2a485290f4612043d0877b096a162c2be80850c3e1ef445187ff0c3a18c43b487450ce20bfc1dd83310aa6099c38888b50cee13d434887990dff11ac0b783fa8d2304fc45242f78d2204ac18f877b0a521e8c24087a1096a187c3de80850afa0ef419883bf0b160ee410d88a30c4a16bc31385df0c3a18c42a481970ed21d143388711116a153c3a5849d058e0bda348c69b063e0ee410980668afb162c18f83b900ce1dec29487a3010a12043d084b50c3e1ef445186270bbe187431887450ce223542be857102561786109869a8afb12043d085290f460c7c3bd84b50c4e177c2c580850c3e1ef4451861d0c621d1433883c705fe15f22c5c5290f4612d430e8631116e1c422c4c17b0c2915f646a85718aca133a2a4c6d904421c4229ac4cb120e1c4423682210db114a618f850f8ef60d841eec2150e550c7e388831f0f46087c11182210e561aec36c84db014a027c17485e0863f1c4418f869b0142088c35d431f8e220c8404282230d76029404f85e10f4a12043d084b90c3a18c445a814b03ce18a42b081fb043e1cac3e187450ce2082c37a823b1172120c3f088fd09a205ec05683a708ea150c2a4831f09d6077c0b283dc89031c44240822304421aec36c873b0746241a240c27909be1caa1d8c20b0e550b06111871085430d7419b4279843e1c4208dc399120d03ee05886290a0618742cf87c3019203e407d87b080cb02c408d80c880330e3404884b90c3a18a430f86270c62140c3de85df019e03243f788a3078a0e7c15080650162006416082790b16162428784e907620904240439f871a14a211ac7070e55010e021823485d7028407a40af868e0d1405782ea835f0e7c13d853482cf109c21281850e5d005e059809703ca16cc2de87c30b3e158428188c5040a21fc0fd80cb019203e40d7801700c21f34027828d0a8e059a05dc0bb06a503fe3b7889c816f081410080ff016d0a06140827b121912f60b9861483ef07dc363433d857a004c004801104c60cd2143c4cb067618ac004828684ff10fc13f857d097a0ee42b8427f84fe202c0108847067915f634887e2897b1c743988727030a1cac14c84bd0afa1c92099c23b02651a46263811c8c9f1364302463b84ce) (ReplayFast.packedGroup 6 0x1b2c04ec0110026002449b401585061bfc00a809d08821b3408ec2210e050276141837307e90056141809d07ea0fe40b8846908c6132430880110676099400a82ec814f038c053409d850603b421e818707f611a426480110026002419d8015802a029c071816a802b0a0c297811d067607441ae809d002a17920b5c2830dfe05ac35182210d4d05ae141872106761bfc0b583fb08d20dc448d416b813e02940b587010442171a1b9c469123611ac1b8c2210cc90dbe1b086c6849f093412782ae86d7099c42c43698be218744484367899e13f431b4245849a0912039c28900e60a121b1c1ef09950d7e10484a882ff05fc0184357856a0acc165800883ab01740ea8249094d0d4611e814305010066092801885fb013417e430f8742257a175c13d05d50c3622d851c81770d9405d40238292008a051c36f0145010e26f804286130ee41bc41478772051a183c3b906ed0a961dc84e485330ee4187429587720ed2006c3d100190a261e9800c850b0f3c006428187aa00320a2c145001904e609c800c827704ec00641438286003213cc357001909461e6800c849f0d7c006423d86e6003211ac30d001908c61e5800c84130c2400641f7860e00320f7c399001907a61cb800c83b30e6c00641d389c600320e8c36b001906d626e800c834b0da40064141828200320d0c4d900190556270800c82930d9c006404389ba010a084c469052900c61268030809b04243b6804d0ee1043e1b8800c821312cc10a87070e3d013602688ba820f10f42fb404d8c6e1f6c25c404380861c1c02640e18ada1c72038c23b04790136021804d00cf088438a404d925a010c02686050e5e1b1c38a83a1001a1cc434481f709961b2c2608045066e008404f81b9034a06d40ab806701c203c441d8111021e01c2070c00d0e62135c084810700e30d4410486030e49019e070805d00e203c2021c0670c0a010c082c3a11259010e0338605009a12cc0a486cb067624b437e862b05aa088426580f501e61b1c272810503a6010a0a4c04d00ce181425986cb125a1bf42a882210d8e07dc021858103b61392033c92d10c2019c1d0804d043e12cc113881d12621394262864903b6010e02283a10ac6068c3e3815500aa016c0a4804301ea027c11a416d83b2074402e407f849a01fa05dc24d0175044e1ac8278801b003408986d48247099c140411384421c32011c509004500364aa872704261a5c386800d04461ada07dc24108fa21d430a40e9819e032c09187c0801b2554393800d03ae158c14240759172120c0bd80ad11a500362098795001a2554284872700fa1e4c334873d02b605bc0b681690f1e181c2118075096e1874314861f01d21f0c31885610ffe1adc11887970676099c31083ef095a0f6c386831f116a13ac2a1817b1172249a074c2230e1901f628486ce801b003403e85c48173187c42980b880fb104c3ca82510eee00340748927012e01f425c40bf817e044c083825680fb0784334873d0eca1874314861f0ac21ef4402815b05121e3c0b186d50d9e119c1c181a103d20cc40c683d904da0fa43aa807d0a7903a62098251048e1ddc3c9824f0de207943ca80970f2e12e430e86290f86158440280e90e1a08e411d81ee81d3187c3de86290a0618743e186690eca02cc44280fb0f7e0324065824101d2183a127c247049d094610986968437079c04d8099011a19bc319821c801b086c00686f1049f082c393400d88261e5421786970eee12e431485030ac2025c10d872711a21f4c0f2880504a200dc0658869016202cc05681ef0476090421a84130f2a025c25c861f0f7a18a42b088050c4a16bc30e86310cd21d9400684cf119e174428a87af0246067c152400d812e104c3ca84b90c521584402861f0cd21cf43b2847108ea003436a82a5076203a40f4878e801b025c2098795097218a42b0880502c6067c3c7824f01da0a6400642a58cd21cf436a822d076215cc09f878e83df12e430f87bd0c3a18c43e1826909a2134c100847d119e05340f7425188261e5421784b90c3a1f0c10d87d304a205cc45c870c849f025c2098795097218a42b0880502b618942d7861f0ffe1ef439e87650852093c3c783b1073a1b54133822b033610cc42e8331093e11d418a82a484a31ddc34b80970f2a12e43148561100a056c0f2861f0f7a1c9c46887d30cd21cf43b28251031610d407680a90f1e1d541b184f6886b1e54218870c8867067c0cd8498885f086c217443188f208fc478442f84261c9a10dc777043602f2209c42f0eee0d84209442f89661c1c28c84b30e0e1c9c284842f0daa0884060442f85d219ac27d860708da004220fc0b30905104e10a8726881f0b8c04d81c4881b12cc10a87070e59102e01c886a8503021419d425384a603d2001c00305010096001802484c7000c13144098006200215dc00305750426001810883a7000c0e941d58006075202ec00300b90ffe015883c86731b8c35283390ded0f761d688bd07890c2e0478920807f1114185803e877708640c1803080c713b4031423d847a018a14bc29700c50ec629c8062873b1f3c0314395883e018a176c2ed00c50e3e1c7806285570aac03142f78ace018a15ec86500c503ae0758062857320fc03142998f06018a14ac89900c509e6408806282ff05fc031424d852a018a124c48500c5)))) (q (q (q (ReplayFast.packedGroup 6 0x95401e86d3068e1b0c05e804f103a1b1c0aa80710da2082403083510d05018612a83470d8612ec31485030c3a1f0c40e86c7118a02cc08c80608407095401e86d3068e1b0c05e804f00c61b5c40e86c702aa108c36d81e10e660752071c38303b2220435140bd80e202f43684071807a1b4c1a386c304aa008c02786de807b01c415c4019824a0e3404b81e509721874314861f0c4e189400c85590f8603f42b085030f7a177c2d7831f02be1fbc4518089007a0f241dc84ef07ce0bfc07d82d080e3038c03883590da20d94341881d068e1b0c12a86c90c8e018c36b86df0d8a08ec101423f87ca07c2038c2b900e208fa101c09703ca12e430e86290f8614fc3188561040607ec056813f0ae608b4269839309a108fe03186d704aa0d1c36188570d8a08ec33286570e66108c09dc46f047d01c636f881d0d8e01c426f86da80e31b1416986c5027609541a386c300e212e2178c81d0fe104ee12a813b053a20741a386c30c8e105422080a90dae11e41eb84b70c3a18942f886310b5e11ec134849504860c6422984590d6222a2169c255068e10c4361413b903a055436340fd823e090c07e4119903a1b1c08c814101920244351410389121fd41af410189be142409d810081fb02c407e83ad020508de0118063046d043624b81ad079d031636283b3018901de0d8842700ee0bc415482a30072100408640c58dae09541698683068e1b0c44886290ac207b4313859d0c3e1ffc30e86310a7e1f0c21386c90c8e1b7c11d88b9090623c43f087bf03621b4c099827907260214062833b04ce0aa403b82f0872722e40d88483015a07b418f8239100a05341c9847f00e90ece12a84b300290d760f281de85a70b4c1a5c0630dad0b4e36f825507be0d741a586d3068e1b0c02781d105a6055436383370142253a169c1d109960b4c19a435d86961b4c1a386c304aa122436f804f036a1ccc265434b86ba209415cc2b90d45018611780608633126418c849683e307c429d43478416258a18cc06b079d05fe054817e82630e9c46d87fd00a20f7409842b984461b1214fc31307520ae212ac6dd042a1c1c36342338abe157428085ed05590816383892a83ff1114020823d04a9074e38982230d79052625a87b70d1904060a48209050103b628288b880d301a434080b3097218743e184830d4d031e349836280c3074c441401d81660c4c42e809710fe201406580c9003a0a7c030827c80d3084c49640598b220b52027c101046608ec02783c280a301a41e2404f875202cc25c861d0b3e0d2c14587c3020207fc1028173082618c41a3890908e2014420a82410486254431385df0c52140c02c804f0c12151c170831909560cfc39c861f0ffe15840bd814d01da197c20780c7100903b620a83b308920fb407682190f35104e08083a9082602cc25c861d0f86167c31881ff06960814200890883ff12bc0ff83468827040411d82330787128c343406980d20f0a207c5df0b3a0be41c48565058a0aa2060c0c90182032a1fdc2830ad20b6a1fcc04310ad0fde02182a487eb025c40242b58f7a1ffc48242b3856a0b2c159439383da19bc27788ef0a660dfc11180dc859b07bc2fa41e38afe20c20edc1db03c5064e0c9854b0a8a0b320dec1bd03450dde23285f486e70e4c1b985c886bf1114250425584120ad20eac44506bd05160f7816a827708240e98145027607520b7c11f06ed04d60d281a1098503a625987e68183018409a406380c600542598707018205bc10a8254802b005407486fd00c605bc12ac2210d8d03a612a8062809b013407443e9809a103a00cc04d00310e7e026839e816b013405a4017809a005a1ecc04d11590e46026839087ab013422143d3809a1ee20bcc04d02f1071602681c48263013409843d1809a11ca0c0c04d03010f3e026854e879b01343a743cb809a16aa18dc04d06350ee60268760876b01343a54135809a04d21cec04d10a10e6e02688de873301343ee4397809a186a1bcc04d0ed50dde02688b086e701342744371809a13ca1b7c04d0b850d8e02685a885db013427c42db809a1442027c04d009d0b5602685a285a3013427a4283809a1f0213ec04d0f9909560b7881e8313025c2dd402588c21dfa00ac015004901c6038861c804b0dcc0318011002600940c383f4802b018c0b780150e0a1c5200ac06302de00540c481c18e120884368418989720dcc297806302de005430e81c1012e061c1fa82d505a2132c021818904fa082c4134189810a062412a868684fb088411d807104d21b6a0e0c1c10416146a0e0c06302b60676404862882e305541b140d189b6193a031c1710a5e20540ce821508ee18bc3d383fb07ee034403182db05a21054265875d0e2a055449282f908f223c431c85af093a07040d38704833b05c4383872f0d9610fc4264171809a05c4123852f0bd20a0c23482db07f60fdc133827d05a2105426581550b4a067411086470db61b3417c84b50c3a189c31286310b3a16bc45b88b5055203b423c873b0939067620a87030d8a1c4c25a86250b5e03b417c847909fe067424e42838022004c004864904c608841fd846b0cc908fe30e84b683131c2404c86a682e300540b886cb0e461bf423483f7031224b411081b906dd05c640a80150a5e05c42fa87090efa11a4031823f115505c6025894c82d7) (ReplayFast.packedGroup 6 0xa22024c227009106ae43081aa83bb0d9405d41ab84261cc2024c22b009200720d4c3f710ad05fe37d820b123105060f4801c81ab026445140698282007600e86bd01aa018c03440db81b612640d481ab0c2903ee07d83cf093d007600e80d482f30c7c0bc40d592761aa205dc0a9008205fc05d840881631f0c30c80b10c2a053431888ed080e150442184d1071609cc06a401d8d4e088426f81b30382055c00e851280d301a435341db84160ce2096c489042a04b40c241d78c96082c329408b862e022c195419789b61c7203bc27500ed044645283f30fee0fbc22c83d507b6044204ac275012a1fda024c197009100760f5801c83a70c0c00e41cf83b600720b6c16d003901f603e801c839b158c00e41bd85d200720ddc3b1003906e6335801c83671b3c00e41b1902600720d3c1d70039068e3e3801c8323068c00e4045808a00720c3c46d003905a60d3801c82af119c00e414782d2007200cc04f003100d60e9871302ae064434e80350efa025c20687a704161bdc3a486750972088430e86290f8614fc31885610f5223c43f0839300c61e6a01ac32102ae082c37b8247081a1e9c38980490b0e065c0eb823b028e09bc25c87890c3a1f0c31884831172134c47880ab02e60e94238846f06aa1d9c1ac800b0ac6061c01a41478e66051a0c8c21302af253439641478cae1d9a072c5f30859017e111805e81b706c40d9861480f3083c3714051862a0e9c15b8367096a11f430e861f0c4e18c41c087bd0bbe0f7410088a302360e2402883c505a21634298801b01ca01e4277854d01b504ee18a86450a460d8a097c3d708f2187431285f10c6216bc24a847b02660a3c10185950b2215541ec849709320bfc0e6406d83220a4a02ac055003a1a1c112865900da1a7426f812e80db018c34c8055003a0a1c34286870d4208ec32c82bf017a18fc345881908b6108c25a861d0c4a18c42d788b5116e150437381c90769015614386850d0e1a8411d80630d32196405e846d03ba1a740eb805509f61a7c0368423028e1a040dc804502b6068c0de8157027610c440382ab096e015c042868f0612189c145833b05f20daa0a3c2230d0d015632c846d017a131c0e782d9101a1f1c02a805b0376051c12b41dd88da137c0ee81eb0d9d0a2617c8916820f137c0834287928e2522112c2250d0105262118148850307b40ef40bd817a055413dc9470d1102d60f28423096e18a42b083750c3e1ffc30e859f114a1fac47f83ed07b602d205ec27b09961964343846d017909ee0f7865884f3020c15e41ad893e06b424b426f9192013c0aa42558026002400882648487025c1d483130a1602cc44a8017048614942e085cb114604ac31b857084a707bc0ec8512849f0eac4ad420d84f221f2100c7fd00a20b6a0e0c1dd003906be16782e683270824041824e80d301a410a86be80ef0f5c136827107a101a635c84b90c3a18c4360807704161a9403486b5047607b43a388f108e2084c34084b90c3a1f0c1008173071e1abc07786b30972187c3de86290ac21aac32180c480ef082c352823b00d207b403b8431097218743e1853f0c62120c30a87e1116e22d44788221074e11d4330821d029e064a03bc0690d6a08ec0f686ab0c8612e4134861d0c52187c31387c30c6203f43ff859d090608043f088f1015a05cc2388475071e1abc03b826d04de09ac31141918b220f6209ec2230e8504de042809703f21e0418783a10f3e18ec310411d823a0f22099c3a7099d04761bd83c682370e14194411186520c5c18a83d2821306cc0c840ef84f204ca01dc0e70075038e41087248093044400e8049023903560d8828280e3082c3744049809201c2051c1c90535020621180e28007000c19d407180e20072036c6a1009e1a52024c049038200744b288bf0046007403684df0102088438b87130e1612e423c861d0c622422040c01d00da09ec1d081090676137c04284b90c521584110870f0e26108c08d406d8742018c265845108ca18ac04284b90c521584110870f0e26108c09b404983820444129875d009201b445f862e80db1a7c01187ab0f161c5447e80f08093094c39781110eba07041d0894101420bac09e81af01460834024806d01de020406a4253803a08544b2420388f20a3c2ca82031062126403582ed04861d1a101c45508ba1ac4267419b809e0462088c01d0222066a08cc20b0dd900ce08c80328337088438441118b0a0e8414e81110336018c19d801f04a5066e1d08063050d04462c2801d022208840a1c0630e1d04660cd8806822302141d0822102c61c5425c84270c521584459845108b6132c26f871281e3081437c40e382c60fca05ec221003901c61108648807b0444078401d803a1b3415c803d00e21b4201ec03d012e095400e86cd103a1b1c07186db09be018c36b8891017a187c22887bd0d5a132a071c3470d86079400e86cd04aa00f43648647097218a430f85610f7a0d2c062c181017b224430f87bd012e13da038c3a10189018601c83ce807b0bc4341401d807a1b4c1a386c304aa01c436880bd009e080c0718255068e1b0c01e86d300e21b4410184bb0c4a16bc30f87bd0c52140c2b0861d0b3e1f0c05e804f103a1b1c0aa84cb08a2018436d80fb02321a0c46282430039046611e814305120a041db82ef022e238424f40618406)) (q (ReplayFast.packedGroup 6 0x1e6c3a0866d012e2014387823b01da120c058814d015a04ac49c84e6814f061c079400f80f6003c0c385d280f70884387407384a6132a007c5d3001e088c387406f818222f4422405d923a00d43ce84250eb9015e14784d4807f0414265401f86760cdc00f82510105009e12a805680430024001401390f20ac2004c0130012008426f80270021004e01084df004e004a004c02109be00fc0048027860a1194013403f8042137c096826504c617fc15d806f04f209241dd803f03c2077402e80bf06aa045c085825680df0054489804f077620b2010c4df004201bc0d987210446248a037c021008f0c840244037825a1dfc13680370426009201bc15702c611440238804804f086442a402189be008401b83228043137c01385f506ee0082013c4df00c61224013871b0042174a013c01509be04b4039862f0026004400480270432078417e815b02c6055c0d8816900de0a62039c4df006f1194010c02103820b3c01b402189be1194115800f82c2132a003c0050e5e0334396871d085201cc344817d0042052c003800f010a1c6432980a7096a1874314853f0c62158428186fd03ce22d44638721037a018c1528729018224540558159031a01ec117829701ea0834392407b843a01ec26940cd80e6001c00780a70e42010c0de407383fa01e2032c3e907d5013602682a0802f027c05285fa800b005c49a818500060194002807306da0d6c0704073800606140328017126a09fc39482110dc601cc39286fd08f223c431e86390ad6169c1fe848280e7000c00282110dc603a40b68688800b005c49a8065034a09fc39480e90d120f5c0c28417034214240018479025a130c0b88211127e1c7437180050e4a071c1d2828500e606ba032c017126a033409a80630e52000c00b8935030a03a410886890dc61bf447e80650e4a165c2eb835b021e1c74002816705f20a2c151826706920e0c30b872080cb18c410886e30006005c49a80650ca20d6c392410f8226043c122417186da1fb20b6c8fd0df904561a9810f822a0a52068c1610d95005e03187290b7e12cc3f38689012e005c38e816704da0614087832101a2184c37e86cb04460582087c45b02c608cc4024017821e111c03187290642194c0688217042219fc34486e30e4a025c39f8805002e058c44283830c25043e223810f0642034426140f3808a05a2047c241018100ce0478032803b03cc00e40a5814a007204fc09f00390116022801c82c30e8c00e40af92a202ba060c84b018104ee21485b48273097c09d411b862a046a040c45b010103fe09680fe820324bc2f140f586d20d3a04ec015006900f63ae812d0eb5003638384b3048e08a400e81450742089c10f893107ee0d84080894d00c61c3c21187fb0c52187c2b087ff098a0274022800d04a208c407a833305b9003602283a1104610ac19a809f02b60b2c0b4816d027200f4006402d8b62000a015c02b005a21c4325414586c224ba090c8a303f61fdc2d082d4820f084c34c4051870a0142080c0490086087c18040eb84161bca041c0f50039011e119855f0aba14042f680e307e100de10c84a8802b00540da816b028a048200ac1b5025a011c20a80150822078425481f70c5d005602381b5025a122400a80370842106438d80830ead00de0da80370a12011c20a81010996122423281070e3500de0238415091203ac0b084650e360ddc00980090022098c1328157084e15ec0c983bb041207fc4898889056202f401b816303ca025c0fd852710e505860f08047082a06d404184a900c607dc2e98107884e0c8a075c1e1008e10540da84890842106438d8083095207dc19140b984da09c413a8396810707840ea4047825a011c20881710c5d01f625d80970171011e0418171036a078404181d50646011c10980bd109e187c3de81b503c2075419184cb020e0e0c1298509059a174c048878c808f06d40f0808300260024008826304ca03ac10c83bb0ba612a44168235008e084c03e404782b6058c0d981d9008e05a203ec0bd03ca05840c4807d0be9020e24481570e36020c05e817f033e22240b181e502c1067e23280090026004413283ba82ff122438d815708a2058c243408388ca05fc1bb801300120044131826509121c6c0ab845102c6143424383230412020c11e82ae82ff14240e8833c82c30624024404b8dc61bb402586f682bb1c1c39740dd83da0c442e7853106de037422688ee81c712ac1f0832c81a70e5437740bb86ca0104222824d06ae02ea065c61303de1b2a050c7c907a5019611d863108de038a026c0a10039000e00187ab01a6130442b403380ca036c02680e704f9000e001885710c21f4a001c3f90f52000c211879f083a06ec1108716800706ac350817f07f212e431285af0c3e1ef431485610c3a1f0c3d481e50cfa000c0fd82c10196058c0ae80490066067c0b082ff05f2036c1ce40cb901e12cc06582470351032e0bf81e5000612e4314856103f6056c39881a7039a124a062c31f018a06040af80db026e0a0c13e80ca826f04ac0738868812704ac07380ce800707e40d586a1012e1e04047801d010e024c04284b90c3e1ffc3a8867d0742018c3cf80030676163c13384eb07b60fba001c1ab0d4212cc1fc84b9011e00743d48097026e1e041d080850c4e1674069800306760c1c3af8267067e) (ReplayFast.packedGroup 6 0x16dc01c87c30c6203f42cd85af0bb603ec15188a700d900ce3ae8145000a008401a80a90e2a03c4018869f0efe19e4001874d04861e2c126823b05ed00be3bf80310d3e03c433c874d00060514000800f006e00d423c803305f2176416f8453012e00f41e68579045a000c11d802e807b003c001847905f20b7c229845904da105c1eb8331080616cc2de80390be218c407e847b02660e62019c037006a051400280310d3e1dfc0018479001e105c07886790e9a00040d38097007a056c0b2815f007e04941c680470ff20cc445183b900ee17e42f885030ad618340194047882e0f5c2d985bd0b7216dc2f885030b5e176c23d80c8807f029c3174037800205140028031040a069c00781570366137c01f803702b605a416c862e807f051400284df0002055c0e783050c5d00c60a287e6805f003c1eb826d0836000c23c82f90b06097401782df08a6116407288f102ee18d43de87ff03ea046c0504025842a1d7200dc1970eb9005616d82d109d615140bd88e280271f0c20f80ef0e490006000800f002a004c0b181490091000602480250002003400d820b001e058c00a8489002601ec22d807900ca09ea00dc00f02c60054009848900f6116c305821300ca02f2000c049001e0054244801300f6058c22d8003096e187c3ff83ed07b6201c040801b0c3a1f0c31285af01b60b0c0f288410fe6025c04680b5000213c42a3852102f602da012c025006201c40188025002a004c007845b02c623fc01f804704160136376810f0ddd011e0078013002a116c001816311fe122403d83a90ff6187430f862506ce167c31887ff0b5e11f441083ed014612ac1a2824f05c100fe0078013002a116c0b1800d091201ec25a86290c3e15843de87ff05860fb445284ad007e011c0c48286808f192c0268684807f003c00a8489002601ec0b1845b000612d430f87ff0102099c161861d0b3e23fc0eb805106f2163c14885dd01e900c6024800f002a116c009848900f6000c25a861f0ffe0b0c02b86290ac218743e181fd02c60794402802b06ea023402880fe804b003438e800f0026005422d816311fe003405480250dc6060c02480150006004c244807b096a187414f80310e4900960078013002a116c001816311fe0034244807b009e00fc25b8725072a187c13387ff0101004e3838005042a011c38380050efe004c3ae8015001e058c18685ef0ac2084c08240138456004c0118707000a0854001870700260054244800f01e2058c3f3869f004a04142ab855f0aba1f0c29685ed0a6e02a403f878b118a02cc07c808e80ff0af40df80308027011c009407d8f1601fc436401380fa004c04987070121024e3bf80c3004a19e43a680150006003c0b1845b01e204142ab855f0aba1f0c318852d0a0217b42d788a30126036c1bc83ca802701f43838013012308540024013801e005420b84150006030c0b1829d08b61d3433c877f004a03c408282430aae157c2ae855b0f161f0c318852d0a02177c2f685af049a0bd407183f104ce09d404880ab0176126c17783bf0025024604880e1091a133a070c8a309360f1c23e8475025605ba05dc471099a12f41c740ab875a070c0e4848f0e6e03b40c7844e8123123c267407d8e0e206a033c091024a0e340ba84b8802b08ac00a40578716117c070405383e213ac1e9858f08fe015a026c09705ea01f200ac015009a0034033805303b620aa029c003006a002401fc00f04f612e431485610156012200ac035002a019c007804d006a00340b1803f00a6076a03ec0970241014e006804903ca003c20c81630312014a01fc00f04f623fc021845100fa00fc49a404d806a0054033804d006a084c00680790ca6003c0b18003009e1c9405d871d05fa0122026c03504260132029c00f02c6000c20c84b50c3e1ffc401825b01d20f5c30e85f100a6189c2ef86310c4a23fc22b845f03ca201c0468327033204c407983d2809b000c0068015021624d4390804d0e4a013c03c410b801e058c03c800f083212d430f87ff07ae07944038325096101fe3bf878b06b201fa068c11f02560f040684107814a17fa07fc0df07da239c0e240c9819202b414184ef01260bfc08e83d8817f079c316843a812b00ac062403d882e0f5c402855f0aba1cfc28085ed05ea228c452809510660b5201bc489025a03fc01e80bf006e0414012877f10a61f42082c0f1004a201207ac20f01a503ce0bb815281db09f41fd407d883223fc228807c819b033438e402d8f7a09b408d87ff056a0e2c01640eb81ee09d40af83fe818b1fec31285af0c3e1ef431485030ac218743e180970846079440382c1018903a613a81651005038613882b48077108c13682fd05c6046c09d815f027e21dc1ec850700750346086849e819b02ec39240c181a2132a05fc6f9025a1bda03dc07b001d02c60d3806904ad02ae0b183f480f7108c01a406581be0622002c0050e5d00b6136842700ca226a007c00f001a1ca2007c00f0446050a007c0eb00f6003c00184db0f3a0554027878509be1e6c12387410cda041c25c861d0c52189c31287c30c6203f42ce85af01621de4387823b005a120c47887e1116a1504476846f01560b941d2835906aa1d5c48e828b0816257437382c701f502c600784db0f3a055400181070972187c3de86290a06158430e87c309be))) (q (q (ReplayFast.packedGroup 6 0x82c00fc017000e003c0028423096a18743e18021003e02543254021802e030c003800f084612d430f87bd0642147a00fc017000e003c0028423096a189c2ef861f0f7a18a42818097018a007c1c6808b061612fc3f780eb0ab1007e0078017000a001c0628003084612d430f87bd012e0bd402886250b5e1ffc31485030c3a18c41908145005a04dc03282ad07ca1b8445a88b703ea0e7a00bc321028a005c0fe820b0041005e003800f0846005c0028003096a1874318838d0c4e177c30f87bd01320f741988267065612ac17a86eb0f66035409388e901161ffc2f887c3005615941cf84d10212090434280d30dd1005e00b81fd0642051400f802180f209ea00fc20b002f000c003800f000a108c25a86250b5e189c2ce861f0f7a18a42b0861d0f86122419081450056005c38c827b0096013c0f283750e4a00ec38e812f008202a41b2824d056605aa00bc007001e108c25a861d0f8600ac00f88dd0042005c003800f084612d430e87c30056007c46e802103ce0672010c005000e003c211800300a212d430f87ff0f7a1874046809b03f2229419280b90221007e003800f084612d430e87c30056007c01080179116003c0b28005000e108c25a861f0f7a228c17a88cd0c4a16bc30e8631002e08fc1714021801e00140038423096a187c3de88a305ea23343ff8321028a000445280c6803f001c0078423096a18743e1802b03f2026c0468005000e000c0078423096a187c3ff812900a222943de8321028a00040888271018d001e0028321005d001600f8007028a001410a8001003e001c0a2800500420554129865a80431f5400fc13d000e007c49a800102aa094c320401f8042001c0a2801f0dc6008c10780bc804700840038145003e027401186fc805b003c21184b70c3e1ef4314856100020604257885d04ea02fa011c003000e05140108097001e108c25b861f0f7a04f438c87ff0c52140c2b0861d0c62194c0f388b5118e0dd40c4818100de057c15687df11f1007e0018007028a008404e800f084612dc30e87c30ca61c6400f86fd0906008c0018007028a008404e861d0c6208ec476889f0fc222d430f87bd0a7e003c21186530e3204f4000802d056a09c409c81f3043620da016c003000e0514010809d0c3a18c411d88ed0fc2187c3ff87bd001e108c38c813d06f60e44138824b0895008e007845308b2000c21184b70c3a18c429f87c30c3e0004241823b116a1f8444f813903e60a0410d83e3100d007e0078423096e18a42b08007028a00840f283750c3e1ffc3de86530e32025c0c082ad004609c4248801e804302741058213004202f2011c7ff0f7a003c04b806503ca0cba010c003001e108c25b861f0ffe1ef431485030c3a18c429f87c3027a001c0a280010396008c45a815500e602c4228822f04d223b4269802d056a09c413a8021012e019448088c70b2601ba010c8b9040e01d40a78020805b04f4007837b072209c404b82ac804704f4000815500e6061c32440218fc200841bf88f28043107c11c84830fc223c405680dc803f003c3fd861f0f7a022431285af0c3a18c42118559002f003c0af8003027e13ac1e983d908ea23b4450849700d60e6a009c0010006003c1eb847908f60c62005c7070009001e011809d000e002c10b815d091201740e8800d0a121bf41078003001e12dc30e86310c4e167430f87ff0c5215843e181e70e3a194c38c86e3047603bc24187e10e4a227c1a083af0686077c21582f307ca0a8a005c213000f00340008007000a055410a85090cb5001e00985090006003c04e8423017a12d430e8001027a002c065801f0002000c003801680270274001800f084602f425a861d0c52158431887c3000204f40a080690416146c0e58155005a24c445a8021002500b60a082370105004e007831f005605040008003010a07ec0af8075002605540de4021800617c40078431041a1254374828d0ddd006604f81068027027c05285fc80171b8c00986fc801300d4001802f001e12cc00c89350012106425b861d0c62084c010800b061200b40cd8774805b04541a64021926a137c00081570006051408184710e1223c408c4019803205140178021005a015403381da805b000401a827b02ae010c03380c08043084c03c4019805e00d40fe84b90c3a187c3e1802b003200b42288020805b003c213802c8043003c0fe84b90c3a1f0c01582fd0c3e1ef402184cb070607e43c640198972187c3de81450066147c01b8021003100de0f2800f000612e4314856106ea07f430e87c30056187c3de85f1009e0f5c20c801900aa025c0c482f51146057c029401983fa000c25c861d0f8600ac000827b02ae010c00c80c08067000c02781450066084c0664033800612e430e85f1009e00040a287f50426003c20c83d7028a000438e872502ae010c020844506ca040c23884d5080a0a2c0b981b7031500be0a28005042a00ba018c1610be900be0018145000a00040d38031001e1d3433c877f01e21a7c0178021006a00cc13684250bb2025c0f28037070a0e2c01e8039007e056c024822d08ea011a024c00f000217ac1168453008f15e41e6403985f222dc47887e10aca0ef401c80cf0a560aa201ec0970c7a18d42b087bd0ffe060415640378006003c121809705f2109413680010f1a100c2d985bd0b72) (ReplayFast.packedGroup 5 0xc002800f082e109401282150df223f4087878a802b000c00280090042000400980170e2a1c840d980c3048e13ec26586f90c5e23f40d38045014e1e2c0d18191028e065402d818d0032006c02e82950676007417c826701ae1f5c47983550ade0a2c2cc401380420014001800f048e001c0048423096a1874314861f0c4a1f0c2f885610ffe16bc00f86630dda03f40f2831f0052004c06d8015005722e40a880748053008400780070006001421184b50c5215840f2831f0cc6187431887c308b2114c38487e1090602b4311401f8006003c01080050012108c25a86250b5e18a42b0861d0c621f0c30f8001048e1c8400f802b005200540f388b5116e0c7c18c847908ea00b40af8075005e04ac16d83cf09d60ed406c831d074e145a017c00f000a108c25a86270bbe18742cf87cb006900b600784b50c52158430f87ff1166048c1f940158012007c014800f0042001421184b50c3a1f0c01586250b5e17c4123802d0062057c0b2812b023e1b8406d8013002900a6001800f0042001421184b50c3a1f0c01586270bbe18c4000824708b2114c45383710aea0f7411688b505ae0e6200fc003001e00840028009084612d431285af0c4e177c2ce86290ac21874318859f0f86091c00080290056034401881e7116a22dc18f831908f211d4019815f005e00d417c865f023a127c1d4801e806b001400180070dd201341d48763063602ba019c00f0006001421184b50c52158418f86270bbe187c3ff861d000e22cc22583ed07e6021c31183db0cbe09da018c003001e00840028009084612d430e87c3005618942d785f10c52091c01686e101fa004c017c00f02ca057c0018005084612d431285af0c4e177c31485030c3a1f0c00080fd01b6032400a8319010e0bfc27583c70a8613342c4402d801e12d430f87ff0c52158400080df11660fb418f822d010e0f6c2bb401f80c2007a014c003001e00840028009084612d431385df0c52158430e86310f86001c164845306e60e9c1be81330ffa122c08e812b023e00ac28d82d1063e077c1ed83e3070d00260028001001200d439081b28047001400083c9035a127c09583cf00521972010c21300a9007e00282f9001e0a9c09d829304d6016200bc00700021dfc08080310c81001e002832100120014003800f084612d4314861f0c4e140c3de85df002e007c0fe809700420e343fc87ef0616156413a80f70b2500860078007000a108c25a861f0f7a005c19080c30a3e00840a2809705ea194c31285af0c52140c01681370dfa000c003800f000a108c25a861d0c6222dc45a80510c4a16bc190814500020f3c45083988043)) (q (ReplayFast.packedGroup 3 0x1400084b30e4200341fb86128007001c00080030e6a00243a6872109b613ec0de81b9030e004412c40098416000c372826104be12e41ae861c8007082c000801503a6008400980170e2a002400c801508a2000c00d82150cf1000e001823b03ce0014007874703c618f417f85610ad605e200dc0010026005c38a800304760084004800511fa006400a818708a2079c00787210186091c003801b004a0be400e85570b2e175c2f3860d063e06b400f863d0ad600aa00fc003000a0be424b8475093e06b40038001116e150401183cf06e6039c16282fa803b000c3e18631117223c40b98471004d006e10a807c8033) (ReplayFast.packedGroup 0 0x18c007805f0006002c0038003126a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h84 h92 h122 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1363 u28 28) u59 59),Z2613,Z3806⟩,⟨(R u65 Z424 65),Z1753,Z2821,Z3939⟩,⟨(R u7 Z723 7),Z2033,Z3337,(R Z4052 u93 93)⟩,⟨(R u84 Z950 84),(R Z2299 u61 61),Z3616,(R Z4139 u127 127)⟩⟩,⟨⟨(R u65 Z69 65),(R u30 (R u26 Z1505 26) 30),Z2655,Z3860⟩,⟨Z479,Z1831,Z2907,(R Z3959 u127 127)⟩,⟨Z768,Z2117,Z3427,Z4069⟩,⟨(R Z1124 u94 94),(R u126 Z2374 126),Z3663,Z4158⟩⟩,⟨⟨(R u84 Z187 84),Z1571,(R u84 Z2689 84),Z3896⟩,⟨Z545,(R u37 Z1906 37),(R u92 Z3097 92),(R Z3979 u127 127)⟩,⟨Z800,Z2183,Z3495,Z4091⟩,⟨Z1182,Z2450,Z3719,Z1182⟩⟩,⟨⟨(R u7 Z339 7),(R u37 (R u1 Z1678 1) 37),(R Z2778 u62 62),Z3920⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u37 (R u7 Z1971 7) 37),(R u126 Z3306 126),(R Z4034 u93 93)⟩,⟨(R u26 Z881 26),Z2256,Z3570,Z4115⟩,⟨(R u84 Z1226 84),Z2544,Z3763,(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1393 u89 89) u123 123),(R (R Z2641 u113 113) u123 123),Z3824⟩,⟨Z444,Z1763,Z2859,Z3945⟩,⟨(R u71 Z739 71),Z2054,Z3352,(R Z4056 u93 93)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2336,Z3620,Z4143⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u30 (R u26 Z1512 26) 30),Z2664,Z3864⟩,⟨(R Z490 u90 90),(R Z1844 u44 44),Z2911,Z3965⟩,⟨Z775,(R (R Z2138 u44 44) u58 58),Z3434,Z4073⟩,⟨(R u7 Z1135 7),Z2388,Z3670,(R Z4164 u127 127)⟩⟩,⟨⟨(R Z296 u69 69),(R u30 Z1608 30),(R u37 Z2703 37),Z3902⟩,⟨(R (R Z569 u28 28) u44 44),(R u37 Z1913 37),(R u126 (R u125 Z3192 125) 126),Z4003⟩,⟨Z809,(R (R Z2194 u44 44) u59 59),Z3506,Z4095⟩,⟨Z1198,(R (R Z2461 u44 44) u64 64),Z3742,Z1198⟩⟩,⟨⟨(R u7 Z343 7),Z1723,(R u126 Z2796 126),Z3925⟩,⟨(R u30 Z668 30),(R u101 (R u71 Z1997 71) 101),Z3318,Z4038⟩,⟨(R u84 Z891 84),Z2261,Z3578,Z4122⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2560,Z3776,(R u57 (R u26 Z1244 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 (R u84 Z1429 84) 92),(R Z2645 u123 123),Z3828⟩,⟨Z453,Z1788,Z2869,Z3949⟩,⟨(R u71 Z746 71),Z2060,Z3384,(R Z4060 u93 93)⟩,⟨Z1038,(R Z2353 u62 62),Z3645,Z4148⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1557,(R u84 Z2677 84),Z3880⟩,⟨Z499,Z1867,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3970⟩,⟨Z779,(R (R Z2143 u44 44) u58 58),Z3443,(R Z4078 u127 127)⟩,⟨(R u7 Z1148 7),Z2404,Z3706,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z319 71),(R u92 Z1650 92),Z2753,(R Z3908 u93 93)⟩,⟨Z576,(R u101 Z1936 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4008⟩,⟨(R u1 Z827 1),(R (R Z2219 u105 105) u123 123),Z3547,(R Z4101 u127 127)⟩,⟨(R u84 Z1209 84),Z2483,Z3754,(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z368 71),Z1729,Z2806,Z3929⟩,⟨(R Z702 u94 94),Z2022,Z3323,Z4043⟩,⟨(R u84 Z906 84),Z2266,Z3598,(R Z4130 u127 127)⟩,⟨(R u57 Z1251 57),(R Z2566 u58 58),Z3784,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 (R Z1443 u90 90) 92),Z2649,Z3835⟩,⟨(R u26 Z459 26),Z1814,(R Z2881 u64 64),Z3954⟩,⟨Z758,(R u57 Z2076 57),Z3390,Z4065⟩,⟨(R u30 Z1085 30),(R u126 Z2369 126),Z3654,Z4153⟩⟩,⟨⟨Z159,Z1565,(R u84 Z2683 84),Z3884⟩,⟨Z519,(R u37 (R Z1888 u5 5) 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3974⟩,⟨Z788,(R (R Z2167 u105 105) u122 122),Z3467,Z4087⟩,⟨(R u71 Z1167 71),Z2435,Z3712,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z328 71),Z1659,Z2765,Z3913⟩,⟨Z618,(R u101 Z1940 101),(R u126 Z3302 126),Z4012⟩,⟨(R (R Z859 u89 89) u113 113),Z2251,Z3564,Z4109⟩,⟨(R u84 Z1220 84),(R u57 Z2493 57),Z3759,(R u84 Z1220 84)⟩⟩,⟨⟨(R u1 Z392 1),Z1735,Z2811,Z3933⟩,⟨(R u7 Z713 7),Z2028,Z3328,Z4047⟩,⟨Z935,Z2275,Z3604,Z4134⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z2591 u113 113) u122 122),Z3792,(R u30 (R u26 Z1305 26) 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1364 u28 28) u59 59),(R Z2615 u59 59),Z3816⟩,⟨(R (R Z436 u89 89) u105 105),Z1755,Z2829,Z3941⟩,⟨Z728,Z2034,Z3339,(R Z4053 u93 93)⟩,⟨(R u84 Z952 84),Z2329,Z3617,Z4140⟩⟩,⟨⟨(R u65 Z70 65),(R u30 (R u26 Z1506 26) 30),Z2658,Z3861⟩,⟨Z481,(R Z1839 u44 44),Z2908,Z3961⟩,⟨Z769,Z2122,Z3430,Z4070⟩,⟨(R Z1126 u94 94),(R u126 Z2375 126),Z3665,Z4159⟩⟩,⟨⟨Z290,Z1572,(R u84 Z2691 84),Z3897⟩,⟨Z546,(R u37 Z1907 37),(R (R Z3099 u122 122) u123 123),Z4000⟩,⟨Z803,Z2188,Z3500,Z4092⟩,⟨Z1186,(R (R Z2456 u44 44) u64 64),Z3722,Z1186⟩⟩,⟨⟨(R u7 Z340 7),(R u101 (R u65 Z1692 65) 101),(R u126 Z2790 126),Z3921⟩,⟨Z652,(R u37 (R u7 Z1973 7) 37),Z3310,Z4035⟩,⟨(R u26 Z882 26),Z2257,Z3572,Z4117⟩,⟨Z1228,Z2548,Z3764,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 (R u84 Z1425 84) 92),(R (R Z2642 u113 113) u123 123),Z3825⟩,⟨Z447,Z1765,Z2862,Z3946⟩,⟨(R u71 Z740 71),Z2056,Z3355,(R Z4057 u93 93)⟩,⟨(R u84 Z1019 84),Z2340,Z3632,Z4144⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u30 (R u26 Z1517 26) 30),Z2674,Z3866⟩,⟨Z493,Z1852,(R u57 Z2926 57),Z3966⟩,⟨Z776,(R (R Z2140 u44 44) u58 58),Z3436,Z4074⟩,⟨(R u7 Z1137 7),Z2389,Z3689,(R Z4166 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R u30 Z1609 30),(R u37 Z2712 37),Z3905⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 Z1932 101),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z4004⟩,⟨Z811,(R (R Z2195 u44 44) u59 59),Z3521,Z4096⟩,⟨Z1202,Z2478,Z3746,Z1202⟩⟩,⟨⟨(R u7 Z344 7),Z1724,(R u126 Z2797 126),Z3926⟩,⟨Z674,(R u101 (R u71 Z1999 71) 101),Z3319,Z4040⟩,⟨(R u84 Z894 84),Z2262,Z3579,Z4125⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z2562 u58 58),Z3778,(R u57 (R u26 Z1245 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u92 (R u84 Z1437 84) 92),(R (R Z2646 u113 113) u123 123),Z3829⟩,⟨(R u26 Z454 26),Z1791,Z2875,Z3950⟩,⟨(R u71 Z748 71),(R u57 Z2067 57),Z3385,(R Z4061 u93 93)⟩,⟨(R Z1046 u5 5),(R Z2354 u62 62),Z3647,Z4149⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1560,Z2679,Z3881⟩,⟨Z503,Z1868,Z3052,Z3971⟩,⟨Z780,Z2158,Z3445,Z4080⟩,⟨(R u7 Z1149 7),Z2408,Z3707,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u92 Z1651 92),Z2754,Z3909⟩,⟨Z579,(R u101 Z1937 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4009⟩,⟨Z833,(R (R Z2220 u105 105) u123 123),Z3550,(R Z4102 u127 127)⟩,⟨Z1212,Z2484,Z3755,Z1212⟩⟩,⟨⟨(R u71 Z369 71),Z1730,Z2807,Z3930⟩,⟨(R Z703 u94 94),Z2023,Z3324,Z4044⟩,⟨Z917,Z2267,Z3601,(R Z4131 u127 127)⟩,⟨(R u57 Z1253 57),(R Z2567 u58 58),Z3787,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u30 Z1449 30),Z2650,Z3854⟩,⟨(R u26 Z460 26),Z1817,(R Z2883 u64 64),Z3955⟩,⟨Z759,(R u57 Z2080 57),Z3401,Z4066⟩,⟨(R u30 Z1087 30),(R u126 Z2371 126),Z3656,Z4154⟩⟩,⟨⟨(R Z162 u20 20),Z1566,Z2684,Z3885⟩,⟨Z523,(R u101 Z1890 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3975⟩,⟨Z794,(R (R Z2168 u105 105) u122 122),Z3469,Z4088⟩,⟨(R u71 Z1169 71),Z2437,Z3713,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u37 (R u1 Z1666 1) 37),Z2766,Z3914⟩,⟨(R Z620 u5 5),(R u101 Z1941 101),(R u126 Z3303 126),Z4013⟩,⟨Z864,Z2252,Z3566,Z4110⟩,⟨(R u84 Z1221 84),(R u57 Z2497 57),Z3760,(R u84 Z1221 84)⟩⟩,⟨⟨(R u1 Z398 1),Z1749,Z2813,Z3934⟩,⟨(R u7 Z714 7),Z2029,Z3331,(R Z4049 u127 127)⟩,⟨(R Z940 u20 20),(R u37 Z2278 37),Z3613,Z4135⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z2592 u113 113) u122 122),Z3801,(R (R (R u26 Z1312 26) u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1365 u28 28) u59 59),(R Z2616 u59 59),Z3820⟩,⟨Z440,Z1758,Z2839,Z3943⟩,⟨(R u71 Z733 71),Z2049,Z3341,(R Z4054 u93 93)⟩,⟨(R u92 (R u84 Z998 84) 92),Z2330,Z3618,Z4141⟩⟩,⟨⟨(R u65 Z71 65),(R u30 Z1508 30),Z2659,Z3862⟩,⟨Z484,(R Z1840 u44 44),Z2909,Z3963⟩,⟨Z771,Z2126,Z3432,Z4071⟩,⟨(R Z1127 u94 94),Z2382,Z3666,(R Z4161 u127 127)⟩⟩,⟨⟨Z293,(R (R Z1605 u93 93) u127 127),(R u84 Z2692 84),Z3898⟩,⟨Z548,(R u37 Z1910 37),(R u126 (R u125 Z3186 125) 126),(R Z4001 u93 93)⟩,⟨Z804,(R (R Z2191 u44 44) u59 59),Z3501,Z4093⟩,⟨Z1191,(R (R Z2458 u44 44) u64 64),Z3733,Z1191⟩⟩,⟨⟨(R u7 Z341 7),(R u101 (R u65 Z1698 65) 101),(R u126 Z2793 126),Z3922⟩,⟨Z653,(R u37 (R u7 Z1974 7) 37),(R Z3315 u127 127),Z4036⟩,⟨(R u26 Z884 26),Z2258,Z3574,Z4118⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2551,Z3774,(R u57 (R u26 Z1239 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u92 Z1426 92),(R Z2643 u113 113),Z3826⟩,⟨(R u26 Z450 26),Z1773,Z2865,Z3947⟩,⟨(R u71 Z742 71),Z2057,Z3359,(R Z4058 u93 93)⟩,⟨Z1023,Z2342,Z3633,(R Z4146 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u30 Z1524 30) u62 62),Z2675,Z3868⟩,⟨Z496,Z1862,(R u57 Z2927 57),Z3967⟩,⟨Z777,(R (R Z2141 u44 44) u58 58),Z3437,Z4075⟩,⟨(R u7 Z1139 7),Z2392,Z3696,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z314 7),Z1614,(R u37 Z2716 37),Z3906⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 Z1933 101),Z3231,Z4005⟩,⟨(R u1 Z814 1),(R (R Z2217 u105 105) u123 123),Z3524,Z4097⟩,⟨(R Z1203 u20 20),Z2480,Z3750,(R Z1203 u20 20)⟩⟩,⟨⟨(R u71 Z361 71),Z1726,(R u126 Z2799 126),Z3927⟩,⟨(R Z699 u94 94),(R u101 (R u71 Z2000 71) 101),Z3321,Z4041⟩,⟨(R u84 Z902 84),Z2263,Z3589,Z4126⟩,⟨(R u57 Z1248 57),(R Z2563 u58 58),Z3780,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 (R u84 Z1438 84) 92),Z2647,Z3830⟩,⟨Z455,Z1799,Z2878,Z3952⟩,⟨(R u71 Z749 71),(R u57 Z2070 57),Z3386,(R Z4062 u93 93)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u126 Z2367 126),Z3651,Z4150⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1562,(R u84 Z2680 84),Z3882⟩,⟨Z509,Z1869,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3972⟩,⟨Z782,(R (R Z2164 u105 105) u122 122),Z3446,Z4085⟩,⟨(R u71 Z1158 71),(R (R Z2432 u109 109) u127 127),Z3708,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1652,Z2757,Z3910⟩,⟨Z594,(R u101 Z1938 101),(R (R Z3235 u61 61) u64 64),Z4010⟩,⟨(R u65 Z843 65),(R (R Z2222 u105 105) u123 123),Z3551,Z4107⟩,⟨Z1217,Z2487,Z3756,Z1217⟩⟩,⟨⟨Z387,Z1732,Z2808,Z3931⟩,⟨(R Z704 u94 94),Z2025,Z3325,Z4045⟩,⟨Z928,Z2270,Z3602,Z4132⟩,⟨(R u57 Z1254 57),(R (R Z2588 u113 113) u122 122),Z3789,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1473 u61 61),Z2652,Z3858⟩,⟨Z470,Z1818,(R Z2884 u64 64),Z3956⟩,⟨Z764,(R u57 Z2083 57),Z3424,Z4067⟩,⟨(R u30 Z1091 30),(R u126 Z2372 126),Z3658,Z4155⟩⟩,⟨⟨(R Z164 u20 20),Z1568,(R u84 Z2686 84),Z3886⟩,⟨Z526,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3976⟩,⟨Z796,(R Z2169 u122 122),Z3483,Z4089⟩,⟨(R u71 Z1171 71),Z2439,Z3715,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u1 Z1672 1) 37),Z2769,Z3915⟩,⟨(R Z621 u5 5),Z1957,(R u126 Z3304 126),Z4014⟩,⟨(R u26 Z869 26),Z2253,Z3568,Z4111⟩,⟨Z1223,Z2511,Z3761,Z1223⟩⟩,⟨⟨Z410,Z1750,Z2815,(R Z3937 u127 127)⟩,⟨(R u7 Z720 7),Z2030,Z3333,(R Z4050 u93 93)⟩,⟨(R u84 Z945 84),(R u37 Z2281 37),Z3614,Z4136⟩,⟨Z1341,(R Z2593 u122 122),Z3803,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1366 u28 28) u59 59),(R Z2618 u59 59),Z3823⟩,⟨(R u26 Z443 26),Z1761,(R (R Z2856 u117 117) u127 127),(R Z3944 u93 93)⟩,⟨(R u71 Z736 71),Z2051,Z3351,(R Z4055 u93 93)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2333,Z3619,Z4142⟩⟩,⟨⟨Z88,(R u30 (R u26 Z1511 26) 30),Z2661,Z3863⟩,⟨(R Z487 u90 90),(R Z1843 u44 44),Z2910,(R Z3964 u93 93)⟩,⟨Z773,Z2135,Z3433,Z4072⟩,⟨(R Z1128 u94 94),Z2385,Z3668,Z4162⟩⟩,⟨⟨(R Z295 u69 69),Z1606,(R u84 Z2693 84),Z3901⟩,⟨Z557,(R u37 Z1911 37),(R u126 (R u125 Z3187 125) 126),Z4002⟩,⟨Z806,(R (R Z2193 u44 44) u59 59),Z3505,Z4094⟩,⟨Z1197,(R (R Z2460 u44 44) u64 64),Z3735,Z1197⟩⟩,⟨⟨(R u7 Z342 7),Z1712,(R u126 Z2794 126),Z3924⟩,⟨Z656,(R u101 (R u71 Z1988 71) 101),Z3317,Z4037⟩,⟨(R Z887 u20 20),Z2260,Z3575,Z4121⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2557,Z3775,(R u57 (R u26 Z1242 26) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u92 (R u84 Z1428 84) 92),(R (R Z2644 u113 113) u123 123),Z3827⟩,⟨(R u26 Z452 26),Z1787,Z2866,Z3948⟩,⟨(R u71 Z745 71),Z2059,Z3382,(R Z4059 u93 93)⟩,⟨Z1030,Z2344,Z3644,Z4147⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1553,Z2676,Z3875⟩,⟨Z497,Z1865,(R u57 Z2928 57),Z3968⟩,⟨Z778,(R Z2142 u58 58),Z3439,Z4076⟩,⟨(R u7 Z1146 7),Z2394,Z3703,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1631 u28 28) u64 64),(R Z2722 u61 61),(R Z3907 u93 93)⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1934 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4007⟩,⟨(R u1 Z823 1),(R Z2218 u105 105),Z3545,Z4098⟩,⟨(R Z1205 u20 20),Z2482,Z3752,(R Z1205 u20 20)⟩⟩,⟨⟨(R u71 Z364 71),Z1728,(R Z2802 u117 117),Z3928⟩,⟨(R Z701 u94 94),Z2011,Z3322,Z4042⟩,⟨(R u84 Z903 84),Z2264,Z3593,Z4127⟩,⟨(R u57 Z1250 57),(R Z2565 u58 58),Z3783,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 (R u84 Z1440 84) 92),Z2648,Z3833⟩,⟨(R u26 Z456 26),Z1813,(R Z2880 u64 64),Z3953⟩,⟨(R u71 Z751 71),(R u57 Z2074 57),Z3388,(R (R Z4064 u93 93) u127 127)⟩,⟨Z1076,Z2368,Z3652,(R Z4152 u127 127)⟩⟩,⟨⟨Z141,Z1563,(R u84 Z2682 84),Z3883⟩,⟨Z515,(R u37 Z1875 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3973⟩,⟨Z787,(R (R Z2166 u105 105) u122 122),Z3458,Z4086⟩,⟨(R u71 Z1163 71),(R (R Z2434 u109 109) u127 127),Z3710,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1656 u94 94),Z2760,Z3912⟩,⟨Z599,(R u101 Z1939 101),(R u126 Z3301 126),Z4011⟩,⟨(R u65 Z849 65),Z2250,Z3563,Z4108⟩,⟨(R u84 Z1219 84),(R u57 Z2490 57),Z3758,(R u84 Z1219 84)⟩⟩,⟨⟨(R u1 Z389 1),Z1734,Z2810,Z3932⟩,⟨(R u7 Z710 7),Z2026,Z3327,Z4046⟩,⟨Z932,Z2274,Z3603,Z4133⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z2589 u113 113) u122 122),Z3791,(R u30 (R u26 Z1293 26) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u30 (R u26 Z1501 26) 30),Z2653,Z3859⟩,⟨Z473,Z1822,(R Z2885 u64 64),Z3957⟩,⟨Z765,Z2086,Z3425,Z4068⟩,⟨(R u30 Z1094 30),Z2373,Z3661,(R Z4157 u127 127)⟩⟩,⟨⟨(R u84 Z186 84),Z1569,(R u84 Z2688 84),Z3895⟩,⟨Z540,Z1905,(R u92 Z3096 92),Z3977⟩,⟨Z798,Z2170,Z3488,Z4090⟩,⟨(R u71 Z1174 71),Z2444,Z3716,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z335 7),(R u37 (R u1 Z1677 1) 37),Z2772,Z3916⟩,⟨(R Z625 u5 5),(R u37 (R u7 Z1962 7) 37),(R u126 Z3305 126),(R Z4016 u127 127)⟩,⟨(R u26 Z873 26),Z2254,Z3569,(R Z4113 u127 127)⟩,⟨Z1224,Z2541,Z3762,Z1224⟩⟩,⟨⟨(R u65 Z415 65),Z1752,Z2817,(R Z3938 u127 127)⟩,⟨(R u7 Z722 7),Z2031,Z3335,(R Z4051 u93 93)⟩,⟨(R u84 Z947 84),(R u37 Z2291 37),Z3615,Z4137⟩,⟨Z1353,Z2594,Z3805,Z1353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
