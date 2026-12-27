import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2479494 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 10469408796) (lf 286739) (lf 286739)) (lf 11068262641749675245580) (lf 6107619411) (lf 679987)) (node (node (lf 1302663) (lf 123157785346106) (lf 1302663) (lf 1302663)) (lf 1499191) (lf 123709890978005) (lf 3482023)) (node (node (lf 84122774184073) (lf 131955623329876) (lf 84122774184073) (lf 84122774184073)) (lf 106115691372703) (lf 130307497435301) (lf 3440973)) (node (lf 3422871587) (lf 12101532526851584983048) (lf 59930162339885) (lf 3187075))) (node (node (node (lf 4630814725) (lf 102266124582956) (lf 4630814725) (lf 4630814725)) (lf 7449468971) (lf 990910679573102740) (lf 8523833403)) (node (node (lf 1543675923) (lf 131954281152576) (lf 1543675923) (lf 1543675923)) (lf 532535) (lf 8265136760400524181660) (lf 3211543)) (node (node (lf 120409073868947) (lf 139653278580836) (lf 120409073868947) (lf 120409073868947)) (lf 175926223028272) (lf 1071984270166769830) (lf 3490135)) (node (lf 15369281699) (lf 1695949) (lf 139104127393965) (lf 10200743943))) (node (node (node (lf 1237127) (lf 647220) (lf 1237127) (lf 1237127)) (lf 62125695688749) (lf 123709622395033) (lf 2089087)) (node (node (lf 46731190542357) (lf 16107724912) (lf 46731190542357) (lf 46731190542357)) (lf 106115557187757) (lf 140202833862871) (lf 3326257)) (node (lf 8117414155484147122316) (lf 55531042054213) (lf 16175145191) (lf 3539301)) (node (lf 8486322024707295297670) (lf 14027432133) (lf 132507192090799) (lf 1695879))) (node (node (node (lf 24740957921293) (lf 13893025846) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607917) (lf 68725987057755) (lf 141304224686273)) (node (node (lf 1237015) (lf 15033172047) (lf 1237015) (lf 1237015)) (lf 69823350956087) (lf 17248821469) (lf 3195205)) (node (lf 12953313433) (lf 7822338331541218279556) (lf 130857723322538) (lf 3375473)) (node (lf 129204361732267) (lf 53331750395977) (lf 141303419363561) (lf 100065759117336)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 103915728511147) (lf 46734814781461) (lf 2089143)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 4228309015) (lf 121510733455517) (lf 3383707)) (node (node (lf 14563877013) (lf 125358687682646) (lf 14563877013) (lf 14563877013)) (lf 105015911309487) (lf 129757741613220) (lf 3227987)) (node (lf 11476983971) (lf 119310502109321) (lf 132507057873125) (lf 3416479))) (node (node (node (lf 13221568645) (lf 116559775957036) (lf 13221568645) (lf 13221568645)) (lf 11879702699) (lf 1540278906820018198) (lf 1711436586065690716)) (node (node (lf 3422740499) (lf 13423370312) (lf 3422740499) (lf 3422740499)) (lf 434201) (lf 1826911) (lf 3522851)) (node (node (lf 1286173) (lf 139654083887216) (lf 1286173) (lf 1286173)) (lf 12953559217) (lf 57731273498697) (lf 3318163)) (node (lf 1026915284114751620) (lf 1794255) (lf 1957999) (lf 1105972))) (node (node (node (lf 13745036271621) (lf 15033172020) (lf 13745036271621) (lf 13745036271621)) (lf 11215908654132681342992) (lf 1794139) (lf 1720444884832075870)) (node (node (lf 46732801122309) (lf 17047249022) (lf 46732801122309) (lf 46732801122309)) (lf 139100906021037) (lf 1843297) (lf 3473717)) (node (lf 4228112407) (lf 55531042021381) (lf 15638241481) (lf 3457383)) (node (lf 11879620745) (lf 15906480325) (lf 9372026984762365821102) (lf 15033171975))) (node (node (node (lf 95118293082253) (lf 125356540198966) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607889) (lf 68725718605853) (lf 1157564759124213952)) (node (node (lf 84022336846697872777953286) (lf 15435874383) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 69823216705591) (lf 6913040483) (lf 3227975)) (node (lf 12953297049) (lf 56630687899719) (lf 62129722712109) (lf 3482023)) (node (lf 102816082649251) (lf 62128917192721) (lf 132507057660081) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 6936768500368374268044) (lf 12544200348022960848916) (lf 139653413519542)) (node (node (lf 10035389090457605734408) (lf 109964048269376) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12819292327) (lf 123709890928797) (lf 3211535)) (node (node (lf 17044376608787) (lf 139652339056726) (lf 17044376608787) (lf 17044376608787)) (lf 140200551866527) (lf 61029942616135) (lf 3424597)) (node (lf 55528357404707) (lf 8560226109437932765320) (lf 139104127639725) (lf 3539325))) (node (node (node (lf 13221798021) (lf 131952938975276) (lf 13221798021) (lf 13221798021)) (lf 12819226795) (lf 123709622509781) (lf 208915598770268)) (node (node (lf 10403111059) (lf 14228676692) (lf 10403111059) (lf 10403111059)) (lf 11585104751532957909018) (lf 69825498701911) (lf 3211559)) (node (lf 10478164980977407000588) (lf 581699) (lf 7584161893) (lf 3440993)) (node (lf 10846928735012479320070) (lf 1925339) (lf 62129856897071) (lf 12483354682))) (node (node (node (lf 9731907717) (lf 16912449588) (lf 9731907717) (lf 9731907717)) (lf 106114751783085) (lf 8255168603) (lf 17114718399)) (node (node (lf 117108525670547) (lf 123158724870216) (lf 117108525670547) (lf 117108525670547)) (lf 139101174472861) (lf 193520556818524) (lf 3359035)) (node (lf 1302679) (lf 117111747322053) (lf 7449976939) (lf 3457387)) (node (lf 127554490237064) (lf 647239) (lf 13577312605488510992464) (lf 15436144742))) (node (node (node (lf 253969) (lf 139650191573046) (lf 253969) (lf 253969)) (lf 3557187603) (lf 68725987057741) (lf 3227907)) (node (node (lf 100615985504407) (lf 16912449615) (lf 100615985504407) (lf 100615985504407)) (lf 69823216672799) (lf 6913024035) (lf 3457353)) (node (lf 12953264273) (lf 127008023060679) (lf 68727060930661) (lf 3252619)) (node (lf 1053937981860438178) (lf 132506252353737) (lf 9445818464107209818288) (lf 116558433779736)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 120960776315076) (lf 8389615707)) (node (node (lf 14026940553) (lf 117660629778496) (lf 14026940553) (lf 14026940553)) (lf 4362526773) (lf 121510330736797) (lf 3326223)) (node (node (lf 87421711769747) (lf 138553498501216) (lf 87421711769747) (lf 87421711769747)) (lf 9371810785588751483038) (lf 13208337187768711561254) (lf 3359063)) (node (lf 55528357404677) (lf 647245) (lf 139104396091565) (lf 3441023))) (node (node (node (lf 188423) (lf 12885426228) (lf 188423) (lf 188423)) (lf 16040583343) (lf 119311441666201) (lf 140754468831420)) (node (node (lf 46731190509587) (lf 15033983072) (lf 46731190509587) (lf 46731190509587)) (lf 104466222637210) (lf 69825364418591) (lf 3309867)) (node (lf 12684861595) (lf 1630403) (lf 132506789404901) (lf 3391845)) (node (lf 12282355879) (lf 6241787981) (lf 110620845065368920025317422) (lf 1597575))) (node (node (node (lf 10268844169) (lf 12214362166) (lf 10268844169) (lf 10268844169)) (lf 12953460909) (lf 14967070875) (lf 141304359002305)) (node (node (lf 117108525670533) (lf 138551887888456) (lf 117108525670533) (lf 117108525670533)) (lf 1135012671898615964) (lf 123710025212113) (lf 3350935)) (node (lf 12819095707) (lf 117111478853765) (lf 7449960491) (lf 3244399)) (node (lf 32438613270563) (lf 1695943) (lf 13577312604388730732592) (lf 17046757502))) (node (node (node (lf 9961593105864873607174) (lf 12482895930) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187621) (lf 51132995575837) (lf 3326211)) (node (node (lf 7896026205551422750854) (lf 117661971955796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115691405487) (lf 13134568226422340206660) (lf 3244363)) (node (lf 864778000343957648) (lf 1646665) (lf 68727060930605) (lf 3449251)) (node (lf 1417261) (lf 8855446076609906966672) (lf 1007699) (lf 126454038577176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100066027552796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11068532859376786292772) (lf 5839151123) (lf 1666398938913718322)) (node (node (lf 1433735) (lf 125356808634426) (lf 1433735) (lf 1433735)) (lf 4228309043) (lf 139103322218715) (lf 3514795)) (node (node (lf 10268893321) (lf 138552693194836) (lf 10268893321) (lf 10268893321)) (lf 140200686117047) (lf 129757943210180) (lf 3457357)) (node (lf 87650737709102135901454371) (lf 12101532530700077023240) (lf 68726792233005) (lf 3219847))) (node (node (node (lf 78582687194285503361908741) (lf 105564659515436) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228243495) (lf 1761367) (lf 8255266875)) (node (node (lf 1812111379) (lf 138551351017536) (lf 1812111379) (lf 1812111379)) (lf 450585) (lf 9298167940976811344028) (lf 3227927)) (node (node (lf 837756402579759250) (lf 131956831289446) (lf 837756402579759250) (lf 837756402579759250)) (lf 12953575613) (lf 1908841) (lf 3359067)) (node (lf 11611185285) (lf 1679555) (lf 9298240007368016167116) (lf 10201653272))) (node (node (node (lf 1368199) (lf 1695796) (lf 1368199) (lf 1368199)) (lf 35737416605713) (lf 1008925627905638600) (lf 69827243663455)) (node (node (lf 29139004465157) (lf 16912449603) (lf 29139004465157) (lf 29139004465157)) (lf 106115557187741) (lf 140202833862815) (lf 3375413)) (node (lf 1302559) (lf 46734143692805) (lf 15638257865) (lf 3359079)) (node (lf 11879637157) (lf 14832771277) (lf 132507192058031) (lf 14228185172))) (node (node (node (lf 24740957888517) (lf 116560447045686) (lf 24740957888517) (lf 24740957888517)) (lf 12953460881) (lf 53332555816989) (lf 141304224555201)) (node (node (lf 47832447000599) (lf 15034081376) (lf 47832447000599) (lf 47832447000599)) (lf 69823350956079) (lf 15101272273) (lf 3227973)) (node (lf 15100797081) (lf 8412634141899923931268) (lf 1941613) (lf 3408241)) (node (lf 102815948431523) (lf 62128917192781) (lf 141303419363505) (lf 102264782405656)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 95119232770189) (lf 1531274456545771588) (lf 1892567)) (node (node (lf 3288473609) (lf 139650460008506) (lf 3288473609) (lf 3288473609)) (lf 3691307031) (lf 139103053766813) (lf 3293449)) (node (node (lf 14563877001) (lf 126458199326806) (lf 14563877001) (lf 14563877001)) (lf 105015911309471) (lf 1062977070777794724) (lf 3277139)) (node (lf 93469629776035) (lf 128107668906121) (lf 139104396091627) (lf 3441021))) (node (node (node (lf 11074117765) (lf 117659287601196) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 1540282755446259734) (lf 208915598884972)) (node (node (lf 5570256915) (lf 647235) (lf 5570256915) (lf 5570256915)) (lf 532505) (lf 53332690034775) (lf 3178789)) (node (node (lf 15944730714125) (lf 139654889193596) (lf 15944730714125) (lf 15944730714125)) (lf 17248559281) (lf 7584161895) (lf 3342687)) (node (lf 1368103) (lf 1925327) (lf 62129856929895) (lf 12214255623))) (node (node (node (lf 40133852209157) (lf 15301640244) (lf 40133852209157) (lf 40133852209157)) (lf 11216124835161333678124) (lf 6376104027) (lf 1720444884832075838)) (node (node (lf 83417800140907063963435012) (lf 13893173320) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 139100906021021) (lf 53332690051153) (lf 3506485)) (node (lf 6375596055) (lf 97926090784102505085681668) (lf 16175145161) (lf 3506535)) (node (lf 15637815461) (lf 15906611405) (lf 9372022478413690945710) (lf 15033491552))) (node (node (node (lf 112711552966797) (lf 126456051843126) (lf 112711552966797) (lf 112711552966797)) (lf 3691421747) (lf 53332555767885) (lf 1157564758318907584)) (node (node (lf 87421443301523) (lf 15436734566) (lf 87421443301523) (lf 87421443301523)) (lf 69823216705583) (lf 7181475939) (lf 3293511)) (node (lf 15100780697) (lf 98530627489893313900199942) (lf 68726792478821) (lf 3359091)) (node (lf 129204361715875) (lf 101553310987325458780586000) (lf 9445818464107210014928) (lf 109961363914776)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 8707709976289488486564) (lf 1531274456545656852) (lf 3080296)) (node (node (lf 9731940489) (lf 12885549120) (lf 9731940489) (lf 9731940489)) (lf 12819292311) (lf 139103322218701) (lf 3244303)) (node (node (lf 32437673631771) (lf 125359358771296) (lf 32437673631771) (lf 32437673631771)) (lf 140200551833775) (lf 61029808365639) (lf 3473749)) (node (lf 55528894275619) (lf 8560262138234951729288) (lf 139104396091621) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 139649520484396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452267) (lf 119311441764553) (lf 141304224653533)) (node (node (lf 84672462880915) (lf 14362001475) (lf 84672462880915) (lf 84672462880915)) (lf 11585104749883086422042) (lf 53332690001951) (lf 3227943)) (node (lf 1279072873654419468) (lf 680003) (lf 62129454227529) (lf 3490145)) (node (lf 11745419427) (lf 1053962173398220994) (lf 69826572574767) (lf 12885426183))) (node (node (node (lf 10268778629) (lf 17046683700) (lf 10268778629) (lf 10268778629)) (lf 12953460911) (lf 6376087579) (lf 1153061708313116862)) (node (node (lf 86321931657349) (lf 125357748158536) (lf 86321931657349) (lf 86321931657349)) (lf 139100905906333) (lf 193520556818512) (lf 3211583)) (node (lf 1564831) (lf 125907840344261) (lf 7315742763) (lf 3195245)) (node (lf 127555161342088) (lf 778319) (lf 13577312605488510992432) (lf 16107233392))) (node (node (node (lf 385041) (lf 105565599039546) (lf 385041) (lf 385041)) (lf 3959873587) (lf 53332555702301) (lf 3252619)) (node (node (lf 118209782161559) (lf 16913129596) (lf 118209782161559) (lf 118209782161559)) (lf 96111964126363120197550110) (lf 1876069) (lf 3490121)) (node (lf 15100747921) (lf 7896134315035445444742) (lf 62129722662989) (lf 3375481)) (node (lf 1053944579064430763) (lf 132505178546321) (lf 9445818464106941382832) (lf 117657945423896)))) (node (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 120960776315028) (lf 8389615675)) (node (node (lf 1450129) (lf 123158187999296) (lf 1450129) (lf 1450129)) (lf 3691421721) (lf 139103053717661) (lf 3440913)) (node (node (lf 102815008792731) (lf 139653010145376) (lf 102815008792731) (lf 102815008792731)) (lf 9371810785588483047582) (lf 13208364209916567142438) (lf 3408215)) (node (lf 55528894275589) (lf 876623) (lf 132507057627309) (lf 3473791))) (node (node (node (lf 319495) (lf 548916) (lf 319495) (lf 319495)) (lf 8781505959783715651750) (lf 123709622493385) (lf 140754468700348)) (node (node (lf 46732801122323) (lf 15302418532) (lf 46732801122323) (lf 46732801122323)) (lf 855787295844155546) (lf 105784551419033653416149022) (lf 3522861)) (node (lf 14832345243) (lf 1613893) (lf 128108608659657) (lf 3424613)) (node (lf 15503581351) (lf 6241755205) (lf 110621361578709332567638062) (lf 13422878792))) (node (node (node (lf 13490069641) (lf 13087719478) (lf 13490069641) (lf 13490069641)) (lf 11879686289) (lf 122060556427418) (lf 141304358904033)) (node (node (lf 702645114753925252) (lf 139651399532616) (lf 702645114753925252) (lf 702645114753925252)) (lf 1564735) (lf 15101321437) (lf 3522881)) (node (lf 14966579355) (lf 125907571875973) (lf 109412288176133265261609002) (lf 3285391)) (node (lf 58827831877675) (lf 1827023) (lf 132507192107241) (lf 85772107743256))) (node (node (node (lf 1187975) (lf 13893058618) (lf 1187975) (lf 1187975)) (lf 3557187605) (lf 68725718556701) (lf 3350935)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 106115691405471) (lf 13134568226422340206628) (lf 3260747)) (node (lf 1335331) (lf 44535120453701) (lf 62129722466349) (lf 3473785)) (node (lf 26941055082509) (lf 5839167571) (lf 1007667) (lf 131951596797976))))) (node (node (node (node (node (lf 1106053) (lf 102265050841116) (lf 1106053) (lf 1106053)) (lf 11068532859376786292748) (lf 102157552558725185994768402) (lf 2089191)) (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 3691405351) (lf 123709890977949) (lf 3522821)) (node (node (lf 14563877015) (lf 139652204838996) (lf 14563877015) (lf 14563877015)) (lf 140200686117039) (lf 129757943210148) (lf 3244369)) (node (lf 11208532131) (lf 12101532530700077006856) (lf 110016382146554406048989228) (lf 3375485))) (node (node (node (lf 10000343173) (lf 109962706092076) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 1540282755446358086) (lf 8255135803)) (node (node (lf 3422724115) (lf 139650862661696) (lf 3422724115) (lf 3422724115)) (lf 4362510361) (lf 9298154428528259072156) (lf 3522841)) (node (node (lf 981871590655615122) (lf 138553901154406) (lf 981871590655615122) (lf 981871590655615122)) (lf 141300197744817) (lf 62129454243941) (lf 3277149)) (node (lf 15369347237) (lf 1794253) (lf 8855504637150434525356) (lf 10470088732))) (node (node (node (lf 1630343) (lf 14227767348) (lf 1630343) (lf 1630343)) (lf 62126769446957) (lf 1008925627905638552) (lf 69827243663423)) (node (node (lf 46731190509573) (lf 16913031292) (lf 46731190509573) (lf 46731190509573)) (lf 139101174472891) (lf 8265145767599913156766) (lf 3391797)) (node (lf 4228112411) (lf 55530236715013) (lf 132506789388489) (lf 3408231)) (node (lf 11208532105) (lf 15906513101) (lf 140203907735727) (lf 14362001415))) (node (node (node (lf 42334217805837) (lf 117659958689846) (lf 42334217805837) (lf 42334217805837)) (lf 16174817457) (lf 68725718605909) (lf 141303419248833)) (node (node (lf 47832446984211) (lf 15301640271) (lf 47832446984211) (lf 47832446984211)) (lf 69823350956063) (lf 17248821457) (lf 3162439)) (node (lf 15101075615) (lf 8412670172895966150788) (lf 62129722712165) (lf 3441009)) (node (lf 129204227498147) (lf 62128917192777) (lf 141303419347177) (lf 105563317338136)))) (node (node (node (node (lf 1204359) (lf 10469629980) (lf 1204359) (lf 1204359)) (lf 130304812884133) (lf 1531274456545771540) (lf 1892535)) (node (node (lf 5435957257) (lf 12885450816) (lf 5435957257) (lf 5435957257)) (lf 34638307581975) (lf 123709890928845) (lf 3326217)) (node (node (lf 972861642219094152) (lf 131955757547606) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200551866551) (lf 1892455) (lf 3375445)) (node (lf 1351717) (lf 8560262142083443769540) (lf 132507057873069) (lf 3473789))) (node (node (node (lf 11074183301) (lf 123156845821996) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 122609976533143) (lf 208915598884956)) (node (node (lf 10134659219) (lf 1597519) (lf 10134659219) (lf 10134659219)) (lf 1531963) (lf 69825498701915) (lf 3309861)) (node (lf 1279038238836817932) (lf 1153027620231151792) (lf 62129454243913) (lf 3375457)) (node (lf 56628540137507) (lf 1794243) (lf 69826572574827) (lf 12214919222))) (node (node (node (lf 40133852274697) (lf 15435874356) (lf 40133852274697) (lf 40133852274697)) (lf 11216124835161333678096) (lf 6241869907) (lf 1720444884831944766)) (node (node (lf 86321931657363) (lf 116561655005256) (lf 86321931657363) (lf 86321931657363)) (lf 106115557073053) (lf 1585320401457348688) (lf 3522869)) (node (lf 6375858207) (lf 97926681079912863791333380) (lf 1080992019110461640) (lf 3359083)) (node (lf 96768164659336) (lf 14832738445) (lf 1974385) (lf 15301927012))) (node (node (node (lf 918820095555379332) (lf 131953610063926) (lf 918820095555379332) (lf 918820095555379332)) (lf 3959857203) (lf 68725987057749) (lf 3187075)) (node (node (lf 100615582834835) (lf 16107044943) (lf 100615582834835) (lf 100615582834835)) (lf 69823216705567) (lf 6778806307) (lf 3342663)) (node (lf 12953297041) (lf 98531217785703672605851654) (lf 59930565189677) (lf 3391859)) (node (lf 129205167055019) (lf 101553901350691461298487312) (lf 9445818464107210014896) (lf 10201194520)))) (node (node (node (node (lf 1597603) (lf 126454307012636) (lf 1597603) (lf 1597603)) (lf 8707709976289488486540) (lf 121510599237829) (lf 8523849851)) (node (node (lf 1187981) (lf 13893107776) (lf 1187981) (lf 1187981)) (lf 12282290327) (lf 139103322218653) (lf 3260687)) (node (node (lf 32437539397651) (lf 126458870415456) (lf 32437539397651) (lf 32437539397651)) (lf 140200551833759) (lf 13208364209916567371846) (lf 3490133)) (node (lf 29140078338053) (lf 8560262142083443769480) (lf 132507057823917) (lf 3383707))) (node (node (node (lf 1105927) (lf 12214255668) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 119311441764505) (lf 139104127525053)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 105016045559963) (lf 69825498701855) (lf 3309863)) (node (lf 10537361557) (lf 811075) (lf 7047258185) (lf 3514795)) (node (lf 12282290339) (lf 1679437) (lf 69826438324327) (lf 12886007872))) (node (node (node (lf 110511187370117) (lf 102266795671606) (lf 110511187370117) (lf 110511187370117)) (lf 16174686383) (lf 104576584825608357357961242) (lf 141304359002353)) (node (node (lf 117108525703317) (lf 126457259802696) (lf 117108525703317) (lf 117108525703317)) (lf 864795044787617948) (lf 193520556802128) (lf 3244351)) (node (lf 1826975) (lf 112713432342661) (lf 7449960547) (lf 3309933)) (node (lf 127555161325704) (lf 909391) (lf 13577312605488510795824) (lf 16912539772))) (node (node (node (lf 647185) (lf 12482797626) (lf 647185) (lf 647185)) (lf 3959840803) (lf 68725987057693) (lf 3285391)) (node (node (lf 100615985488019) (lf 17046683727) (lf 100615985488019) (lf 100615985488019)) (lf 96114251527134608588390430) (lf 57731139264581) (lf 3162443)) (node (lf 15101075609) (lf 8486430125394151096454) (lf 62129722662957) (lf 3408249)) (node (lf 1053944578930204834) (lf 132506252353681) (lf 9445818463007429755056) (lf 123155503644696)))) (node (node (node (node (lf 2483200005) (lf 11543150636) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 118761551593620) (lf 8523833451)) (node (node (lf 14027202705) (lf 125357211287616) (lf 14027202705) (lf 14027202705)) (lf 450613) (lf 139103053652125) (lf 3490065)) (node (node (lf 120409073885339) (lf 126459138850916) (lf 120409073885339) (lf 120409073885339)) (lf 1581121) (lf 16040911047) (lf 3424599)) (node (lf 10773132750418740527108) (lf 876635) (lf 139104127590605) (lf 3506559))) (node (node (node (lf 581639) (lf 1597492) (lf 581639) (lf 581639)) (lf 1450033) (lf 123709622493337) (lf 139104060407996)) (node (node (lf 15944596496389) (lf 15435874371) (lf 15944596496389) (lf 15944596496389)) (lf 103366643761306) (lf 105785658223678075989245982) (lf 3178801)) (node (lf 12684861589) (lf 46734412161093) (lf 15638257893) (lf 3457381)) (node (lf 15503646887) (lf 7315628109) (lf 132507192090855) (lf 647175))) (node (node (node (lf 13490135177) (lf 109963377180726) (lf 13490135177) (lf 13490135177)) (lf 16174686381) (lf 1810525) (lf 141304358904001)) (node (node (lf 954848893111279762) (lf 14228774996) (lf 954848893111279762) (lf 954848893111279762)) (lf 69823350956091) (lf 15101305049) (lf 3547567)) (node (lf 10671595673) (lf 125908377247941) (lf 16040960235) (lf 3309935)) (node (lf 10994736874783114616866) (lf 1958095) (lf 132507192107217) (lf 94568200896536))) (node (node (node (lf 1302673) (lf 116560715481146) (lf 1302673) (lf 1302673)) (lf 3557072917) (lf 68725718491165) (lf 3416479)) (node (node (lf 1261021641035644936) (lf 125358553464916) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 140200686117051) (lf 13134550210374361710628) (lf 3293515)) (node (lf 2617548835) (lf 40136939708425) (lf 68726792429645) (lf 3506553)) (node (lf 59926672416805) (lf 6107603027) (lf 811091) (lf 138548666662936))))) (node (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (lf 11068532857727317475340) (lf 1744981) (lf 2089175)) (node (node (lf 927837191354318982) (lf 131953878499386) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405335) (lf 139103053766869) (lf 3547567)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 140200686117023) (lf 127558718357668) (lf 3342673)) (node (lf 11476967587) (lf 114912455614601) (lf 110016824868412175078228012) (lf 3391869))) (node (node (node (lf 11074084997) (lf 13892943916) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 1540282755446358038) (lf 2072701)) (node (node (lf 5570207763) (lf 13422362691) (lf 5570207763) (lf 5570207763)) (lf 532533) (lf 9298167940976408625308) (lf 3522845)) (node (node (lf 981886983952629915) (lf 139653412798566) (lf 981886983952629915) (lf 981886983952629915)) (lf 17248559295) (lf 7047274597) (lf 3277151)) (node (lf 15369281669) (lf 1925325) (lf 9298226494919463764140) (lf 425991))) (node (node (node (lf 1122313) (lf 14362001460) (lf 1122313) (lf 1122313)) (lf 62125695672337) (lf 977398781112287384) (lf 69826438225983)) (node (node (lf 46732801187861) (lf 17046683715) (lf 46732801187861) (lf 46732801187861)) (lf 103916399599773) (lf 9371954918370892693662) (lf 3424565)) (node (lf 6375596059) (lf 55531042086981) (lf 16175145189) (lf 3424615)) (node (lf 15637733541) (lf 14832738501) (lf 9372026984762366017742) (lf 14362402902))) (node (node (node (lf 9887797121271134789636) (lf 123157516910646) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16174686353) (lf 51133398294557) (lf 1157564759124345056)) (node (node (lf 47832447049751) (lf 15302516836) (lf 47832447049751) (lf 47832447049751)) (lf 34638576148511) (lf 9445746397716005191888) (lf 3211591)) (node (lf 10537345169) (lf 1630279) (lf 68727060930667) (lf 3457393)) (node (lf 129205167038635) (lf 53331750363153) (lf 141303419347121) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 13892812828) (lf 1335431) (lf 1335431)) (lf 130303739076749) (lf 1531270608053633044) (lf 1761463)) (node (node (lf 5436219409) (lf 13087801408) (lf 5436219409) (lf 5436219409)) (lf 11437260579116744491030) (lf 139103322218709) (lf 3178765)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 140200551866543) (lf 57731273482311) (lf 3391829)) (node (lf 29140078338083) (lf 7969930299079227113608) (lf 139104127639781) (lf 3506557))) (node (node (node (lf 13221666949) (lf 126455380754476) (lf 13221666949) (lf 13221666949)) (lf 11745452199) (lf 999917878962077846) (lf 1711436586065690716)) (node (node (lf 10403094675) (lf 14227767363) (lf 10403094675) (lf 10403094675)) (lf 11585104751532957909034) (lf 53332690034719) (lf 3162407)) (node (lf 1279072873654468620) (lf 565315) (lf 7047274569) (lf 3408225)) (node (lf 56628540203047) (lf 1925315) (lf 69826572574823) (lf 12482723847))) (node (node (node (lf 9739988966106397196292) (lf 16107044916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879702701) (lf 8255152219) (lf 1720444884026638398)) (node (node (lf 117108257235091) (lf 117661166649416) (lf 117108257235091) (lf 117108257235091)) (lf 139101174472877) (lf 1585320401457348688) (lf 3359031)) (node (lf 1302683) (lf 97926681115943859833552900) (lf 1925227) (lf 3441003)) (node (lf 127555161342116) (lf 663631) (lf 62129856913489) (lf 15435874311))) (node (node (node (lf 918828892453732493) (lf 138550679928886) (lf 918828892453732493) (lf 918828892453732493)) (lf 3557187619) (lf 53332555767837) (lf 3195139)) (node (node (lf 118207768879251) (lf 16107823216) (lf 118207768879251) (lf 118207768879251)) (lf 69823216672815) (lf 7181492323) (lf 3408201)) (node (lf 15101075613) (lf 98531217821735768159698950) (lf 68726792478765) (lf 3506547)) (node (lf 837765199746654370) (lf 132506252353741) (lf 8892402629997261095088) (lf 13892780056)))) (node (node (node (node (lf 873787397950718084) (lf 131951865233436) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488437388) (lf 121510330671253) (lf 8389615723)) (node (node (lf 1187977) (lf 116561118134336) (lf 1187977) (lf 1187977)) (lf 104465886920854) (lf 139103053717709) (lf 3293455)) (node (node (lf 50031738724379) (lf 131956428636256) (lf 50031738724379) (lf 50031738724379)) (lf 7084410014100092207262) (lf 13208364209916567371814) (lf 3539285)) (node (lf 55528894341157) (lf 8560262142083443753096) (lf 139104396091597) (lf 3408255))) (node (node (node (lf 73735) (lf 12482723892) (lf 73735) (lf 73735)) (lf 16040452263) (lf 123709622509769) (lf 140754468831452)) (node (node (lf 29139004465171) (lf 15033172035) (lf 29139004465171) (lf 29139004465171)) (lf 104466222637226) (lf 69825364451415) (lf 3326247)) (node (lf 10537361549) (lf 1614019) (lf 7584161865) (lf 3375461)) (node (lf 15503515811) (lf 5436448837) (lf 69826438291503) (lf 1105987))) (node (node (node (lf 13490004101) (lf 105565330604086) (lf 13490004101) (lf 13490004101)) (lf 132504104607919) (lf 14832853147) (lf 141304359002337)) (node (node (lf 117108257235077) (lf 131954818023496) (lf 117108257235077) (lf 117108257235077)) (lf 1135011022429847708) (lf 123710025212121) (lf 3277119)) (node (lf 10671579287) (lf 125908377215173) (lf 8255299691) (lf 3211631)) (node (lf 1400875) (lf 1712335) (lf 13577312605488242360368) (lf 17046683655))) (node (node (node (lf 647215) (lf 109963645616186) (lf 647215) (lf 647215)) (lf 3959840787) (lf 68725718556749) (lf 3293443)) (node (node (lf 7895918115861830975622) (lf 17047347326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115691405495) (lf 59930162274341) (lf 3195211)) (node (lf 15101075601) (lf 8486466157489704943750) (lf 68727060930637) (lf 3424633)) (node (lf 1053944579064422562) (lf 8265082710607389065360) (lf 1007715) (lf 125354526933016)))) (node (node (node (node (lf 4630683653) (lf 100067101294636) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 120960574849172) (lf 8523833435)) (node (node (lf 1204243) (lf 126456722931776) (lf 1204243) (lf 1204243)) (lf 4362526745) (lf 9298167940976811344076) (lf 3195157)) (node (node (lf 102815008776339) (lf 131956697071716) (lf 102815008776339) (lf 102815008776339)) (lf 4362592305) (lf 131407143297191) (lf 3473751)) (node (lf 11611185315) (lf 12175328519692063703106) (lf 139104127590573) (lf 3539327))) (node (node (node (lf 1122439) (lf 13422362676) (lf 1122439) (lf 1122439)) (lf 35737416622125) (lf 119311307448473) (lf 1153060608667254972)) (node (node (lf 29139004497941) (lf 15436636262) (lf 29139004497941) (lf 29139004497941)) (lf 104466155389082) (lf 140202833862875) (lf 3309873)) (node (lf 14832607389) (lf 55530505183301) (lf 132506789404873) (lf 3506533)) (node (lf 100617059360931) (lf 100344827939109294114897932) (lf 140203907735787) (lf 1105999))) (node (node (node (lf 7379382255801213173892) (lf 12214460470) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751766673) (lf 53332555817045) (lf 141304224686305)) (node (node (lf 954848893111279748) (lf 14362992726) (lf 954848893111279748) (lf 954848893111279748)) (lf 35738356211743) (lf 15101305041) (lf 3178821)) (node (lf 12953313437) (lf 125908377182341) (lf 15906726059) (lf 3342703)) (node (lf 102816082665643) (lf 1712209) (lf 132507192107185) (lf 10200973336))) (node (node (node (lf 1433745) (lf 117660227125306) (lf 1433745) (lf 1433745)) (lf 1387137825643986964) (lf 105181121517887267174711324) (lf 3449251)) (node (node (lf 10268893333) (lf 126458065109076) (lf 10268893333) (lf 10268893333)) (lf 106115691372719) (lf 13134568226422339960868) (lf 3342667)) (node (lf 2886000675) (lf 12101532530700077023300) (lf 68726792429613) (lf 3539321)) (node (lf 59926403915789) (lf 5704933395) (lf 811059) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p2479494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18344e54acd88ba15e431887870f121dd4309829d0a562b2e3f08ac98c1a1fe2563c30105fe021a499c6091265098e13189a6862b0c4c18a8086958b0da4561c3fb0c2610a4560c75b0ee52afe14e8860926724cc15489cb02ea275255ec5890a092aee1ee83d70be524ce4998627080e128c15489cd0cba2aec132829d0fc20c0c09f832c9577189c2038ab982d2128a55bc52b0c252ad61fd86130fe614ac30587f88e1f1ddc3ba87790f121e2c387862d0bf2102a559c3fb085124ce22e829d0c1221b42bc86310f0e1e243ba86051266184a558c029039926c631884a793621e1a251c4a7074a128a557c29d0c12219a556c7b1010d28d651a862c9557183c44c4aa9834e1412108c19f03c60842553c26700b6074a37ac6df0f021bd41cf846109a12a9620084ab08492a8e30a864c8dc71dc43714aa18a62184a54fc05d03a52a763bb87790ec92a6e2cb8636953309641964a97879a01b254ac61b152711d431646ff8dfe0e7a548c5630c792a3e219841a951b121c22d47158e2a2a12545c73d09f52a2602e8392868714b41a18a870a3214540d685ab12852a1e27784f112852a16236840c950717e42064a81868229a253fc3e5070929f61fd8a7b881a1c5638a87350f1e18b24e9c62f144a103212fc3690a31094612f8251010d1cf64e9873c8d4b29e442946878d0e1a92348c69100f129e615487fe94ef099449c4a7586d229ce27485148d131dcc34486d1055d29c630989ab147529be2fe84fa94db14e428246f98df20e7a535c3fb081529a627484f8929f13a41fd840f129e1c343ca876a94cf031c532499d933a13f24cfc341133d29962378a638682104a530c1a50a09297e0cb8a5d84fe1b164d886c494b709942fa4a598206073237dc2a7114919d61cf86750df5292629e8a4892af058c4ab4a578a7a073a52ac487083d1d6e3ca87188daf0bdc15c46958d2a1d6c36b4a538a6215c4528c613127a18aa527c09b010d29360d3835f0a0d292e2c585ea949306842824a4784aa021a522c5890a05290e06b841c80ab01541ac839294830cec4cf4a3f8a9617d2134c26904ae021a336c66d0dea0e7a51ec5af0962193a51dc4e909f528e61f485d8946f1854315494d84da09fc4a6862a946b1de43c54a338aa2155427c4a3187f6109a046c381011a0dfa517c4e90a2d28b631082ae945717ec3264a2982d205ac44d4a27846e08b40e94a258f16288e3bc8710941309645044a1d943a285e0ef8a16944308d40e94a1f86ae140a50eca01010d286e2d785d094331bdc1cf4a1786120ada33ec67d0e1e103a50ac6091235284e432860710e12846136827e941f148c3094a0d853a2192188c30f0622021a505c89d0b262282504c19f0399281e3048852940b078c15e4a0381aa126c20d4a0182360c2c15c42fb85f20bea4ffc4b10c9927b615c82bd02a627b24fec24f010d27ee307884693f312c434487930c9927de0dc8309052d27d624d82d10c7527ce1828307010d06160e9818503a927c612a81d293df09740d281d492bf257c13f49ed8462021a4f5c1a103a127a62c9850493cf04cc2b189e588ba18da4f1c25d0b3217d24f0c25d03a919fe33f87770c25277e1e483c70c6d277630a857f0c55276e067841c8e871d0c28c49d988f6275e30d862c93ab0a743f049d38ed21e324e8c1530659273e4e4889c939b0a74304885693970a7442b49c989d2149c27e49c789fa1a06340873c938b182433349c3802e270619b8339072526fe14e8862937b0a7443346838e2a184c341877c85f70bec04349bb8e7a1da438949b9837226b24dbc1b5052d26d627489b389fa1ce639c89b18cfa1dd430949af8456054c04349ad85fe0a5a364c2530372074a340c27f0d021b22353c6870d4d26ae49d873893530d5c28349a784a6021a3b1c763134b1e2439c49a383aa074c0c281a89343166431c43c1872a0e4c1e08364933f0fec207499d8bfa103a4bbc9770e1d20c6418825904ba2282418c82304ca20c24cdc59f0c71266621f80cf0219265e2378412932b25143ba48b19162005a4c9c3f10729264621f83928e771de439d498f8cae226a4c6c35713171524281498984ca074a4c3c2650be526164b8872c93070ba432649818b6216ac4bfc079073e1a443c186f692fb0cec20e497b893618ea399c7350e6525e6268878712ef1e24397497592921d8a4b9c9710ec11d1e3bc874692e31e543c9496f8ef21e624b6c7790eed25ae28b89698d9e1dca4b3c4b109a1259624d863c92c71e6438ec7790e39258634386cc92bf252c365495d91220a9c41f495b819e106a4acc47b0c59255e0b980868d331dac301467b80f219ec34c4955831207024a9c16502ee021a4a8c33b081d253e1fd8602929b1b1c3c5494b8d061c520fbc217042a061c0fb49498f121e1a3a1c7370d9f1e543a146738f2a1b3a338c0030ce619c24a3c7690e791b6e34386da928b1e24387431780fa01fc18b494380060e7c33887710df12506304885d053a20fa363c67f0d8d0fd61fa82670be519e6001867b0cf124fe30d862a927b1e1c49dc7890ee924e62a081bd03a50ebe1d78016835f06bc2d88516926f0f8c23984d4926b118c25584d0926721ac295886c92630d5c20c492f854224b61538834853f0a7c48e852b123d0a7e298852712450a6614c829f0fbd) (ReplayFast.packedGroup 6 0x202400b47239176005a390c8c9002d1c2e45480168db322b400b43ad875a005a19cc339002d0e8e1d18016866f0cdc00b46c18db21b0235bc6d90d6d1a3636c868c873f1ca41cf40798e5201e2001c72900051a2e394868a8dd71ca437544058ee21012359c7710d651a8e3b886a28dd31dc437447098f062862337c7830cdd1b963c187528dc31e0c370469f8f061a7a357c7810d5d1b763c086e483071b740c140238dba008a35dc6dd0d751aa63c486a88d0b1cd434247038e6a1c82379c7350de51a6e3b4869a8d271da434947018ed21d9a37ec7690e911bc63b486f08d3b1e5434e44558f2a1152301c76f0c051aa63b686028ab71d3c2ad469d8e9a156a34dc7510ab511563918454880b1c2420246978e1610121dfc701077d1a4e38183be873f1bf41cf41838d52060a048c69b01211a1634e809080f31a5c03c46778d2601e2011c6850045000e33b800286870cf41a1449f87aa127a4b7c335150d0f064e083c092ab152c5534055887e01524a9c527147506c601d81b081d300e40744405866610122ddc3d50b750d36197834c8b730f542dc44bd87a612f225dc3d309750d3e197834e86970cbc1a5404f806e013a1b7c03d06dd0db601e836c86d700f41b543eb879e0faa1f6c3cf07d90d8619b836080bf00fc02f43f787ae0fda1fcc3d707f103de02080f681f3010407c493b845e25520e0c04303810d8e19b83628b8f0f742e345c987ba1722262c3db0989131e1ed84c686ef0ce41bb437386720dca2e5c3dd0b950dd619c83748f2716bc5174791950618b23bbc7770c250dc61b88a888d2b1a54179466f8cde000a028c05103991dde2d7877712de192a368c7950da11e1e04d89ae8ef31e1c49d8ab68e23096c4fe470f8e1e184a37bc52f0c251a663ca86988d9b078c15b44e18676102a24fc39f0b721bdc3c1875687eb25c43b9427b84f60fd424f8822894b1ddc30a8a34893f2b4415487dc87eb2b8424f8ab904b20fd2251c3cb079a08521facad10c4e101c25284a30e2219041fa8ae305521e443ed87a30fc61b74063826d0d9a09fc0c6895303722b240e743f595a20fd4313840709460b04270832c8e232b443048a7887eb0bdc18182db0c4e101c25284a308ba2b8c3c287870f161e543c487790f261dd43888a790c2a192c2d48a0f07ea0aa43ed87fb018e2ad420643f58cca0fd2507cac705521e8a1faca0f07e92bc615487e495df17142f84ab988ba2b8424f8807018e182430788a51132185453e449f893e05bc55c4adf943a021a556c87b15592ae624f82a902d61f924e2c60911491bd60f382b6893f1bd412c849e8f63129c314449f8dea101c31382a9093e2ae43d1449f893e173437a82cd0c4e2b8457789c50659127e37a82590dea2b84313840705522b7c22e849f007e010c3d881d313ae2b2629184a6893f189c20382a915be0b3424f845d15de0cb455c816d02be1f8c3fd808713ae19740dc878714f21e2456487750c1a152c30987f9039e149c0d287f695df189c203849f02da2b1a56fc2f715721e8c56f4ad787860f2c2f84a1d8082010c14b46f595c2117437a8aef10e6275c3c387890eea2adc56949ef858e287237acae104f611744508aef10e6275c3c382a90f121f943ba88310c26148c56b889100ba24e44f786f495df1ed43138407093e2b8416382a90fca059c50e4aed8a8e17d2575c5370c252ba625c84b712fd2b9e204840a95bf05b456f4ae5899a0dec212493d927a18b2571c45d13ae1dac44544a587420ea42524ae192662b444e546958d2a01e256fc4a3059a127c09d815f010e077c15d4add89622a8a56dc33b07be0d9c1c84ad988ae0ae224fc3a10752127a514c881111612c443f4933853a0aa43f04365866e0d923b5c6150c5910262fe840909f91c663bb87790f1618c237ac89d0a4e227a13dc2a9126628a438c89cb055224cc514871908ba229430a862d0f0e1e243ba8613055224cc514871908ba1f944528ad9112201742a586150c5a1e2c3bc87110f0e1e2439787850f2a1e4c3b587b5112a224c446888f04f61834307889f11320ddc29383fb081a180c20580c906761bd41c883f111352b6630a862d0f0e1e243ba861315af14bc569c60d113d1c6638c8ac915a52b561fd840c9593101c3138ac915721faa564c45d0c2a18b43c387890eea184c14e84070c4e14bc5648ab90fc12b265688ac884f7180413d840c95a72b443ff4719880e1c6422e86270eee1de43c5862d0c2a2ae43ff471983f22b443ff871907e2199422e86150c5a1e143ca87930fde1e8c3f486270a9609942f98ad30b52121422b864b05b60cb44a982d704660afa38cc45d15a21ffc30a862d0f0a1e543c98719053a184c3f0860d0ff21fd43ff860f0fe60fec25886490a221092569c5f30bea0f2c2ae83b28deb18542588649099a15541db86f506992b463138407157128a615484070c4e28a445087fb157305d455c4acd8a5614dc46a4a2988ba15e431887870f121dd439787850f2a1e4c49982a9080e189c56684a315a22b4c309829d14522b54306887095ab185425886490b9e1332514ca290fe92b4e22e82a90c4e101c56684a315a2182c3068a0c95a315e431887870f121dd4309852b159f227c0b487f8959b11742bc86310f0e1e243ba82a9159a05d45678ab7113d2b3e1548acd02ea)) (q (ReplayFast.packedGroup 6 0x293a11ac231046a062a5cdc0af08b52dd6541862896e3185c2b5862a94ef103c2fe84f8907b118c25684d08f5f0f94266427d854e21cc15487e3173622245ce845d053a215453b86130ee61dfc3ba86cf12c2269413e87af04fe17fc27d856316e220f44104b718ac62e6c44482a710e615d444386610c6d20f6167863c8f5f0a9c4398b9b111213cc0c681971042096441e86590cc2222c443860d1742221213ecb75110211bc43e847308c611745cd8889054e21cc3d7887510f202d405b80c304fa2dc44438661174a2c662758b18974b184c3ba89a5159213ea5b8c7af10ea21e429886130eea269455386f90ce213b45b884fc974703b44cc4ba189d216bc28b81ab039e07345cfc05d0a992e761538873053a0aa442a87e3173a29de29a85270a6221dc442888700ba29da5cec29d10aa183c5ba8881053a2154309877d0e6613443048a2897372dd44408b9b08ea184c3ba89490c5a1854445829d0c1221525cdc2a710e614d4293853110ee22144438b9b05521f8a5cdc26500ba24e414e885496eb0a9c43982a902ea1f8a545ca8b13b911a62348b749733117431f4b978dbe0d2a5cac1510219086e10f821b0a2d2e4e1a0840e972301740ea4b8f80ba0e525c6c1930ce12e2e2cc82d4971314e42814b8782da057c0434b8580360d3a5c1cb1b08492e062a585f296ff016c1c8456f8c2e15bc3154b7d8ae228da5bdc33b08312616326898509a12de63ad8ab293fb13e44fe837e96ef16bc4434b758c3218b2255c4b3095625fa5b9c2e305cb0b944bf4b718676107a2b3c5670c2e18aa5b7c5b30b5a25fa38ac3fb08da1c525b6c9790c590096012802d03a12dae1f2852d14352da60d5851a96972d2c3974b67814203a25b2c52d06d20e0a572c73315ca102a351c6a301d12d8e29285af14e51e4e292879294eb16bc53a4b61916a17dc28a4b5f87ca134a4bbc97708152d6e30e8b5a8ae70fec21245658aca15ca5aec5af116a193c30e885a96b7187c4bf4b598bfa14525abc48708352d5630f864896a70d6452147c187d21f022e5c5f50bd608b42e54b518b26140c28289df00620d825a7c5750ba52d36243863a969725142064b49896213325a3c5150e961d1c3818799084a037e2fc8b2c81bb037400380de934f05b4563815f134e0cb25a2c46f16870fec20684251683251438d4b3f89f226ee4dd840a967b164c31c49e98a8e27a259dc43f08392ce615f82b70586049259bc22f031207c2523c267148d2cd61b586e90df12cce0178362966310042018942965f19244b985d092eb28dc4ba85d2965b12c43244b2b88262a1c19e897e965313e42fe840a964f155434c49818bb2174c1f483e313012c96236896695e7045c5794b238b521922590c3ff081d2c7e0a584d0963b13ac27c4b1b8bfa146258cc6f909da19c23aac2e90c9516162c2839f0ea92c5e199832f08152c562d585148ecf23cc00a800b00261d9a393c8dd0e4d2c3e2c9863690132c3c4044b138f86165c4504b118b32168448f4b0f8b26167448fc8ef002a002c00980169013247c4738597002a002c4044b0d909e164c4254b0b903a16842c887d48d230bc417786909173176445c83e90d212c26570827310b12c1e25784d0960b1964331891a931f263c4524b03879e0f542eb4b0187720edc2094aff87c611ac2664af58cc6198448b445587fa045c2338af508a92bf616d88b495f71964330892895f3214c32c883895ef167c31e4af587fa112c2064af387fa117c256845495c70f541e9864895c30ccc19a869895bf16b43244a3b8c4212d451d48b98bb2174c1f188b895a3188417585b30c952b262b186368ae715cc37c4ab985ba231255ac5af0c912a9e2b284eb09f52a1e1fe845f081928ee176864c86a70d4c29d8502821f043c254845a946b163c31e472780161c9a50cc11505651f0e44a87c28f03002c3c04a0f85c60b9433b49fd934a1bba4e0c713128e13f24d7c74109f9258e2ce858f0fa9253631082dd13fd1f5642187d49277218400a800b00261d423b1c7630ba5232631089fe918b188445a48c18c92258c21248bf868213f245dc45f08d61bfa45cc5ad0e1122d62d7864a916319dc374836c915b13a428c48a9859e223e2cc863e90b712b425a897e907b0b3c31d480980261c8a3f4c3ff08191f5600a801300161d323e1c0150026002c3a747c187c625fa3dcc9710c951e0600a80130e511c9e00a878089771c9c25d47a5848a1762342c06107ce1a123d1c25b049e2b7a138c1e3033e06d40c5426f84de09c4338479587960f2420f4789861a0ada3c1c4ad09621bfc33a86970cf213b434c40eb81d6047c059412182420eb23c0c0130edd1dc630d894c802f1f4c00b47698f961da23b3c7d50ecd1d4e3d187528ea31eb43a8474f8f6a1d3a3a6c7a90e991dbe3e188b08e931f1c3a447358fa21cd2394c7a50e511c8e3e687228e431f64390470b8f761c2a1d9c7c107651b663df86d88673011419c476d808624ea1bbc3d906ed0dce1ec837286eb0f641ba436f87a20dba1b6c3d106d90dae1e8836a86df0cc41b7436d86620db21b5c33106d50ece3dc83b2802b00541d9400b80160eca009c0130765005e46080168ed322e400b4767918a005a3a9c7e9002d1d4642d80168e9f223c00b474d907a005a3a4c8b5002d1cd645f80168e53) (q (ReplayFast.packedGroup 6 0x158c47783d707ba1d8c44a8265157617cc47385230a82152c47588cb09d2210c0cb89530e6e1b3c28c8369053a237c404c60f10c109ee41388ef07560e8413d88f30b4e151c11c88eb0ac60f641eb88090ec62254502865d0a0223dc4218a370f1625b44f7839100ba2f1615487ee90132aec3c0427b91de0ea41d5827b101129c62938a70975f1ce427d4b9d854e225213dc27b0ac62e742a58843032e254c4d2877513dd2e761eb83dd173a1e0255dc54704ca2aea502c5e70bca073a4f7c6f7119526ae33f878b146d1e0644a8763854e210a388cbc5037a1b361088860863706f45e24311946e23da15ec3a907560e840ba816911c611d43c0427b91d608e62a08bc4846b19643294211853a210a107c763175d046e13d889680d70b1c0f1806b041e046c15e406b858e01ac366420f801e1c4410841599356254a035c1e3001e2814163806b00d2005417d8311057a05644f7831b046a08e4107856098230d4424c8418981f0d6406c841c981b18e41e5863a9817121c24b893a940b0b1c08e8a0485f30be415d47638b5e1d8a604c16917e50f162f983c50bd9301e2938612980b11b43d84c038cc218ea600c53517fb0d0453b4bfb894e27725fcc58b0c7d2fd632682270c911d7603c875c83db0be40f682b68c5f15fc3174bf3926620d25f4c58b0c712f4e30a8b71146e18b42be846112fd166e2cd858d0ecd2b8624386368f072b843c144cb8662132a5e2c3d907ba14824bcc46d0c2a18b4258897896571ccc268478387a61e0a208c41116552606581898086870cbc1a14b89865e2f4a5b7c3d516dd1f061e787c089570f4c2554ae987a62ba222ac62508a9216e1e9885a89970f4c2654b3186662cc253ac52514e92bce3128af280a3096c0284a818a522a0202bc54900ad2c462a48bc4960b164c5c4498f8b222c42454cb05131d0dde33088a881d7033c0754045808a0dda1bac04506e92c561fe83ff0cf21bb437f836b1629103e1b483fb09d214a41a084fd0e6e1cfc3ad86f3129610a41c0840f01c2011c05a810c97c7189434c40f9972a03e25ddc5910c7114b61f2852d06fd2eae1a2819b09f92e6e41f8bdf108d2ce6274852909f5055e15f815716712e5e17c82bd030e07c25acc52d06d22cd63ad86cf16b210a210dc2a904351bae2cf821680a3068c02844c78c1e02c210dcbe5055620e45f9883f098e086a265c4b1095a2cd2263c56317d221145cd860d109a14ac2658ab703561dcc36789710a2e17dc59689fa843720fc5cd87a71076210410d884b0c1a213429584c7108a2adc3b9877b0d9e25c438084cb0ba2174c0d583e307d2145c2fb84ef0c92192c10e885a89972adc3b989710c1e211c25884cb01c22eec14b44c7898e2fa2265ca3115822ada10dcb9b0f4e20ec42084cb108a2fd429886130ef61c042e883e907c6174c3ba89a50ee625c4367875b050213a45d5851512a6086c0d5817d16ba06c416d86b5052e1bac03c80e106d612d451844cb8a62184c3bd87010eea26943b98971080e20ec42085d107c6132c32485f70c3a187c27d84f90cda00845cb44cb899630025cdc5af17e9131e2b1854906ae131c4288615135229340d0874d17c618a43c5896d156e2fd2263c963090e24c4219835714aa15242648641135229340d0874d173605542634be997f220045fe8c03058a0b3c41b881d17f618843d3883b108214c45f48c010c26118c23987730ef625c43808a3b15a222e41238b6f12fe13ac34e4c03931a212c600845d0c79300629886130efa1ccc5ffc4d1096227ea5fccbf917fb214430a8a5317f726344254bf985a225925fbc0d901a21d325f9cbf317c91d963b2896d156d2fa62b8857517d221425f9cbf317eb18344264bf397be27ea5f8c35f0a112fbe2c7863897db0b6c46449518bfa25442834beb8d9206e41298beb004e073a1b9c04506e52fae03f805f0d912fa6167881c97cf065c2ba8bae95330b3c54c4be585520a8c41a4be388ba11d420f80d110012f860c6827e97bf14b42d788c097bb030453248ad8a5222b22f1c1bd0a42178c0e7469d83b61a725edc363083d2f6630a864a917f14a427488be97af0f9c26a4bd587ce134a12fc52909d2097a1c2c3e707092f4e19f834512852f4625889ff0bf210925e7c6150c9118be1a0862e96f303845bc4bcd88521c0c301455b8b56076c2ad4bcb87f611ec06089d297931c0c39f46818aea065c3408bae8c5f18bc3c58a230e762ca25e3c41d08360f1c1b14b1b963610a202bc05706b60e425dccbb914f52e9e2bc8a36816302c45d342e385c616dc32545d58ac617525e2c0571787069c0ea4b4b88de2d2a5e0c2e911912efe22e863a977b0f241b24b7592961e2c5ba4bbb85b628f25dcc6010f2209fa5dbc9490c512ed617b832c976718542588a92976315c45d7c4e90a4a13ea5a5cb4b09a12eb622e84d0853712c43ad897114620a244ff429985320a6c42b4299854a0a625d5c4e90a4a145a14dc83905361f9214cc29910691046199832f08212ea602d81d4974f055c07b4ba581aa10fc2104ba183d2062a3dcc6150b5e28dc4ba8785063e1ee2014c02906c91e4636586c712961e2c3c84b6d818e02fc3f84b478c2a2a4e23a8b6c901f18545494781901e1e024bbc977099923061b484b1168e17dc2fe88c0973b19844c34a4f829e) (ReplayFast.packedGroup 6 0x10fc6198899112221cc29783691862232430982db0ee60a5c3ad86cf03562e0a61bc22b0c1a227c203860f1132110c61ac05d18721dcc4b88c3505b60a5c0dc8c369873184c55b8523114230dc0dc89f0986f1ed46124c358f6a23245518873114627dc1658a0113dd30ce0b38c2f93ee30bc185808698433084153884d107e211c560c52f06d2184c560842a986314bc2f14c2f82ce057447b4c2d984230bc60d4c29985a306a115c22b185210fc60e4c29845630c42588c29182930c63068c1b045630a4617c2a705cb1e9c41d8841107e211c1b4852f0bc6184c46087730efa16d42db875b0e662f445528bd506360b92616c2a7107e20dc423852f0bc62532614c435183b0a9c422422b8456307421c8c28985728c45608c2298533054153897910a1309e3098527109530960ae89ee845708ac07880ed0082038460e805d0872183460d8c230ee61d6c1d58c149847184c55b85230a4e0a9c425884f134e2024588874c8457307421c860d04561cbe60a83fb0962306c153880108de13443978731128a25b42058613156e0cec291852710962c34281422b84560b6c16e8c19059628040b388f6845718341158c1a984312c460a422b983a017421c816702ba23dc1488b77145208aa5bbc9f7010e2ae60068005001e2b9a514c5230c261dcc4b8854b16ee12c45148ab9121923de50e88f7052d08ae18c822b03a52dde291854b0c261dcc4b8864d0c9e18845bb4c1f81a62b9a60ec4070c1e110a60dc2a7109930661538836937713a41a089bb09f9305e1988333116612c42124039807200f42154c15854e211a609c309052e08bc15b4c118b2e1f52444c5930a8a1412410c7730eea25c44a4888910422774484894d11050f6e23783da980f0a9c4244bc58ee6184a5cec4b10ae522c61e888b0972f0f1c5cb4889921e25344444821905625344104b4b81aa2d2a573c2a70e99298e1a089a5128a2b9c5314b97960a164c1b0803114d92e1e2588ac6893f2fd424f864895cb0fec3cb879d128a1c0c5724b4b819a034c3b74ac787f62b1a599c02700620e42027c381011a013a589c05303992b1e0638b4a957f125c4f9499b859e266a4f9c00b002a27ca521c35f14852aee029805d178d294e0de829694a305c40b08086949f03bc0864a47868227f2502c435140527ce009875293df059c04347238016004c00a872293db0b2431c49eb813a17b24d3c1b513d51b761b686dd0dbd263e029810d0f0e00b40e6484385a2210a4bac58f0a11255e24b88ea91ef06e404348f388663042477c00b002600543a448eb8026002c00a876886bb0d7c1ae83b311cf004c00a833691c7004c00a800b0e69237e32c89f491bb0d6421048cb802a1c2a45ac8a10b162c4a44ac1ab10f70b6c14b42638e5612f2108c21104c501ae108806a90c3084452748438422269a413c211170d20261088a468017084400540138422004a128c21104a11e8e10887a2802b084400a47ef84222b1a3c3c2110f0d0c5610883148f0308444f94269842209a23b3c21112ad1d8e10889ec85f7084417d40878422021a017c419005e106a3a1c4190836277c59946cd813202740e946ad886624c21dcc35b066d08e61d8848704710c6e26883b909a508e64818819093212243b34211847208443098ab70a6e23ac465831b0d991a6e16286388bcf0b2431e4211908608445ce44e186d214b218dc543063508d62d6869a842308d410888f706061b321eec3e909a9084611c823505b61dcc4b8821110c20bdc43d88c50bcd0f6e1fd80c7081908d6356823511ee1dcc366860f0c1a237c4758175047216bc29589710d9e1d6c47184b1165a17dc2fc8517084e06ac0708296851b0fec2704235851a23cc1ed83dd04691c4630d8a52851b210c14688f7053a1824430428d84721d8c44a86270b9a1904146866702ea1ab65e288428bcf183447544a588ba0f5e2528612851b0a3442143118ae214c4602428d851a0c4446f8763112a0aa43f7817512f2238a188c29d10110a3646e8843157e0a3418843a18c2a294a146c61504720a3447583a114a6239a1d0c53d0e210a3611c8ab7051a232c11c85af0c2a0f5c1ed87730eea25c44a48b2d11c610ec1d084e6851b08e42d7852b0c2a0da455b87730d9e25c45ac851b116a03840d5828d05b60a5c430400380061ab40ce45e58b5e09142bc89748bc719fc3cc459b86d210922bbc57708fa18c2263cb9705710f662638296875712c451843a98bf22ad21d0c45d0ed50af6070842a84730f741eb823911de0af42f7884304ca2e72188c60f11bd0af63b1823911de0f5c1ee88950a82152c13288eb0be21974332866111ee238c4f788f30efa1ccc421829d055221843f7860f11be0af44b3427b89d20da43a18a80847323bc13d83a9131e166c18886cd0b2a239c2b1823911d6149c1d0431191de09ec1d4898f0b3609742b183d707ba0c442f9852310862afc1d0ca510c2a182447b4311908623bc13d859511ce0c4414e8861037a301c47543118eea2524477827b0752263c2cd8563062219745ce427b91de09ec413878107560e8433085a71086197447b866111e617942f3856307b20f5c51b878b12da0aa43f78a0500ba0e4428085e2940b27bc14e88eb037a21822f1c2a90fde0f640ea805d13de0a7447585e310c1209e13d81ab104e)))) (q (q (ReplayFast.packedGroup 6 0x2564050847701d20d044258547004d0cf632f854716a10af62fb86cf0c860af2074c4b9096e0fec3848ae90d4202345b3867d0ddd009e203837906ea0cec19e85070e12009c0d086a115ce027c07446438c8614523bbc54b1325179629285e48e7b0cc419a85148bcb15c43dc45d58a561dda232c4650c590b76170892d0bca30ec15382dc89cb0a5c0768c1904e21e8c0d18ae685bb0b7416d860f17421834022829701e203b40708c15143a0c7c56b884d10a21cf441f844100ba308c3b987750ef61d6c4d287011462191c589818d187a0f7c27284df07e218dc2ea884e987b0e541c78549067627244254b1380ba0a5c0788a1d0f4607340e8881d1012148c2a4884f0ba615d4425473d912a14bc1b486470c262cd43b945e585c224b431382dd18320b6c56b8407063a30ec3078b13187a0a5c30680ed008a009c5738271030e0adc0b582d8804f063401381a3034e1cf422083b90a46152c2f2473d854e213440e883f109627742bf873d167130f661d8ba185b628745d08ad6962730ec16e82db143a2b5c5898ba183721d9a589cc19143a0a5c30680ed01e21e8c589805300b22b9c5d08086962707340e888090a461796153884d103a179442747a3852e03c40768c1904e21e8c5898ae698770a9c3ef4c3793ba15fc61ac73d12a530ce15587fc95af190418e8c32894725e461741f789460f3456b823303ed30ce15580cb185a1f7a617c60f0fe530b60658c2b854e2bc2383c2230a2d1a363468706972f2c3c5cb8b049853018409641e78b22079c1094c21868e104a5b0c5af0d9e25c45b04c1f8e6e13e2607c48712c52d1e436886517be2172590ca7310ad2b1e29a868314c928a63f48a2914e70a7441c4a2985421fa23d2c84f0a6714cc2ba83e50f49255e2938a728197255c065883893df14d430940cb8542032a4ccc94b0c0502ee05d8b2092af0a74065488f8346067c3a848218b4218f2065c0cb0fd320d43d7c2a710ad1cbe0678c3a8e4f12c43d7450b890e0d721adc35b0a150a4e2d782928d3f02ec3f4440f85a6223a1e0c58b0e4d0ee61e0803107250ea6243895685cb2f1c018841c820f103c49040cb820e0b9442940a187f614bc1b486130ee61dd43ad894508521094206840b0296028400f8b6701961a7c35042e5820e1bea149c6cf12e2145c2fb8ab4820f041c5a1413b8752109a083c2e5027618344518615020e227c1498807101e11d43c2878b0f1e25c44b687330c1e011444c84b112f2184c55a84cd112a225c29388a107be2244619889c8527227c30a87b5020e183c0228899096230d444a80ed01e2224402e8979112e1cbc1dc829f114204f630983f5156904ee30682e50c1e04ec60a84b1054e20045a3885082770b943078107027a04ec02e8c2c8277035420e841b008a30f40868b9500820a4c14a813f02760ae461483b90e5e303c14f83370c262f84410413d8c1e04f401f805900ba30a461080e1185d04f63078c150962041c61e813d01c201040788c21054e21346158844827b183c083810d1332003c0da89b7027a0b6c3c389ef03a630a45148c1a933330f460f810c85cb0b9430688390f6a041c44f860f008a226425888951122017461b8807158e225c3978b53113a149c30987730eb625c461f805d0f6a26643a789b705b6054c51e83b9114130fe07080ed01e2109c1dc85f9156a228261dc0d70e9d30de2588895112201743da8a03112e30d407080f1052a28c43ad87730c262adc2918c47114130d62588895186a224244ac52f06d22252221c4430c250b9630682e48773017461d42e58772183c0228107186e12c4153884d05ca13a4293805d0c261dd43be89a50e66134c26883df08ba0e541c7854b067619ac56484f89877152c4048055188530de3078c1496ef017439743b98c1e011408383b9187e017461d872f86ae15241c943b98772183c3978c1c8773041c50183b91882183c153884d108e149c309877312e230dc25889710eb601741658b771402038402082951462109c2fc8ab51202152c623c80903a5310630782a718810ee63078045020e30fc02e8c3d054e1ea442585490726269c1dc4c3f8c1e0a9c426883f108e2aa62978c3e86c32aa41b0850296ef059c1658a0116ed27be5008c1313dd31162a5884e988706144e1496992d21462620c84d107e211c2938c3f86d212c444ac8950c250b9625882e5109930f607680cd021930ee153884a912b1dcc15ec75b057a225261cc149084d30de41b894d108d30ce1ab85450719301e24d82d30c79041e0838c0710a5129e253862c980f041c37d4be1833e0734127825b010d2f3e4948be710652d160638b4497372e6c4274b8383720732083c1071687301c44d466f8cde1ac40d8489592e22252560c62d1033149c25344438e661df2115c9791031041e115810709622aaa083c22b0c1a227c5a180e101e603b407881071132110c44b843f15822242221c8990f6a101c51884430eb61dcc3098ab70a46149c450889d1012269c588874e968708ac41c860d113e2e0c403860f11322d0c44b843f112214bc1b48c310c261dcc44ac75b0d9e10942fc85fd0c9a225428c4b43913211bc06383fb168610343868717128a25c44b087750c262adc29185270a2222745968bcf0bf6228c5058be10a092e0e11587b50c1a227c61b8897086a) (q (ReplayFast.packedGroup 6 0x35c0678735099230fc43586bf8c12032c17b869581fe26da101c84d0406154614e886a8407080c24fc7f9049b0aa442642039836227c3e8820306061fbc17f8ba88407182449382030fa2306c44f805d0a963102101cc5d11aa14d463288151836227c14082650b9a23a445e87cf0c261dcc3bf87750efa1b443ad89710d7626944a487330c1e242c2588bd5040622141268615124a19841628bb4849b12c45ea89ff165a2fd434a814909a624d418d82f9093e0dec5194203909a317460d889f0b9a23a43e7826d152a188451d8221124a2cb433d80790cc22a643af86bf105e16e412681970aa2076c1014c65983605a444f4bfb8a6a2fea631c2a90ff1317660d889f18ba2472630c60f1215317e02e8c4098bb21343e8829d055221ac3fc82650a8e316c5c687351787014c5e14b8d836a2e3262dc0ed18b326e45284c57886a106a62ac26d0565314e32a8636930718844c1462f88f618ba628c46f09a91e265118788989f158c19d84fe989b18244934a2b85da28aa625cc1b113d2e961ab849b174931260b48c47854e227a621ca3506be29540054c418d92294261fc29d10992e263308638869b007c1a6456f89320d445d2447780ba150c0e844658ade11dc23286f886b715241ad42358c42076c11a4b3184da188434c4afd865a05c417d48b187860fda08ec9a50d522eac201840116622e244584069823a01a2473c35906a2239a578c9a90a922ddc52681a106712b4e5f28abf92661f7a1d9c6090ea10cde1d980150016004c19b841882771d6c4b8813a938321cc16588068eab18843aa47898e62259a382c9c1133d185e30b856b0c51193637187048b570fcc2f9406b80d61f7217cc4b10855051e17682b1028e193216cc487157d0b1e31884710df100f62d5803c83930b1c41381df05f100960e488390f1206840cf802515a62bc42918839113a208c06a843d05b20a7442b860d113e2bf461ac73917cd2bf624788a10cbe152c3a14025804a1324569c83905520a743f288570f6b1824065402590721e240d0819f0392063444d87b5134a1dd414e885705521f9406a843d05b2123c569860d0e86068402e81850c120092569c1a1113a195c4f7889100ba061430680248f6b226c41c889d104630f406a82d9091e0a7442b87b50c6e197c4508be715a51ed62b1895315a51e2641c802d0f1107260e48767914a273441c41c98f6a22743b38839005a06343208af1019e032c3a7819f10460a7442b81c9114615fc30689dd186a227a110c2eb055e088432547b5907200b43da4767907200b43b3819f0f111d9e41c802d0ece1ed60d087898e9e033c5784767904620e4016818d0352061c44e8575016a0a7442b8ad3053a215c4a987370e8225c44b0827f0bf609b44398789114a2bf415b41c99142197c0e1c48f0c7500960e481c3031a2274452889f0f6a032c6218c41004a30fc00881a9049e1d9a621c527087a110444b88910e7222fa620c23d0f6a2e543b38809049e22841078822987f229444f81c3031a227411e80250e9e067c411820f114209543da8c3d0ece032a61ec7e518470aa441c420f8aea083a073c427084a039c321421d8c92193c10e8b5a984311d42534c19836a19f207cc0f902192f860a880f681eb020407a8336977f2724441493d927a2ada5d4c17314a2032a1ddc3bb09f11d761ea875d0b752e86198833308512e360d081ce8a5b0cc419788a70a5a22f25b3c57f032e2ce20cdc19b17192d4e1f98a3e96a30cec2918390969f11ac610426b84d609b442a4b1991d6162c48b49df93be167428146198a56145a23bc4770b0618c2232c61908c92c56571861511e12c4e13a81d914591d8e59b83d880d305040348762961306344e44b0380d61cd2013c02718392b9e03188fc95af2efc2684a2b8c42044c25a8a2b05612a2e0cb8a8a807b13bc28a4037807a00dc1c14a8b8afe2a2a4f0c05d0a9627824d4c549135126ee2a58809030926be0df829691bb035c46e499386be035c210498f80620cda2f2c5e5109d25ce031884492b3034406c8752925f14bc29388d2919700f401d8518916315f427c47b990ea1884584400382fa000a05ec3fb1629008e05e80228f4714a44dd455b8ad2156a1b8c54306e1008e1a28022841f14941074777866a2c62350c005131d09ee294827a8ab7188c2ad467d801e2f821b8c43906e1079e16481e68c8700f44584507887e2d4a1d4c48f075108e6203823889cb14f428243bd82fe28b219ec59913d90b8e009800b11950b76197833509f10af657189731605018e15580268097277c1b2402380c606640258023135d04662a5880901d206e40e740f581ea046405940e98a9620245d48086804f24bc306802681431e1c5294027854e1ea461d82dd15ae21343078045004e20fc220805d0eee213c2d7852b0baa2adc2fb86210ee61dec36787010a2e06ac074881d048a02842eb884b07be15241ca40e9983213941848766814309145a740278c1e30541fd82a7109a210441d87a705020b7456b840706f214bc1b488950c261dcc3ba875b12e22d8415e8945134a2acc42782e30c9616d40138851067a212c1a08a8108160ef40744027854e213416e852f0c261dcc4b8860f182a0da415e864b0b6a0b8c5b0884f0eb62acc3ba8949112a12e425b884110761e9c61d828115ae) (ReplayFast.packedGroup 6 0x213a108c00504211e363ca891e8ee30f2c56c891e8edb213c304875f853a21b239ac2a90ff51c6e0db851c8aa3215c6048802896b12d426843af800a0c7415587530c82032c1d183ad075e1544264843d07520cda38cc54b07e62dfa363c3690a5e16bc5ac80e110f62d82296c5c5060a194a272c47b018e139413f86cb0d8e2dd2272c5fb0c02274a039c4e500e511de23b80728a1b143429640a1814201ca34fcb9700e51846529807286e30dc403945cb8a1a172a306ca6d00e5182e582807286a70d4c0394605949201ca2eaca5700e506ee0dd80728a3f147c03941b7836e01ca2e1c5c300e516f62de8072837b06f403945c78c0a01ca2a6c60b00e515062a080728a7b14f403945438a8601ca29fc60d00e514ee29d80728a7314fc03945218a1a1db20e0c50d038114762908072893f14342e3429f8a1a0a7a1bac51d00e501162868044810714342a640818a1a0dd203dc93900e5010e29c807280831434308403584ca17c2006c26515d900160068004801f148c19d836309f2150c2748072801b0a743d440058f5a020c03d82ad0c1202040028319143900163d6860d00e601ec30487d90c420104021829705b617543e98005093e1dcc4b8860f0f8e27fc0b787ca800b0014006800f0e5200d43d445538cc2268201fc47b094d00d603d87ad0082010c14b82db0c121f64310826d0d3e1dcc36882b1022e04545168775134a1dfc4b086cf0c1a01cc30787c70baa1f4c01f87b70f7e00d413281d3039a151c2a5818d0f9a1eec13f89c904be2ce4061833f02fe154c4a1469f8f5a1834039804100860a5c16d807b0c121f6431085d50fa6127e3098043007e148c4c4407b8f5a020403d8083155a003c002800d093e0bdc55c874e8aa3018c3b7449f943a1eb214ac6350be101ce0398915093e306c0ba889e80e72134631884d00e61542101c5710e322a82039c84d054e227c10189230fa201cc46a805d082201144858609124e12c438d80e1052a03b4078869f042223fc0e981cd01ba141c291818d123a1cd4309867d0ee61dd4417875b134a15d453784268e371f4442682a718b2227a34fc84d14621c6c4a283db18922052208c0f318b101ce101892300e611741f285370c261df439984cd0c12249c2588c60849b0b3c50b8a50843b0bdc15b41c9859e2eea0cdc46d13ad063e42d8b5e828f19dc0a3897e826b0f9454a40cd88ea26c2010c34f003e008413f4073909a311c06688ff109a01cc154829d0ff221ac3e8841b020b294408289b881bb10fc5bb40d3859e2bda066c0cd102a213415482a7159d03361018923109a1f4423782a7018e227c154829d0ff221ac307890b15aa25143ba87710c2501ce1018923109a093403980cd0a46311c14f8acd034a09640698b9101b9034e10180cd00e60a7c12688ff109a311c05a87d1059a2bdc49281c901a62212066c84d049a23fc3098775128a033440a83db031d03360668927049a23fc3098775128a01cc05a813512160fec542892505a6066c63287f883370aac44f86590c75033606684b1026a242a0a3c19b154d04d60a3884c819b080c491824d11fe2134309877d0e6603342648641185a02d43ba8945150e1dec380877312e201cc47488bd0f9e1344269846d07d2249410e82cf15210336126884d11fe184c3be87330ee625c40398a3b096a221409a8815019a318a0cac19b0df104d623784d080e7093447f8203124602d447488bd105e04d43c686130ee61dd43be875b12e225143998a870d3e22146258195124a196416289271522104403984b515fe1d7c384861d15bd1d7e42686e706da2e740c740738f9e22f4474884d0406248c3098775128a2a1c3bd87010efa1ccc3b9897100e60874258818e843b2bfc10e407380e622e210ecb6f043a174a208c20312460f943098775128a2a1c3bd87010efa1ccc47488bd0f9e17642e88241048e104425a8b5e882316b4208846b16dd1a7e12688ff016a21343c686130eea25143b98135054e072444f82a9053a24943fc886b0cb2249c310869f0bfa1034237816910291a7e426826d0d320fec63041958406248c34f884c826b20bc12688ff0406248c05a884d026a22146238195124a1a7e23685790c620a743c5886b1446183c56a890a832b0b1431d418f9216051e14e860f10d504d612688ff0406248c05a884d11d222f43e7826d054e0a7444f886b0ebe04d40e489250c6e18ec2b1858f05a2238c40a844908de1e3430987730efe1dd43bd86d112e225844a2870104fe2a0c34f818f032a19c46268221028e19dc45cc24711711e36426820312460a7443582a7113e0aa43fc87d10ee3148c62f8acc8393213414e886b0c361c546304135909a02d41018923049a23fc47488bd0f9e0ed409a89250392186c38a89270c0e242a0e4c46d0ed628940e4475f909a09b448e829f14bd0726543862108da15e43b8876b14f61a7c0c781950f1a17f411a8942826b213405a820304da0724309877f12c209fc0cb81351239072614f81358b3a18da069c1350391033606680d316050936426875f110a09b41018923049a1fe406780d70e6a0a9c14e889f10d6183c0da890b146606844d488d5159a184c6268b9f87ca1df43998a958962134a519c84d016a248c48e8aa10efe258413f818d032e20bc12c8a09173e073a3afc84d18c6))) (q (ReplayFast.packedGroup 6 0xf4c1ea83d1079e189c002880d04f223b42958b2f15c60af43cf879b12c21bf428d81b10d621b942c381fd04fe030c05b866e84f327a42a388090b2606843e9850283c30f4c1ea827911ca149c0f087470f32108447682a9053a0a9c3f6885f1126099430488f5162a19243308771058d09e613c88ed084314ac0f086cf0ee62ada163c62110f109e62a382a9053a0a9c3f6885f112609be1328b8d1786202436c425b84ca2a7a0f0c3d107aa14520cacb71058d03ce0ca858480431de442489bd0f6a008407940cb81da059c304808711ee0bfc065403f84b6093c04340218f1a1de40108b4304b200fc48981a5023b1f340dc8a59137100fe3e888d10f1a1de43b481e111c222dc3e4860912361854309877f0eea25844d28949007e23ec424862d146e11a45b8845d08fa1be429f84e9023a2eac19d84f704de09fc05a8105084104763c6876903c2184c3ba894911c21f44468884916e2269430a87c909d22724307827903260474483403f8c2a00fa3e8c78d0ef201743e889170a961db23e8c78d0ed20784309877512922df450a478d90ce0a7442446838d06104a3bcc7f5055221223b4c5270a7d1d7e11b81c08c9b152c5c843eb876e0d2c32683ea8d2b17dc5d746318a5614fa010c021109118362bc87790c61160e13287d080431d7c55780cb02c220b414e875f155e219c48d80cb004226e40b8808681e705a4409402183c2238445b87c901c203b407880f3120e14fc2e089130c1a23442978369112a184c25b87730efe1dd43be875b166a25844a486f308522acc2da85b7146e18042c186f915d21b8c010808c8c1b15241088b8d16221da22e0c52709d22a2a2b0c2270b7515761e383c3072d11de1ab805d135206840d389db0f75105e3c6832582c209a20f4c5930c1907864248919064a0a9c44d81e1105a07a4243829d0552219c3fa84171226065c23b85310aea213419d873909fd11de4168197090e2bd431b88150ac614fc4a9874112c209fc05a810516ad105e44d8417122e2bd458744178a7e183c02280dd11a214bc43d8a1483d31d7c0f082a7123207a419244158b7a15820f4c82d0d2a07a41ae87ef1226065c4de88d10a6a0cec4da853e83d307a434a882d137a0cec44d860f08ee105c20a855d10da17044548af510f62634421487b920e21ac4684843986a244a2e0c417082a1574436884310da183c022890701ba2344304891b02e222c42e0891710d707c45e248438676244c0cb89b48abb163c2ae855f15762e543e6821105fe06e411d44778c1e0e9c44d847710d6158c2c78843122521ae29589070c6e22a430987730eea07c44d288d117ce21aa2e0c17104ca05842e085f08d2b1a5444d486d8a5e149c468886b931a244a34ac695137921862c7898c8eef15043bb45c18b82021a3bbc66104ca162c2de85ec8d2b041420e80cf01ae1da43bb8694909b1064084841e88ef2bd458c8636875310fc578438b8cc22a6a0f0c2a712320c943af889b03c20ea4167863d15ee1684475838b0346067c3b4895b019e10fc5ed438b937a0b3c31e85a10ac62bdc12c8553122e11dc52a8419019e035c1c5876888ef244c19d8843037a11dc0e6805306c5210e29884e90e7213e21c5c1b5039a073c1c580830a7d078644d8591180e0b3c31e82a90fea09643e6817103c2084c10a81a3152d154e1678552905f10fc4984325864a0a9c44d482785f60ae2192c2a90649205613688810f970b1417b82b70dae2ed411487ca864b0c9448c87f5102a084414e8867060203c435f8296902b26f43b8888104da05a440988fb018e1f344dc81b90206074c0e68523031a29723c6c32d0eef0bfc3e64771858a1f423b6c6c90f990c96192875f85521fd2192c9bd054e226c48c88a915ea07a455b8775134a1dcc47d860f120e0fec0f888d100ba1afc19281d30a92244c2748be7166220b41268880864b0c9410886c781e20a5a35fc1b90f990d7e2ff8775128a1dfc4b0827f031a25420f8c6cf0b5e14ac1b48b690d8d07a614e853f10cd070e0de8476831302ec064877682430da45598bc9150103ae3ad86cf1635005e44388a103e21ea417b8121002e213c15487fb01da03ac0b888f682430bdc36b821d031207a43e683d8815f221c450876d03e20d7c49481c30992213c14e886d043a183c29f80af121a005c25888950242061c4d488d682430a74154886d0ff6093435f87950b4902be00880af109e1b5c3af40af802e0484057878c86bf157c1af41c3922e2bd40e141f183e222841afc21d0f5107c6450855f06be0f243d482f70dae213c0f887711886169412687348ee3035c39a41f18abe002400383a50b422cdc0f88085024a168e0b483d88793125c243891e86bf22843d4855f06be0bdc3b8881486bf0d7c1e485a2902b107c06b87ac8f531ea44364005800a210a208c00508210936002824c820b00140824809800a316a3fcc005175101a600280688fdf001447347d9800a30923e9c005131d1f460028afc8143001405047cf800a26ea074c00501d1046600281188f9b001452847cb800a21823e3c005104d1efe0028808824300140904251800a09421d6c00507591eee00289c2874700141d147b7800a1fba3c3c0050f0d0c5600283148f0300143c04269800a09a217dc00505f5021e00280868f5b1cd442747a9853a) (q (ReplayFast.packedGroup 6 0x144c59643a98fc621cc0b48804850f1f7c1db883881f30a7407c86150752214207cc287084603e402282a3053a27fc3cc8c3112da184c293829b908a1f7c41f80dd10950a1e14e83a910a2185414d8bc507f603e425889ff0f2e1e743818a31173a0a1c28786a8875303e4151829d05421f7c41c83a90ee625c45e08a3d106e0ede0f0884e87530a043098ab70a4614bc293884f161a20fc1a6c26504b619842f6805d030a1d7a07cc2a3053a0a8407c84070fbe20e41db8851069a20fc1d487730c2627bc29b884b109e198434f43a9853a0d3441f82a1054603e43ef83b710a220e44b88bc1106e078442785370752184a1a6c29d05420a8c07c87df107212c42a1834d0eb625c45ce864f06ce16a428e81bb0f990d3614e82a1054603e43ef83b710a220e41a68621106e0784427861d0c3e0de441d84b10e5a1dcc57f86130cd21b9c1b685730e3a1e6432785cf09a50d3614e82a30fbe0a8407c883907f612c44ff829b0f2e1e74386872d0ee61c0c3098a31173a0a1c354834d08de219a1dbc3fb09621854551846d05361e74572870d0e5a1c0c41f840b099a2e7402e854315b50d361fd8ae50dba042e206840b099a13d41db834c81f30a8414e82a3050221143ef8839021603e441f83a90c2627bc29185371096213c52682650e9a06dc0d085d487530a8414e883905461f7c25887730efa25c43998bc115ba20dc42881e116be213a07cc4230a86017421f80f901ae1d340db8a0903a2096c1d4881d031a213c4258aa10aea14c43b9869513f1042e150829d10720a8c3ef84b1019e21e4428810b058a20dc5e0879d0f321ccc4b68443107e10fc5d6841a8887184c22189ef0a6e212c436884e82170a7443c885105461f7c15088390962042a221c45d092e121c0f680130eee213a0f6c53708861c9a085c0cf000e1f3412981bb03da106c20f863d087e042c3ca83630a7a074a0f6c45d092e121c4c280130c4207b441b4879853a0a8c3ef82a1107212c455187971292203c433c169100120be42588450fbe20bc41f88670a6e213a436c661161d219e2c9863c90bf09e419e47c986a61f223e8c2650fa20f4c19644bb8cd612ea426c54706c1212642982a7053a22940028870908709e426c44a78a6a129a420c29d10a5168e17b85a30dad1f263e887c8905b152c1f88396902b06ec4f846798b0215b440a44798a6a0d0427c8bfd09fe2c742fe84ed003a02e4205867908ce11e43334409928a2694205841307fa0ffc0628409102b064437c4813928a2694594480d879e18da3fcc7bf0be11fd629f88628fdf11dc31b47ed83320d1427e47d182ee1eda08bc115022e1be23e4c32d02ca08423dec25d147d025610b8213012a08c60a982308f6b05940bb80868c930fd4324479f8556009a1e0c59707811e6e15488448f1b152c2f6477987e20e52118c231010d15e62a585788e8f0b04196817705f516e63ac85b88e1315ec33446ff890611dc1d744f187a605dc0b284f08dfb1204498409381260732371c6e30cc507960f285910425065614e853f10ad01d603a819481e701d4079418980ea06220a3c075028d119603a84648acb01d42b246f980ea250a372c07516e51b6603a8b5a817b01d405e46af80ea2f4a348c075117519ee03a8b5c8cef01d4507467580ea1a42337c07512fd0e7e03a839e8cdb01d4336466b80ea19d2334c0750e11199e03a86fe8ccb01d433d407980ea01e2331c0750df1197e03a86768cb701d44b7434380ea0d0a32bc29d127519564df8844875f1f0c009801500160eba06dc12901b518b615487ea8c57099419645b18b6209042eb45878c12181c43245858d9e1dcc4f7453b8a76287a2c1c3cf00420fc42c987428af30fc42fa452d94aa107426283d080eb01d4420451b879e18ea278c08704d2170c2f944e78a4a1ce2110c621044100ee01d866e84b7152c12d44e38cba14b226fc07f0ff1137621f88dc84f3198413c44c98992199a26dc4c90cd1111626484448943132425044d9899219aa1fbc4c907ed0fe626483f8898b1324262402189ce00820b9c173004105de0bb802082c7058c010416582ca0082242c4850041120e24180208903120401044d789ba00820bac175004110c62188020886f10dc010444188820082261c4df00411306271802087e30fc401044bf89b6008224ac4d90041124e2618020892312fc010448f898200821f7c3ef00411236246802088ef124c010443d8cb6008221dc491004105ae0b580208843125401043d589ae00821e9c66500410f4621e8020879f123c010439b8cbe00821ccc657004105be0b7802086a7198c01042c78876008215ec5bd149509e632a865f185909be2ce835283c30b14330858280eb01d414e853f10bd03d6379877d0c25032e21f847680eb01d447a829d0c12217a03ac1e109d223942fb807515c61e644b682a9053a0a9c3f6885f1126032c55b88ec8197151c1328bc3171a1b6433280210cc223c4571879712921dac315880f08da158c4068503169603d4065407583c213a447284f10bee0aa414e82a70fda217c449827911e22c543cd86fd00ea23b42a3826e80ef26e43e6407580ee01d41e983d507a20f3c2958b2f057a146c2bc81b104921abc35e4279854e224c14e885f05521fb40f084e911ca13c42fb85ff11560e6c1cc80770f7a) (ReplayFast.packedGroup 6 0x1640288c190e9903a638c803101d1015e07880ed01c2061c211822900ba152429f89a7008a1d340d38057020e0742114c83f0a7e14bc56241cb83960a5c0dc82290fb22002114c229049b18240e34229839626dc114874d019e02cc30484df029e23da114c1cb0c22014c06b810d087e20fc297867f0e6218240c389350c221e9c41d885309be12c446088f706362f542db85b5028619ba0e5c291030e108c07d81cb045202141848313106e071c429894d080e1e644b6824d0e9a14fc0228c31023a0a6c02e87cf1542213a126c53f1862047402e8ba284531824114830b09be021a114c07702a60c620e5c6090d42014c16d8187038e214c3c3815309be074c043852306120fd441b41c7908a018c42941878c1e061a0e2c36712d1027655b8a9d0a65015e588809d00ad061e03b8c151131047e059811f13ee021a0abc24f17050516297811d80ee2572083c1b9010d04160da81a103162e3411487bf04ba03c414b830b157a07ca03bc0770206071203bc60f030e05140ba807701da1afc0ab821103a6148c08e8169020a069c3a687490e52184c4ca83da820b04140b4814502ea01dc07086bf02ae08440e985230a7e04740c681cb04b6182408388471222204448488cf018e071c1a0861303c213720e5c10502e205a43e6811d00ee03b40c387d3028a05d429f80450d7e055c10881d30a46020c1c783df07f20e941d383a3024a068c30482ff093e184c11d877d03ea1ccc41384d5058a11bc0e5418782ea041429f80450d7e055c10881d3028a101c08e8009030e0684126854b0f9a05c417f86090476127c1d3836507f20e3a126c11d0342061c35f81570422074c29f8083049a17843e683270475093635f81570422074c08e81a10a7e18240a28175020a01dc0708523031a05a408388471222204448488cf018e071c1a086130f961372083c24d1552041a126c83f11b6202c1d58b4107b508ae5e7885282b32adc2ba815883972044115881a838f11bc0e3890f09620f6c5a2870d0e2e25144b889610eea09fc30985fb0a222cb20e3c615177105160a2876c82af0c0436341458a7e0514208854b008a093421f8157071e05d40b883f9078610620abcba30a92152c08e81c70396148c19d87d3030e05d43048ba3082214fc08e818d02e21f343db89b9047616a424f83b102ae26d44908909110618842f18b2c89cf09b434044dd8efe1dd44b089a513922efc508884a849b14fc08e81450822152c2a484dd038e23e448088fd02ea04740c6853f15421dcc3ba8971134a254c5d88575120620a4126819f10fa1dbc30480ed120a2fb414b44dd808a00c40d184e7087e13740ba8171071e0f0c1fc44e7920223f4422882905eb139c5f341458c56051429f860f11f218244828aa902e9051631588090d221b9c0a286090e41051629f860f0ae6148c08e831d050205ec0cf81a10106173430487d7118e20cc49088530dba1aa4445814505ea1cdc40d8b67109224aa354c11d03420bdc4db810501fe2f1a17ac53f09d20da408e818d063a0a0413681450d861cdc13f89c912a62eac05b833f0ada01dc37c80e10d51051613684e906d21b44367825f0a2a08940d886b30daa1d642dd862303b60abc62a814505e91b9e34888090a7e183c3158523023a063437387c511661d24423817b033e0684415808312121704274890f03c21984002887f102209b431081750c261dcc3bf87750efa1b444b88961134a1ccc1108a2b04fe27244a98bab016e0cfc2b687830ce22f5432f46e782ea1b86554853e8dbb2bec4f7892b0eea26945b346d9867e16044fe46a98c4a10045e64691823a069c01686908c57047446688090d521c2c0d3862a8d5304740d0862b907e14fc08e852311a6020c30488db0c561a4608282e48c57063405a802d019e1c2c0cf88250b8223640f088770d8a28421fac3f507a1071608e81c500b21edc14b461f909e151c42546038c2617dc4b545d58a5621aa1fac61307ea2322149c4b105250476129811c8ae71824488455595520d4a289c90d0a262442287c6cf0a1e2434289c7931211143e25882931202205c1ed884e89eb09f440244cd82e6058c04340dd8c1e0374215c0450a7d0ede627863685f30f441e7895a850725c4141836d165a1b9c30e86688507191434c83b705050a2614e801680d71f8c3ed806b12b10a0e2aa836d01f31ba43314017802e214430a80f905c220e425882a30fbe05a4549880084a7094c3e640e785461f7a06fc53d149a1c6c1d64041909e2c345c4401781f20b8453984b101f20b8417482a301ce184c3be87330082037c00b829d106d005e25884d103c20b1422e8169102e11bc48080170c79037e3f287e30ff60b143308ad68083039c309877d0e66010407c82ef05e212c426680de8217198431540e7896203e417082e900820a8c14e828908561cb4073870d05060bbc178883b0f4e20e441b82870cea199416285370a621b84321883f05f21c74381879909ea0fec57f86d90c062cb42aa8691021513d64258523108a20bc6078a1e885712c43ad8a31085620dc1b382870a6e14c414d44cd87d2134a073c83709a60fa414340df89621dcc3ad80390846305c3be873312e22e7c32180e7154a037c18d8b6e888711fc26843b792e21d6c25885fd076e1092020c6410502108c02043b78bee))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc1a0832f11961df43998775134a02a4121847f02fa254c2b6866b09561c94221447f8c261dcc367875b054210a61b48515044a232c08f803b0d6a100c03c84290297052c2cd40a98a6a184c3b986cf04be13a41b48515044a1d6c5528427068a0cfc1a0832f11961df43998775134a1dfc36d809d08fe15b44a98191054200ec201824f015210a223fc6690cd61d5c39285bb08fe0c845eb86e488cf117c20541fd83fa20d222cc40b07fe0ff437c4227844e1c1a229c2230361109e29a86130eea269427484fd05421dcc367877d0de606640c882ab025e0da40cb841c8147118c051441d855624b40fec1870fbd04be08f804f0d161ad2051c5350c261df43998bd70ada13a43b986cf11961dd44d2877f0d4e1b6c04e84d509a2028c198832f0e7a22b427e822503fa0c840a686470eb9028e2c0856d09d214d446583a506f613f40cc81ff025e04cc22980a30cf10e9627488cb115a1454112885b0b761d743ab84af0cd10ac62c0856d128a14d41a08b170811045e31082b11626045a098c3fd08ce102a075c34108261c5c38986a7128e22fc5408199032216040ff8117026101be4f583f6802301bc1d2801105a22244168883901d60b4441c849b185610fc20d401180de0044448832b907e0c66154829d0fd607d603b885c835318b441f4011874a25ec1d28011035220e4154816b0fc903ae06a8c2a8023004441c89cd1085004600883a50126198407581f5063225942d2832b109e05a439a432b893625942af85630cc2237c1954351848e28e2195ca8f083e106c19d843f17e6087429f829f156e1dd419589a514d2212a195c7730eea25c44d283271242220c48485af0c422cb2193c53106150c660fa80d517e6024c330831901aa25942d2855f043a0cac05a82a90fee1f8c273853e863303543d641f58cc20d5c5d28319064e07d44274327974a0c9c195c7df04362be2193cba506ae0c640fac2a912b206fe0d089a881d70e9414080eb140a06fa0f9c29d109506fe14e80e681d70a7420e4011874a15bc61e83510ade23cc0d489f5074e1164213866111be126c19383a7083e03ac008853f093e1f1c19581bf047500460f981f5135e00445f04459884e1b5c10e82f70ec5109e499841d908e2be400bc01710690bc63308845053a0aa443184170fe1023e2d7836b0dda1ba420e8a1b0ba6023c1f1866505e219ea20ec5690af6132c5aa8662882315ec2e843f591f20a24431406f80de0e9644b835986b20e063cd87f086b301dc32a406f87020b440d4835911be05a449980050cc20aa43fd87ff0c1e01bc3f9435985a206a446f835910a6213c10d87df00ee28141d1c835002e211a1c0c839053a30ac42b818702d614fc55489c486cb0ed43e143598936300a18dc1bb03990c6624d841e8617065c27f42ff84222a7a114c1bb153d024e0498229103d043e13982e90c420ac4087898282b711640ad84c485ab0d5c163841885731734418878c853710c420d4291858e1bf2127c557164d093630b86290afa199a122c279161d08be29a861314c61dd2114c29d1039054610e87c7045e168a049c81d012605420e5c3d30af106a61a9851a82f7138c3da415190460a9c40e4127835628bc0de411f8a2a146411281b081270aa404940eb81a203641d140e58eb61b3c0758aa50a32039432d40dd890e1d0a059c4870831024e03b87dc80df2f7c29f4059834a024c02bc2cf0dd5014e1ec82b880a30a5c5f0817702a2001c00881a9039a046402f403f80622ac2019c54b0395002600480fb004e281a004c00901fe00fc00480d7019e1d340da80d500a2014c425807702e60a5c29f860902c608c43c38853010e30640c581d313ee20740c6803305aa214428d839b109e0914107403f8012035c067874d02f6014c425883b030e0a04023805d107e182429f885309d214a41b489ef112a1dcc3be84b70d9e1bcc4568515070216dc2da833f03621adc3334009801201441e880531575002602883d100a6212c0868b9501da05cc04380090e9a3064304881d10a600fc0198851079e106a019cbfb107e152c2f28542801301441e8810d01da002401987d3083900ce02883d1172a05cc043816b00a6212c0ab881d005e0f3c246885100de1824019885306b22fec41f405380a20164029884507a2290a029c05700b2014c02880dd02c602ca06ec3d101ae0432059c051108a018c4298173062a23da02cc4f3016603b407880dd109e187c02c40dd940e061c031884501ba20fc083c5d50a7d02ce50384f3030e108c07d853f008a02cc03185d5053502ce503810709e60144427861f020a1d344b983d1019e02cc20d811f02d6058c2408126839701742208778820f05cc028c1870846072c07680f1049a014406e853f0452151c0834229830e108c29f8059020f2e6c50340598f7e04145e1874c80a3072c0788059010e041c028853e820f061c30488530962072c070810680b3061c30488530962212c0e580f101c20164083c5230c261dcc3ad8971084e17e4596853f155216bc622883e80b3061c01f805d0dc220fa01fc1b903a2074c0c6823d0f7e00fc427881d041e14fa028c0591096061c12681cb01da108c02285270c261dcc3bd86cf0e02041c41f825f035601440e9881d04ce1e92083c059087e01541ca874d036a1b32028c0f101da) (ReplayFast.packedGroup 6 0x67c049425d84ba024a166c2cd0125107629a83410e1d102630a87b083d7213c39a81eb114201dc3d44401914207ae153884e836706cc0f5818a83bf077c049425384a61dc21f6c1cd039e017404140cb8a92032a1f4c18710ad0f66256861307932cac3be436f8b5e14ac18f436b914622d4406435587e215142fa424982d6201a0d7c483092207f2025c3550095023e27485af0ee61dec36789710e022d8c0d782e106d6023c37686e90d8215942e885d307d20922052c0a506dd0b3e29a861306821dd420489a505622c72130c5a1059e198413081f706ed04f61f086d881a7034c04941078a5612c4310813c81470b140514005820e00121c5c7b70659041e1a98344800b1f7c1e487fb18560e2c49980050f961f6c31b83d90fee16742c789f30c121ffc1f680b516da0a4414d810687db1f8c30787f3020e152429f8ab707da0a443f843ed8ee60fec1af8b30820f1fcc08387ea87b30f243fd853118560f6416780931266184c3ba89a517ce14fa1c5cc2b071618d41ec438b88421f6c615838b0392024c1e78b6d0fe2117434d87e3126609b41e487fb0c621b1413f818d032e1fdc284833b0d050f8e1f8853909e10f261e4839b161e1f7c4998c3b0fca0f8c1e4837704ca0c8c3da81b90c1e01421f1c39b079218ea1ecc7c912650f261c5858b18761f941cd82650af20e2c2c5854f079e10843ed847708ba30ec3f2839b0d3607243f18093079230ec3f2877707150f263ef8b6d0fd61fc43d087e701d621343fb43c587de1fe21cec609157d0e2e241847713e50df62c58597075d03de30780f6845708ac29f437b87362c3a1a7caf701250d1661587de86431654049421f8bb2087c2e8400985561f7c150800910690c7e324861285bf151c53041a58a9206945c842c187062e141bf42ad8c162c3c285869e812b09841678599012a0cb214fc9770816173c1f181e70e190a1e00a800b00260ce2141c2ab0fed098e0d28092849f17cc1e2809987ee1b3403f8099038306140e042438f82174211fc4ef0ab508ae40c89dc843b12cc61c4201854220e20fec3f1087a00820fdc84b0a6a20fa0f3c4b112e21d6c59682e10c9e17ec2fc8283084906c613982e914590606130809282ff162c608417d892e0e2a0a8c2c10125052e5fb8800825b27b4049412590ae226414488a4823f15141cd83f10bea17ac11684cc8223086c3ef40f5859e024a05ec4e906820d1c05e40af85520a743ed807710050296374856481471f2430480770f960bdc29f821d0dae05441ec80a501462cdc1d383b10b1e28d4250860f131a1a943308b9b0c5a1554054c2a90fe5029603b82f70dae0f640d587cb0c1214fc33087c9053e184c3b987750d9e26943078513014a02a414987ac815308ac49040a58f96198403b82f70dae0f640d586090a7e0a7c3e486130ee61b3c30785130eea25140a882ad063a1bd4052850f05260f2405785e6814b01dc35240a381a609640d28057079a0bdc36b815103ce2b640a78013024902764288287106d01e619786e3069d01c63ad84010d3211442cd404f89d214d4027873900e9013e274853513660da427485350322013c03c871f0de20a84155812e809f0da403884e90a6a1d143a586cf134a1bcc3b984f906fe023455b858105560fb4346804e80f30da429a807901ea023203cc25f0a6a13a40c882a106d2145411288cb023e10a435a83331742052c03c40758a6a1fb2038c535013a184c3b987750efa1b3c4d28733084e0cbc19f807500e208fc12182a101460294054839d04c60dec1d240a989d214d4465865f0d661994395866f0ada254c0c881b104be145c2da84bc814b13a429a86130ee61b3c465865f0d660cfc197877d0e661dd44d284d109a6118c1bd866f023e15b40c88952814701d429a86130efa1ccc0518463160d028e29a861305560a9c15087730d9e13a4051851506d207f2051c0a306d20602051c09d0a6a184c3ba8427065e0cfc038823f0efe01d405282ab054e0a841a289a50d4e1dcc4b886cf0eb622b4054856d12a606440518111007502a633487570b762f440fe40a5863e01c2051c19103f606c401d812d0d620294053824f0cd101c603a85350c261dfc36d842709d21dcc36788cb0efa1ccc04e8321044e01c4456825f0a2e0dec1be817d09a61a140a68647015101c629a84e90c261dcc36780750efe1b6c19082270542109c1a2833f065e232c3be87330d76028c27b819103621acc35b80710cbe018434282df040a0df433385590a2901c615582a700e211fc0fe40a38a6a13a430987730d9e01d43bf86db0642089c1508427067e0cbc465877d0e661dd44d286bb013a254c2b680a30cd21ac43ab845302fe0804030866f0dca05342b084d306f61452131c26309a90b862568b5480eb01d40c0c2a1054e10720bec5350c261df439982df073a13a43b986cf1196110c359817d0eba191c32282e109a2134c226837b0d3222b40c0811e82fb14d4309877d0e661dcc36784e9095e05f426884d3089e11341bd8699030222b2221c7590cee16ea16fcbd707ce098e22584d282fb053416f84d306f6047a054c66504c501d6213832f09d214d430987730d9e1dd44a489a50eb60da455280a90afe0a844a9807503221acc08f40a98a6a184c3b986cf04be13a41b48515044a1d6c5528427068a)) (q (ReplayFast.packedGroup 6 0x4bc5878593079e1bfc08f81c702f60d5412a82a5099a001208fc5930736004428b8b0f0dfe0f3c41c8c2b023e05ea0fec1990cf104be008804f0736173413d858b101a07f413d858b07361444097428b8736144400885cd03f909ee09783f10022145c027839b075e165c2a585ca83fb11640c9c51702721e7c0d78838825f004428b804f073604bc1d786ff153504be0088517125e0e6c2c5880d027211643cf88911072004428b834109d20e6c2e681af038202bc06381fd0c7e1174209870d0e261b3c3788947117e2eac615819301f60a74097836907d107f6063834105920a744398621055209b4002894f07d107061cd8421081d06be05d8c2a82732b9c44e404f8736013c2a7858b0a1e06bc05781c1058a03d40ba80050eee04e40bd82a90a1e0e6c09c884510761e9c41b883f109603044f280ea82f30e6c0bc41c187362fa20d7c39b08420b445fc417b8b160e9c426417987e214e415e413984ca15e2090c4eb0ada13ea04dc0c108a9013e1cd804f08ee2a6a027c7d505520a74002807712750046008804f013612440bf82a902ea001204dc17b0021025e32b87d4809f00440ba801107360e7404b804f0f69025e22583ef18a6120c30482a31275013e12b8aee80230044027847718a5013e225804f0f861824145404f8022120c62940118022112c1cd8597013611e43e184910b0607f4010889711220f7c02780968137165c2c9801108960e6c15382a1024204e4248848301ba250401080970136211209cc0150016004c1d94121889606bc00a800b0026138c19c803281370f7c027c60901350046225839b0b9a0044247849107aa2c3c0908597085222d447784e308820f4417183c1009e171a090c01107aa314a04dc39b161e171c3288637078a158c1b4809b10d20a8444e409b89d214a4523404f809e1c8a04bc65300ff177431b40118982112c1cd80110ca6171403f8097010e135c266814f1536116c271409780220e6c32985c50c12171c26b809b012e18dc2ed80e880ff17143048857099a0a8c1ce40118736189c2e6801102f205cc3c3807f112e0dac09c812080ff0e7403f830d053101fe203839b0b8e0dec18b860f00fe011403e844682f300441558173000904e628d82b51519048630483168023112c1cd812108b2146c1cc83d10382165c0a981790272004454684e282430c54225812104f6120c23b828b854224ea13dc39b0b8e048415580050882250418a8b0f0f0e19442f883c50852013c150886882430c541cd85c710ae0dec44e87870c0e19442f888990ac60a8c002844111220484145827a88f3120c23b87c286f7112c1cd837b09e213ba225c5bf0736112c32984790c1228a2027c341009d116660e88968897162c2df8458878b0e6c30383c50ca6112c44c847982ee1e021e2c49109260e6c303847911de165c1e244798b161166629858b0736124c24a87f888970a842c3411b9072046c451442b853a1eba205c2011069012e1c68395009600a2158c2b108f10ea6511896d08162d44309430b8736146c5c5880c85bf171c28b4125832e049403b827f0d96252c52e852702ea0f6c4cb833b053a09261b88864824b065c03b829d10ba14d409285fb04d618bc0f0886e824b0d0413f89c70d9617f44a58b928177145c203879f114202ec203879f018e049414e885707d2108c5c3842b006504960cb88910a6a0a7442b83e901920b7a05dc517080e1e7c0b580bb09d2153406481248177145c203879f02d602ec4488249032e0a74203879f10ae22841f48423085603ec3b483fb015e101c3cf86130ee61dd43ad8b31134a0eac1d484fd01c20b2c19d8c1314021c6404340c989d214fa05dc3410a6a101c3cf87b3111a065c30987730eea25c44a289a5017622fc185899d09fa15b42c080c9031217dc2768459089619c418f8bf50b710926203879f11460a7427283e912f20922272c57f032e1392299c07710dd05ae0b580ae81ab035405742cd859a02ba28bc84110a629e4429887100ee1bea21dc43b015d144e0638a8682df05bc057450f86a620320eec1dd18a902be057850f10010e661cc880c834b09640d2451184ba15e2287c2a7100d02be05788008a17151c5f587b48a13061c43241c188522032074c1c103a501f603e8b530e3203a45de44f78f421eac03b87b2814f029c34b44e3802a138a278c59d0fdd13be24187c289cf0ffc05c840c86931e2456a40bd869202f2271c01300160aac3a942838506227216fc3410e09024e4cd809284c3098404941f985be024a0d2c1a50125025604a809280b30164049401183f200420abc1570125137e4f0809280af015c049405183f201420fbc1f701251376410809289a31d1c04944c78f7a024a0f2c1e50125131642f8092867b0cf404944bd8aa6024a0e4c1c9012501a6034809289673064049440f881e024a257c5e7012512b64478092895719f4049449f83f2131a246ca9901250946128809286ef0ddc049427184e2024a23fca090125118e4f1809288a307e44d1420b8416024a104c2090125113e2c88092889b07e42d341e383c6024a169c2d30125096612c809283df07e40f74215842a024a221c5a10125084e1098092842f085c04942d783f20b5a21ec58d012510a62cc8092884f167c049420d841a024a164c2c90125068e0d18092833f) (q (ReplayFast.packedGroup 6 0x540f7828b11de002c00982890a7e1d4200ac07d090e125c3bb801480fb01f40eb884480fb0044021804b058a0b4403e81e9031a182c19d85390cc218d40858265012a17b43ef85c30f99042e06389970e2e258413f853f04d501f62a6807c812b14fc5f2407d812a14fc03e40958022012c16880f5058a0a2429f886310d2215441a826d004e24ca025c6610c72012c021866104ca0cb40a98539021617cc1c382990129042e2e1851f12aa021a04ac3f30bd22744043407d90ca0a744234029871a00a41ca404b8096198404a8043167a06ec085807d010d042e0a9810a8097198431c809500862cf429c80110a3a1774025825b027315342224095802219845a6863b092e18e42c5854d11de0a2429f8c0a8087198404a81390086043e31d848702fe18e2021c0950272198402182c5106e07ec3098773021e25c40bf81c0839316042398065067e1a4a0e0c54104ca17b42d4875501e104e6330809502720cf41bb80f50392098424382a913e6105c14e8c0a827302540e081390631010e00882ad0b26010c4ef85bd00dd07063308777055a070209cc1390cc214d44f78197053a1dfc3ba8961134a083c162827d0552284405a877702fa09c449d807713e509c624383b714a9083e3308777041e18ec15482d8841f198403b8c0b0c7504e633082d107310256330869f02720cac04a81d70022198410780c7158e0706154829d03821fda10bc197018e257c53240958cc2211419581390d3e07ec3308095041f0b441074095802211bc3098775128a2c5c3d3884b045e05ec0c68094841f047c31d41398eee04e20dac54114b504e6330869f036a0c64330869f036a04e40ebc29d0fe904e6330869f0272004418e89ef0eea2514533853f03a30a742a841b580221e9c41d88450faa20fc425817f076a06d407a82d108de0b3a0dac3b50cc218fc22e83cd06aa08bc167818d0302085a0c5c5390b55043e3b98971090e198431d82c5106e1b4408780f18a7e20d2012c02505020fa4397883903160e94448853f038e14bc2ea8aa901e209da0c5c72f036a20e4012818b112201740df81c303a2073444e854b047a065c450820f038d062e3978839038e14fc14083e9155217544508011020a228c080c5c1113903c639781b5004a09c4439861b04da03c414b82db0316075c344861281e303c408084b2874b06d402e84ab039a03c43c38296873b10e402240d587a2035421d841a8737035462b405b87260e3402d83f887330dac31d438586aa047c3e142d78f7e2e02094c1290941050609482d680db04a403641238252048a057c141015d0b4e16980ae86fb1084057437b890a02ba0aec15d015d057e0af80ae827f04fc05740d981b202ba0b6c16d015d059e0b380ae82d305a4057436b893602ba165c2cb015d0b0e16180ae85a30b4405740d181a202ba1adc499015d0d5624e80ae826f04dc05743398c821362194c64109910c9e32084da862f19042e443158ca6145a187c30f0a2d0c1e1838516860b0c1428b43138626145a17ec2fd0a2d0c0e1818516861b171428b430b8b7e145a184c65d0a2d0bc632c851684cf181c28b42398a520e9203ec26700f901a611c806883ef0e9c0fb400f89e6003a171c0770a15016612c8058826711bc09941798c4605e215ec53714fd02563308094856b0ff423342b18aea0c9a11ac569046909d6004827484c30e9c13042a5886a276a150c2f108b104162a38104839709940e542998a8220520fcc32103f10a2e2c58414834f069c1ad427b8a4e153213bc1db114509d641c829d07d108262c28a7483b700440f5406b892e1372034c0af0fc601ac0344133818204ca004c2a70011022e045838483b30aa43f841c78c12145a0d7c45f07b104e60d78139053a070603b8868835f0aa43fb41938cbe19bc33881db04ee2862037c06f0bd5013e1e8804e82f315b434e4125921e0a24437411f891602ba07fc489015d02ee14e81f480a330cc451404f8902106a008c011009e0e6c24180510c7500460bb801080a303fc05d8005002201443db8be481ff0ca400840dd8b8617b2028c0dd0176013c1cd848300220ddc58787b500a202ec5f2800481bb02ec002860f17c901460dc8050817f030405f8844817705d40084027818e0492011c5ff04ee09d401186708023004400482a700232c840088517004e1e7c00885170736013c2418b0f004e04e43078839112e226405d8429038218fc06e80af0592224406384f506821884136894f0a7d02ee00885170736013c2418b0f004e04e441c88970b9a02ec1548004804f009c1e880051846009c1e882ab0009009e01382ab1845009e008839b009e120c58785cd000a009c2078a03023d009e027800500220e6c2418b0f0b9a009c26680dd0852047c4ad830b083600bc18480ff135e0eb208fc11f0a2d03761cd804f09062c3c406828a804f145c58785cd01ba04e40138839112e02ec2148636825f07640ed86f8823f04e401388390176225a027c0110a2e0e6c027837d101a013c22c804f025e004428b879f10720e6c0bc83af07de04e408f85cd0a8206bc23141798736047c31c854102f105ee4a289a5056105e6027812f00220e6c08f84590b7a10542e685ed03260822097c11f009e004428b839b161e164c0218477079e1bfc0bc8360823f004428b804f0736) (ReplayFast.packedGroup 6 0xb2c31f411d8cd219d201fc309007d006612b801880e304dc15d4051819e035c3a6401980a20064106824d03ae01c423a8259040607ac184811d0c36083c17e81510659047623a8ac105bd01c60288019041a075c038830903d605a414582cd02be05b40b141098a862e42028c20d00a22144080812c80a3019400c820d05e201442464071859a096403840eb886a0b9455d816104220c6c3e6408b80ba150c04540e582be072206ec53f15a502e603b886281172e54108811a8033006416f4071865a05b406e40198032019603282570fbd019615481c713a9015631d8639023e05fa01fc051064a0cb200cc20d049a075c00c8527007e21440668168807f01dc2938169053a0334437401983ae149c02a824d003217342ba82f5010620fc4f783e50ee61dec53886cf0e0206342ec823d039e06ac12f8267108d006610682f10c4e075c293805501f613a418e824d03d605a408e80710f4e20ec04e807704ca20d40328845021e05f4133884706d204f404580b902c205c41fb8087061a0c542f8852d06760d8c00c803f035603942b18c1e81730c8c106408b841a05f413282f100aa093406b836302c205c41fb808702121064186829480cb09cc29384e908de0d040bd808b0e8a1bbc03285810ada03ac05c80c503fa1be409788bf035a060c3a0407183ae0934106805503d605a408e812b053a0bc403b826510c605f4038856315c224ec18585f102e20fda038c20d00ee07ac0f0826b03ae093402a852702d2083c08e829d10b20c7407d84f7032e13a427d87370e821b443ad86cf12c21aec13f80c3016e099c284836900e204f40978207055a01842fc86230472166a08ec83f053a0472095c19708de085c30087a2817b2aec17281d480ab075c126805503d60bd4292820d02d202f40668850817b083403b81d7049a01540f582f5106a14942ba816900ba13a41788253041e09cc05e8845087e099c0228ab70eea269427c833b071e05c41fc8497083102f617a883b0f4e14942ba84e908de2adc53887730eea25b40c881990d9e2514409823f017a139c1a38be30df101560eb824d041a05a402e807709d20994184854b04b6193414780e9035605840c6830d05ae17b418a83df0ac612a429389530e6e1cfc36787330a320d9c02e845100aa133c2378654822713a45ee83410e2e1c4c3538947117e13e40ff813281170ff40988625133101961a0846f09d22a0459f87370e821cfc39d85f907fa0ffc36886bb129629940628065025e0acc15782ad0256044c1138191040a022c0c9406580ca0f841df42ad840e04ac15940cd8afe033214cc3df06760a5e1cb839d07210a3e51080e8823b047442e428b8e221f8a0c4c1ab051d059e4a28341056a2694409846b031105760b3815d010d0a0e2a688b284e311b420e4261830a1f4a12bc1c717c907ce0f981d6849b071c021820c84530964268420f84fa20da106c0090ecd07a61f881e90af107ce29881ea83df05ac615419d800a1ff20b1c163010d06261a08535180213fc27c8b1d003a13b40c4866d0d5606720f4c0150041075e0eb80091139075e0f9886910960aa403b87f682b70c54133815a839b057c0b68251071507260b6808682c70c3c0b141c184ea30aa0ddc83f0a5e0da430987730d9e2cd44ab80e310960b8c41a402b842a084c015806c806b14bc1e987df009a0e0c1ef8034836b05d441c418b801220e20bbc4b9096e2ba4332857d077609320b9c3e1039104e642881390051058e0ef82b6827304e40a9c009114504e603b812d85521ff208dc2290f99014e0dc805282170b24035812d169a113c1d741038022040603b802881ef1bdc41f405182e2037200ac01500a22b4a06ec307060a021a028c175002a28a2025c54b07e20f4c4c3404382ea2b4a014c86f053a214200ac53f0022005401480510796158c0258589008612041bd8459038e18543cf87e517962aaa025c011002a00a4028856308ba0a0c2938409038d00a600a80290095025629783d680ff1ff402fc2a910a1012e13287b502ee05940dc89ad0232073402f800701ed00a601483d300960c0c3da84bf061a0c52025c0290fa208341e5801100961134280853f0a8e135c17184c3071a183c022404b802200540c680290fa208342c4853f00960aa42b1845d00fe1dac3c5873b12a6212a03fc01110a1012e3fe8c370fed00a60c680150796004401484810086162429f843d038e012c03ec2ab1875012e4518c371139010e27187c28053004401440158086005403b83cb0022120400488a310721f0c26685890a7e10f40808312808701dc22e84590a7e061c21180770ac600440228033028a071c031861311461dd430a8bb68053002408d4015899a058c00a80e10a7e061c2118045006604741b4814500ee00a42408ac308b100a60dc8163002a1efc03b83cb0206074c2ed80090476157c3e1401582e623da009c2df0017002c02185390cc2004c134818b0be6021c29c81bb0a3a0e1c14c40138a7e0584569400b8cc2002c03f8013008614e41ba8015087e2e3a00ac54d0a7e24cc1d180108027010c29f80130a3e096c56940138086004c2ef804b0b2e002c43680f50a7200440148139172201745998450802719840da400b8096010c29c86610c6a002c12b80dc8017004403e84870a9a125c02580f5058a)))) (q (q (ReplayFast.packedGroup 6 0xddc330800b08ba309c41f877d098e1ccc061c3df09a9028641c8851004f03d4214802680eb07ac00c81d70f3e001c14e807513de1dd44a28a67014230f41668551039a09e409640a183ae27bc3ba894514ce0d040f5800701f613dc0508563018601dc2a840c391460fa413c82d3173229aa03ac29d000e00643cf883103d601ec61582a900e901ee003801900f601dc437885d0cc2002c246805d0a960a3a03dc01903ae001c451889110ae0fa4214827900ba152c25882b900f6074c2d485270356180c18f40a183ae14d44d2800705ba059a03ac007097a1ff2015c1b708fd009e1bb866103c207dc0b4848d02e208c40154007804e075c003802d87420062013c019004e00b400381d7014220d43078075108d0286013802d001220e41408ad302ea001c00c81d70aea27bc3bd870116d603c400c8289108e075c0038575003227bc3bd870116d61532016c02d026600b414e81750032002400381d710ae0fa403ac2090a7d00b60eb80070032065c00485cd03e615d44f783e50eea1df43bd89a50e661c0416e82b1154e0d4410f833f053a0aa427b818e804f002403a80270142030c41a853f0032075c00385cd03e6184c3bd87010eea26942ba85af09d229c42e9802d0ba1030e41c817505460672050c075001220e4428883b004e001c2e681f303ae15d40508835014601dc3e48837033a0b4455080c10ee61dd43bd86cf12e225144d280c308aa29dc1a386630d6614fc003801903ae15d453888c50f26064422940a180ea00240138281036a2b4a03ac02700120a7405080751122044442e407580ea0334088c0770265033600488a308b20f3c1638c2b014f009420d40a1804e0a7400482a9033a02840fa889081430aa40ce800900ea029c03b8c2b0a8606f420380070b9a07cc1f481c3088201741dc81d30c260d9c0508b790ee5029e0eb819702b2001a03ac7e902ea24ca013c0a700ea001c00c8027106a01dc08840c3800e00640eb84eb0469009e00381d70aea065c538802703ae001c2ba8019032e29c42e681f309622a8434a87730eea1dec18f875b12e2269438085b313fe13ec1a885fd084a087432140a78012006414480070b9a07cc0eb85750c261dd44d282dd053a1e9c04ec847011e153203ac0091072075c0038575032e29c4097403186fa0b4431d402d89f2066412383ea802b00540e540278a7e153443240238a9a2262003c01903ae001c011884f002221444ee878b12da06540eb8019002205ec428402383ae006401180270b820372013c023000e04ca011c007004605d40984023800e002413b810303d5001e095801903ae009c427800700461f7c1158be48047075c00c89dd0f161cec30a8475094e20fc0c5857f0032075c03b82650a96017441a864d08a20a240c68031108e254c1b84007804e213c41d87a7003204ac0eb800910a220e400984e90a4e001c3ef8ad30c26028c3b9877f0efa1dec10789710d4e1ccc51d883d005a044c55481730186006431089710da2075c331866b00461a641108405014e19bc08a8c28805b075c00985270c261dcc36782650cc220fc2a5802d031a073c08c8127060216a419685ed02aa053c0bf863508b500b600c81d70a4e184c3be87330eea26943b986cf14e204842b185810bea17b41ef85a9026e134a003c0fb03ae009c00c80091072213c428801309d220ec3d3812b00ee027441a82e904e60a244238007107e27bc3b987750ef61b444b889a502e606c43aa80750ab2045a003c26500ee078400986610a96017412d864d08720a3c22880e9046e05841968007005a00c42f68123021a0e4c0bf8635085a116a061c5b502f102de03b8834804f006409581d7004e18542e08475094e07ac14e84e5019a148c5d980dd038202e40b180ba804f04ac0eb819700320aa40f5802718562b4c096853f0cc2149c538860f0c26158c31b87f308ba12c41e44027853a006409e8027001614ca013c13d00ee075c0cb8019027a060c3098775134a272419d8a710b0204843be87330efe25843b98009053a0aa427b802903c2083c13586211422009c05a80c3016e02e43c18bad083d060e14e801903ae149c005853f10dd04f600c800903ae065c13a842b027a04bc2118aa90c26011444887750a9601744a289a507b6272422c833b1321058e02e843f04ca022c228802d0c9904f60eb8527025d04ae00c81d7025604f42bf8163146e1e2c4b68183032b2b4c0c9c0910c25060e00c81d702f715fc51b878b12da184c0eb85270a7e05d42054163803204f40eb857f0256058c3ef8be5135602463b481d680a7014c072404d809a0f9c0484163825604f40c581d70afe006430a8077106a0a244238151180a1024422845d0735054613d81d6827b04ac0048839109e214433082d104ca05a43ef8be5065a05b43db41378996255a095c0190256075c154829d0b822b2c0b481318032075c2e0812e825704c409581eb003230ac005812c82670aa40ce413183ae04ac0f58c2b032e29c42b1812d05a22e22095c12b03d600640978077001600a2097c009032904ae0f58009025601dc0e8412b8012075c0cb88a304f204ac22c836b159229c2095c019002209e40eb852709d2065c53886130ac61dcc3ba877d134a1ccc4e788bf067622442a5805d052e0f7c14e83e907f62d24598845d10e6) (q (ReplayFast.packedGroup 6 0x10ac005c18b0003000c00088af066a0cbc19980070032075c005836b06ee07cc30987730eea269427c8563095e21d4598883a801700044618001001620ec03b82a90fcd002e00c861503ae000419a8333066221640058527003a0b7439b86cf0d320a1428c401d83ae000400c800b000e096442c832f0ac615c40f5801d0f721cdc3b989c9054627bc0c687e70c9a229a00ec00700d1002e42c8019005a0a241414001803a002c00c80750001002e313802d000e002c0f5836b06ed0076000805f00020aa40388007003200b416687a7039a0ca404886130efa1ccc29f8bff0032075c000802d0122184c3ba877312e2001c07d8087106e029c01a8a3b134a1dfc343896d0b9a0c74001846108e219bc33680890d1e1af436f87b70496057c47b80e1003a019c02681a906962c2408c401d809203f400f801d1391021e16680c280e301c40438834814f075c4a48b70810f0a8c000407185520002034c2cd02be05b412882fb010e077c03882148003001c1668003005a006405380a50002189c03b87f106d612f4307806b0c7a1fec3f9844f020e01a44f94001814a006405381d709d2001c1668003005a05a43d087fd0c2a149c3ef8259039a0ca42e680c50c260f5c3b9877f0eea117423084710da225c45988961129200d451d893f16e21abc335839f01121ae43db815f11ee021c00080f30d2e284405a80ae8003000405581dc815f06e401680070032108c5548b2d01621fac2d480af0232082c11d40c5859a1f8c061c2f700a5029e29f80a582d22b4a04ec0d901a21d4a046c35b01fe27ca02ac3d70031000e016840700aa002c001801900eb086c016400380ea1f7c03a8019080e1e7c41c807700ea1e9c03a801903ae00b429886130eea2514046846f162e20d4144809d005a00640eb85310c261dd44a2808d08de2c5c0d7807509ce1dcc367800707ca2b1c052822f018a13a42d780030c3101d600c81d7005a14c4309877d0e66023423783dd0eea251458b84e7134a1dcc4b886cf080e1e7c28980c7169e103454185fd096a01d414084f716de051c32582270a7d01d60eb8531011a00b400c86130ee625c4237877d0e661dd44a280c7150612d4209833b081a17f45a783db14ce144c1ee8b1709ce269436784070f3e01d45b781470c96089c17787e104922172046c08d050200640eb802d0a62184c3b9875b00aa101c3cf8007014e0d1445183e9075603840618873020e14fa061c2d318260572053c08d005a015400c80a70ffa14fc051860f01831f8c08387f2814f01dc046c019080e1e7c04680a7107102960eb802d0a62184c3be86f30eea001c1a08167014a0dfa053c08d02d21f7a04ec019005a0a240eb85310c26101c3cf809c81431534423408d88560a740b487e080eb0a7427b405580321854203802d03ae0c4402a402d803200b43cf808d107201d40f7408d82de01d60468075005a0d62046c0a7014201d40eb8007011a07ac0c083d315a6134410789d90f1625b40c9408d88f600640eb85310119029e0508075000e06741548be510a203d43e440a182ea01d2046c571081101f612c810880eb01d4016845900321e7c03e82770c2a021623d883904ea031c53e407d803201d4016845903ae1e7c0038839085609d40638aa10efe1dd44b08945133e224402e84cd010a055c259818d034628443a7887301da27da03ac019005a1e7c61e403585d616dc5ec402d806a01d403e81d7005a002441c842b0012228c1e783d1014d01f60ba807580fa01d4046883900ea30ac046c0070266214407a8353079e2d34585863e80eb00d401681d6806b002403a8035164101d605083d1000e07ac12e80750a96017426f8ba304c220b203ac0a1006a07ac03a800903ae061c21183730192224401284cd043206e404685410b861472046c01903ae27bc3be86f30eea25244d287730d9e14d43d9888d07a218541b488950a2a16d40bb897d0119028601a803b9856062a01ac17503d60f4c003825d003201d430a81d7006a0b1c02581e90b5212a41f18527063d00d603a81eb00761f7c00381fb107e20ec3d3801907a6075c30987730eea1df436789490de62f9411487d10a7e20dc16689d7127e2dc423e85630c1e211c1b4825f037622542d48225006a2ba201dc01903d60f4c0eb800705521f9c3f58535053a2b4c11487e304da14fc274860f0fe627bc1b488950ee61dd436886cf12e22cc44d2822104be255c2018bab0c8e0ef401d407583d6002413b8103002201fa02ac00b08da075c20e800b00aa01d405081eb018220fc00381810a9603c423680190c2a075c2938c050c26158c2b5857d0ee61df436787330792132c4ab85a9018617ba060c0e7014311b400c81d705520a743f0876907ad01d602a800b03d6075c03a80a104e201d441f40a180ee001c00c81d70a96017412d84df106a06ac14488470a9a10e40a884e9184e07141dc4075800e060423680190c2a075c25383d70176148c293811a80ab002c00c81eb0f3e001c4188c3d1072075c02a82711121015600c854b00ba10ac0e081d303722e1c0ae400b83d6001c005890308b203d415040278302009a005c0190f3e01d40f580071062002c050883910a2075c4f78775128a0d0400380f506ee198422e84130fbe030402a40a1800e0282005c1eb1072214400c80070852) (ReplayFast.packedGroup 6 0x2343c885fb03d609fc132818d172100fe0038043012203ac02e800f08ea025c04e808d03d6096c1328309007e148414780e90282289c0ad82be813b0a741d1409781220404048804304ce001c02e800f00ee11d421c86150ed61e2c3c78a230e6601cc49e81eb04ca030c0c287bb01de043405a84d50532265a048c09100fd024e4bc81c68123010c0458ad3012602443f940938552211c048cbb3038d023630680068117183c5694043808605ba013c0270395010e0b4804280e702e432a4047801e0bfa021c07f00862b4c02382a90946071a023c04315a6011c41b81c703361e3c3998b2513f5014e007825901e2073c0dc80e4808f2b4c17b82c300a5010e1c08ad300fe033c0078019008e0aa404e804300e618540e34073800e1174046893d016607aa023c0cf001e00643ef814b00860d6c07f87d5016607ac10d81c68087006420f40078a7e001a018c0470fdd004e1a9803080170d4c049400785be002c003879f1396004c0214063805a0f1c045402385a2303416880cb0c76047c3ea401385be004c005802280a3032c1c2401380e6004c0058ad303d602844318859106a15344328051017607b4575845f0ee61df4399809080a301cc0058ad3014220d42a6886510b2218c00980ab00a20b14168885507b61c34579806280a301cc009800b15a602844318859106a153443280ab01ba0de40f580a7019a0314028809681bb184c0d780630ee5033605588590016218c009844900c61c341ed816880c701741bc84b107f607ac3ad8b9d06ce018c57f846b0e620ea40b883f8818b12c41fd863d005a117419d829e81430a2414e80a081231d6c2588b9d15fe2d7c031c1e706da16b407c402388b2018c42b8289004501ce005854d07460fd409289791419002e29f800b05bd005e1b5839a8017005c0058105019a15341b980dd079e0f44044801105f2029c062810900e602443e9802c818b029c1d883ad018a06dc02681028213011c02883ae820b041400b842b0745041606e842304ea005e16f80dd02ea002c00b801303d6037405c854d053a219442e8b9f15d5040e18b822d039d03661b582d301b1002e16f853f001503f61788092819b0f3c06680c9058e02ac07dc051066d007e00f81ea8017002c215802901f605d4005829d02d2203c23a878f0e6615344b3886481f724cc005400190da0002006c00d000103ce171800081e3098c00040ed90c20002075c1a50001039e21380008127024c000400380060b02070c1f90001037e16a800081a7034c00040d9869e000206bc2450001016602c800081a3041400040cf837e000202bc0570001033629d800080f3000c03c40cb97de0002064c2910001031606f80008083000c02040c39786000205ec35f000102e606580008167291400040af967a0002055c26f0001029e29e800080e701cc00040918c0a0002047c1a70001022e1b080008113264c000408791120002041c975000101f6521800080f70d7400040758d5a0002038c98b000101a65f8800080cf000c505405f92c6000202ac003161901462c78000809b068400040498a8a0002023c59d000100d62808000805b140c000402b8a0a0002013c3210001007e2a38000803b164c000401986ae0002007c5490001002e29f800797ca1f7c41a820105be20d402f8174800713cc000c00900022234001800700ee1f9a003c00900020aa441d40038012000442c829d10750006001801d0002116405c8001053a000c4224001803a00b400c81d7000e002c140800f1072009c29380010c4e007c43983e91552041c450883100f5000601680190002054c23a83d6804f14fc005400f801601dc00e400b8016003c215401f805a001c0248018801f002c00e802d0032075c003829d04b200d4437802703e607ac30987730eea1b3c4d2800f0f2606ac1f6818d095a007c4e4400f803200b4003802703e6184c3be87330de603d412c800f10ba04d4432843501d6035c06784ad0ea200ac0f2804718162dec15e4035853a00b400c8001000e075c30a84751842129c293800f0175007e067833b16760a945a3400f887e01f404580cf0959002e41c801d0032075c0168007106a007c1448259108e10d4026885101ea002c0f58067006a2bac41f805d0a0e01440cf818508fe06ac3c98745134a1484109856308862c2c00780b280a310d402a4035803207ac2d7801d005a0a2442384350f4e000400381d70ee61dec04789710e020de43aa8b6b010602f41078563006a0142033c019005a017e14480a080ab0144527874c809b0004016847500a900d60f1819f0425007e0eb8527005a006400bc0170141007600f8035003a30aa024c4c50672042a00ec1d7000200b400380190552007402487fc803b00b400c801d0001012629f84bd0c1e028c3fd87f3020e09f201ac933003f000c4228839005a001c00c87df003e03d410d800b03d5007e0168ad300020064428801d88ea02441eb400b8cc2043a000c0030002116401680070032002c169836b001218ec19c82791071002e00582a70016007c00c800102a6185400e8281005a075c003803514e2063461583e909622aa41b7889109be228201ac53f0039007e00582a70002054c0eb8571001610042b180190c2a00b4193801d000e14fc2938c2b04ea12c4554831f112216a415c401d8002))) (q (ReplayFast.packedGroup 6 0xe0048001001a001c20080131072005445180d704f202e400f852f001e019c001849700de061c2d488c0802f20e414e802510ad0056000800d01722242009c00900021d9c0048001000e003430a80b9112214bc1eb8c2108ba0e6c44c82890962225442b400f80021d9a006c0010075002e15580011845000e5908001800205d45698003038d0016003877303e2002a001c00102ea001c001800f0a56184c3b9800d15a6001c00285d50c59003600385af000a20fc3ef8b5901c607c441a4003800205d4001400b800e18542d787730eea25c44a48bd9156a11a42b385770019000e00180a90026000c0008005001604cc5d3878b12da2bac0d4400b802a000400580130006005c0968615000e24f423d81d8802f0054000800b0026000c09680070002001404080070c2a10c429585af063e24f4254845d085e0a6c01780ad01b50056000816e802700040ba800f83d60004569800501e500360a684ba800700044238175011500060018001038d000e0038001002603f4178800f004600340b48253002a2bac4b6829d10aa08fc003800515d61df4379850d0eea25143b9875b04ce21941ed83690006005c55286e28007001c3be86f307ca14ac133886506d2005c0014023800e000400982f1001e001441f8ad304a620dc41a80fd15d625b411f80070efa1bcc3ba89450ee61b3c3ad8005107e0f9417880230f4e099c42384e116ca0da400d8aa5002e01e423784e70685005e3be8733126d004e007801715a600540b48aeb0efa1ccc1f280130271005e007885115a6001441f8aeb0efa1ccc1f28169002711d426a400f801a01dc006800103d6001c1848005003e0994127830d0f9900360328001800e004c00085af0a562adc3b9877d0ef61b3c37987330e021cf4006800f002e005400cc0070b5e0f945b580370055005e069845d002a001c55b877d0e660f9426a4015800a02ea007c007002600040068ad3001e2f7c307802c801f0014316400d800e16bc55b877312e214ac367873d0ef61c0400287a7107e086c3ef800d003202da006c007156e001441f83e50efa1ccc069845d09a900060098001001e004c006800515a60054003400d83d6010402a8661001a0b42000c07700010036003800501ee1df43998c5107be0032009c017001e01dc0098029000e0014013852f0175004e0098006802f001c0078005002e06a4297812d004f11b41eb4017800e003c009c00510a220fc2368094801f001c002800f00ee004c00ac1a915520aa46174013800e001441f8aa913f5003e0078ad3002a004c4df4001800e00140f5801f0cc2007400082650bea0f0c04c4013800e001400985af0a56005c14e885d10b21eac30983e50efa1dec39987010061005e00380e701b203d4035825901e2015c034821300da148402c4013800e00140f5801f0cc200740094015800e001441d87a7108a20d441f83a30a5e00542d783e5002e009c396876100632dac015c5d70b6215ec2b48247031d009e003852f0f4e20ec4b887650033001c2d782e107ca2dac2eb85b10af615a4123811d0cf5005e21a807d002e03d4035825901e2015c0b8806c802b001c002805503d6007c330801384ca05f404c800c801f2b4c052800f0052001c002880f0f1602ec4b686f6801f21440038005107e14bc309877512922b4c4078168800b00140ba800500ee00140098007001e00640b4801500e62adc14e8775128a0f6c5094015800e005400782f104a600640b4852b01fa211441a883708de2adc3b987750efa1dec4b68673128a1ccc380823f0056009c1338071051a211a015c27302860b9c58f8189008d009e00387a71076158c02f8449130209043e084d4801f001c0b480eb003216bc295800f00e62adc3b987750ef61b3c4b889450e02009c14e83db018e14244cb80bd08720cec28a83670041009e003805d001e16bc2958015074620d421c8755106e0b1412980270aba18cc09483b108ae127c0154027800e0054162805d001e18f45488161143608441ef8b91006a0a5a00cc1eb000e012400a801d0699004e05c800595a6071c00380150032001401381db0a562b4c00980bf06a6002c2d7879b156e1dcc3bf87750ef625b436789710d4e2514380873d00620aa405187a7106e026c11f88c515a20bb4337824700c2279c2e9403196021042013c01506a600c406482c7079e03ec287401980ca00640458027005a00e43f88b870fbd00e605f879b08de0d22013c08b15a6001c140801505a2009c18e81eb0b5e14ac55b87730ef61d6c4b88701182e0b84029802d0962041c1498039147a2cb409d822302920bcc30e82430e121b4a016c0a9108d009e00a8661015d00660038019002a003c01381eb005a2b4c051821b018100b6076800f003201d42198487092e0a1c02d4027803a00b200ac02700fe0054013c03f02e900860078a88802b01940038615011a24f40468615007e009c0f583f100921dac3c28971002a0f4c01084a902ca09a459185f2804f00fc0f58049004e0e2456986c90f69009e003803f086e0114021802715a61f4438c804b02820c8c0b287b511ee08cc05882be811b0234021847b07010236003803f0116011406f82c70032003c261838c807f00fc0808090807f024403b80910172010c23a80970122003c075803f106a219443180c70e2a) (q (ReplayFast.packedGroup 4 0x71c0038001001a001421180450baa2adc4488775088225145208020801f05ac006400b800e0014000800b1072000c55b8775128a070451483db038e001c00085cd0672041c4e0800100a218ea005c001041a000400680050026228c30a808502d5000e00781c7001a0004002800f030e000c0f5801d0022002441c82790c72035c5c3813e800700240038001001a000c04f81eb0026003c0c38423008a00cc0a2889101c2071c0008007000a002c1b482811146223444a861309721dcc3ba875b12922acc3518464800700040f58015001220e406b8003003a007c0318001003a023c3a7804d010d0056004800f03d6004c000800d003e03443a780c304aa1332009c00500020034451800f0126061a007c00114510016001800108b1000e004800d0002001400b800d0002000c1e883cf05f202243a7804d0832013c03d81b30999001600380010006228c00a888d001e28a40098ab7000a071a009c0070002003400183d11452133400a88a30a5e100400f80d104aa030c3a7895b094a071a007c00d01aa000e00480070002000c295888d002a2bac3b9877d0ef61d6c36786f30e661c0400780190419003e00380010a5603c4539800d000e000400a83e50026228c203885707d200941b48b6509c22a9401e833b003601e452a808306c9) (ReplayFast.packedGroup 0 0x9000a000441c800300160704514800f018e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479494 : (runProg 6 (evenMask 217) (s2479494,get4 s2479494 0) p2479494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h60 h64 h80 h84 h90 h92 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479494 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3962 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1097 u30 30),(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z327 71),Z4058,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1341,Z2356,Z3335⟩,⟨⟨Z574,Z4136,Z574,Z574⟩,Z1585,Z2586,Z3674⟩,⟨(R u1 Z825 1),(R Z1842 u44 44),Z2772,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4001,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1145 7),(R Z2169 u122 122),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z389 1),Z4075,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u60 (R u28 Z1401 28) 60),Z2377,Z3424⟩,⟨⟨Z644,Z4157,Z644,Z644⟩,(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z2643 u113 113),Z3722⟩,⟨(R u84 Z894 84),(R u101 Z1889 101),Z2799,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4023 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1186,Z2267,Z3211⟩,⟨⟨Z453,Z4096,Z453,Z453⟩,Z1528,Z2414,Z3551⟩,⟨Z703,Z1726,(R u84 Z2680 84),Z3783⟩,⟨Z969,(R u101 Z1932 101),Z2836,Z3920⟩⟩,⟨⟨⟨Z261,Z4040,Z261,Z261⟩,Z1223,Z2332,Z3305⟩,⟨⟨Z493,Z4118,Z493,Z493⟩,Z1560,(R u80 Z2477 80),Z3633⟩,⟨(R u80 Z790 80),Z1760,(R (R Z2748 u113 113) u125 125),Z3826⟩,⟨Z1053,Z2022,Z2890,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1104,Z2126,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,(R u28 Z1347 28),Z2362,Z3341⟩,⟨⟨(R u80 Z585 80),Z4141,(R u80 Z585 80),(R u80 Z585 80)⟩,Z1590,(R (R Z2592 u113 113) u122 122),Z3701⟩,⟨(R u65 Z849 65),Z1859,Z2780,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1158 71),(R (R Z2194 u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z401 1),Z4080,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u60 (R u28 Z1410 28) 60),Z2382,Z3486⟩,⟨⟨Z652,Z4164,Z652,Z652⟩,(R u80 Z1646 80),Z2650,Z3756⟩,⟨(R Z915 u90 90),(R u101 Z1895 101),Z2806,(R Z3904 u90 90)⟩⟩,⟨⟨⟨Z152,(R Z4027 u90 90),Z152,Z152⟩,(R Z1203 u20 20),Z2276,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z460,Z4102,Z460,Z460⟩,Z1535,Z2435,Z3568⟩,⟨(R u7 Z722 7),Z1732,(R u84 Z2689 84),Z3789⟩,⟨(R u84 Z1008 84),(R u101 Z1937 101),Z2856,Z3925⟩⟩,⟨⟨⟨Z287,Z4044,Z287,Z287⟩,Z1228,Z2339,(R Z3313 u124 124)⟩,⟨⟨Z514,Z4122,Z514,Z514⟩,Z1566,(R u57 Z2490 57),Z3645⟩,⟨(R u80 Z796 80),Z1773,Z2757,Z3830⟩,⟨Z1060,Z2031,Z2901,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1123,(R Z2142 u58 58),(R (R u123 Z3050 123) u124 124)⟩,⟨⟨(R Z360 u16 16),Z4067,(R Z360 u16 16),(R Z360 u16 16)⟩,(R u123 Z1385 123),Z2368,Z3384⟩,⟨⟨Z600,Z4146,Z600,Z600⟩,Z1595,Z2600,Z3710⟩,⟨Z871,Z1867,Z2788,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4013,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1169 71),Z2250,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4086,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1470 u30 30),Z2388,Z3500⟩,⟨(R Z677 u30 30),(R u37 (R u1 Z1672 1) 37),(R u60 Z2658 60),Z3760⟩,⟨(R Z938 u20 20),(R u101 Z1901 101),Z2813,Z3908⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4032 u90 90),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1210,(R u37 Z2290 37),(R u123 Z3255 123)⟩,⟨⟨Z473,Z4107,Z473,Z473⟩,Z1542,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3589⟩,⟨(R u80 (R u71 Z736 71) 80),Z1749,(R u37 Z2703 37),Z3806⟩,⟨(R (R u84 Z1020 84) u92 92),(R u37 (R u7 Z1971 7) 37),(R Z2880 u64 64),Z3930⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4049,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 Z1245 57),Z2343,Z3321⟩,⟨⟨Z525,Z4128,Z525,Z525⟩,Z1572,(R u57 Z2503 57),Z3656⟩,⟨(R u80 Z801 80),Z1799,Z2764,Z3854⟩,⟨(R Z1072 u69 69),Z2054,Z2909,Z3951⟩⟩⟩,⟨⟨⟨⟨Z35,Z3978,Z35,Z35⟩,Z1129,(R (R Z2164 u105 105) u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z367 71),Z4071,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1395 28),Z2373,Z3390⟩,⟨⟨Z626,Z4151,Z626,Z626⟩,Z1603,(R Z2618 u59 59),Z3716⟩,⟨Z883,(R u37 Z1873 37),Z2794,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4019 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),Z2258,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z447,Z4090,Z447,Z447⟩,(R (R Z1496 u89 89) u125 125),Z2401,Z3524⟩,⟨(R u80 Z681 80),(R u101 (R u65 Z1698 65) 101),Z2674,Z3776⟩,⟨(R u84 Z948 84),(R u37 Z1907 37),Z2829,Z3914⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4036,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1219 84),(R u101 Z2317 101),Z3294⟩,⟨⟨Z484,Z4112,Z484,Z484⟩,(R Z1552 u90 90),Z2463,Z3613⟩,⟨(R u71 Z745 71),Z1753,(R u37 Z2716 37),Z3821⟩,⟨Z1028,(R u101 (R u71 Z1997 71) 101),(R Z2885 u64 64),Z3938⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4054,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u28 Z1290 28),Z2347,Z3327⟩,⟨⟨Z545,Z4132,Z545,Z545⟩,Z1581,(R Z2562 u58 58),Z3665⟩,⟨(R u80 Z805 80),Z1818,Z2768,Z3861⟩,⟨Z1076,Z2061,(R u57 Z2924 57),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1098 u30 30),(R u57 Z2080 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z328 71),Z4059,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u28 Z1342 28),Z2358,Z3337⟩,⟨⟨(R u80 Z577 80),Z4138,(R u80 Z577 80),(R u80 Z577 80)⟩,Z1586,(R (R Z2588 u113 113) u122 122),Z3675⟩,⟨Z833,(R Z1843 u44 44),Z2773,Z3868⟩⟩,⟨⟨⟨Z61,Z4002,Z61,Z61⟩,(R u7 Z1146 7),Z2170,(R u57 Z3123 57)⟩,⟨⟨(R u1 Z392 1),Z4077,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u60 (R u28 Z1404 28) 60),Z2378,Z3425⟩,⟨⟨(R Z646 u69 69),Z4158,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u80 Z1635 80),Z2647,Z3733⟩,⟨(R u84 Z902 84),(R u101 Z1890 101),Z2800,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4024 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1196,(R Z2270 u124 124),Z3225⟩,⟨⟨Z457,Z4099,Z457,Z457⟩,Z1529,Z2418,Z3563⟩,⟨Z705,Z1727,(R u84 Z2683 84),Z3784⟩,⟨(R u84 Z997 84),(R u101 Z1933 101),Z2839,Z3922⟩⟩,⟨⟨⟨Z264,Z4041,Z264,Z264⟩,(R u84 Z1225 84),Z2333,Z3306⟩,⟨⟨Z503,Z4119,Z503,Z503⟩,Z1562,(R u80 Z2479 80),Z3635⟩,⟨(R u80 Z791 80),Z1761,Z2753,Z3827⟩,⟨Z1054,Z2025,Z2894,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1108,(R (R Z2138 u44 44) u58 58),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u7 Z340 7),Z4064,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u28 Z1349 28),Z2365,Z3357⟩,⟨⟨(R u80 Z590 80),Z4142,(R u80 Z590 80),(R u80 Z590 80)⟩,Z1591,(R Z2593 u122 122),Z3703⟩,⟨(R (R Z859 u89 89) u113 113),Z1864,Z2781,Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4009,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1163 71),(R (R Z2195 u44 44) u59 59),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u1 Z405 1),Z4081,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u60 (R u28 Z1413 28) 60),Z2383,Z3488⟩,⟨⟨Z657,Z4167,Z657,Z657⟩,(R u80 Z1652 80),(R u60 Z2652 60),Z3757⟩,⟨Z917,(R u101 Z1896 101),Z2807,Z3905⟩⟩,⟨⟨⟨Z156,(R Z4028 u90 90),Z156,Z156⟩,(R Z1204 u20 20),(R u37 Z2278 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z461,Z4104,Z461,Z461⟩,Z1536,Z2437,Z3569⟩,⟨(R u7 Z723 7),Z1734,(R u84 Z2692 84),Z3791⟩,⟨(R u84 Z1009 84),(R u101 Z1939 101),Z2858,Z3926⟩⟩,⟨⟨⟨Z293,Z4045,Z293,Z293⟩,(R u57 Z1239 57),Z2340,(R Z3315 u124 124)⟩,⟨⟨Z520,Z4123,Z520,Z520⟩,Z1568,(R u57 Z2493 57),Z3649⟩,⟨(R u80 Z797 80),Z1787,Z2758,Z3833⟩,⟨Z1062,Z2033,Z2906,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1124,(R (R Z2143 u44 44) u58 58),(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4068,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u123 Z1386 123),Z2369,Z3385⟩,⟨⟨Z602,Z4147,Z602,Z602⟩,Z1597,Z2606,Z3712⟩,⟨Z873,Z1868,Z2790,Z3880⟩⟩,⟨⟨⟨Z87,Z4016,Z87,Z87⟩,(R u71 Z1171 71),Z2251,Z3198⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4087,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1472 u30 30),Z2389,Z3501⟩,⟨(R (R Z678 u16 16) u30 30),(R u37 (R u1 Z1677 1) 37),Z2659,Z3762⟩,⟨(R u84 Z944 84),(R u101 (R Z1904 u69 69) 101),Z2815,Z3909⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4033 u90 90),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1213 84),(R u37 Z2291 37),(R Z3261 u125 125)⟩,⟨⟨Z477,Z4108,Z477,Z477⟩,Z1546,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3608⟩,⟨(R u80 (R u71 Z739 71) 80),Z1750,(R u37 Z2710 37),Z3811⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1973 7) 37),(R Z2881 u64 64),Z3932⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4050,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u57 Z1248 57),Z2344,Z3322⟩,⟨⟨Z529,Z4129,Z529,Z529⟩,Z1574,Z2541,Z3658⟩,⟨(R u80 Z802 80),Z1813,Z2765,Z3858⟩,⟨(R Z1073 u69 69),Z2056,Z2910,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3979,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1135 7),(R (R Z2166 u105 105) u122 122),(R u57 Z3112 57)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4072,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u28 Z1397 28),Z2374,Z3394⟩,⟨⟨Z628,Z4152,Z628,Z628⟩,Z1604,(R Z2619 u59 59),Z3718⟩,⟨Z884,(R u37 Z1880 37),Z2795,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4020 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1177,Z2260,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z450,Z4092,Z450,Z450⟩,(R Z1497 u125 125),Z2404,Z3534⟩,⟨(R u80 Z682 80),Z1712,Z2676,Z3778⟩,⟨(R u84 Z950 84),(R u37 Z1910 37),Z2830,Z3916⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4037,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1220 84),(R (R Z2325 u105 105) u125 125),Z3298⟩,⟨⟨(R Z487 u90 90),Z4113,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1553,(R u80 Z2465 80),Z3619⟩,⟨(R u71 Z746 71),Z1754,Z2722,Z3823⟩,⟨Z1032,(R u101 (R u71 Z1999 71) 101),Z2886,Z3939⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4055,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u28 Z1291 28),Z2348,Z3328⟩,⟨⟨Z546,Z4133,Z546,Z546⟩,Z1582,(R Z2563 u58 58),Z3666⟩,⟨Z811,Z1819,Z2769,Z3862⟩,⟨Z1088,(R u57 Z2067 57),(R u57 Z2925 57),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3964,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1100 u30 30),Z2086,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u71 Z330 71),Z4060,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 Z1343 28),Z2359,Z3338⟩,⟨⟨(R u80 Z579 80),Z4139,(R u80 Z579 80),(R u80 Z579 80)⟩,Z1588,(R (R Z2589 u113 113) u122 122),Z3691⟩,⟨(R u65 Z840 65),(R Z1844 u44 44),Z2776,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4005,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1148 7),(R (R Z2191 u44 44) u59 59),(R u57 Z3124 57)⟩,⟨⟨(R u1 Z395 1),Z4078,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u28 Z1406 28),Z2380,Z3439⟩,⟨⟨(R Z647 u69 69),Z4160,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1641,Z2648,Z3746⟩,⟨(R u84 Z903 84),(R u101 Z1891 101),Z2802,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4025 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1197,(R Z2272 u124 124),Z3226⟩,⟨⟨Z458,Z4100,Z458,Z458⟩,Z1530,Z2430,Z3564⟩,⟨(R u7 Z719 7),Z1728,Z2685,Z3786⟩,⟨(R u84 Z999 84),(R u101 Z1934 101),Z2841,Z3923⟩⟩,⟨⟨⟨Z267,Z4042,Z267,Z267⟩,(R u84 Z1226 84),Z2335,Z3310⟩,⟨⟨Z509,Z4120,Z509,Z509⟩,Z1563,(R u80 Z2481 80),Z3642⟩,⟨(R u80 Z794 80),Z1763,Z2754,Z3828⟩,⟨Z1056,Z2028,Z2896,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1120,(R (R Z2140 u44 44) u58 58),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u7 Z341 7),Z4065,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1358,Z2366,Z3359⟩,⟨⟨(R Z596 u92 92),Z4143,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1592,Z2594,Z3707⟩,⟨Z864,Z1865,Z2783,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4010,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1165 71),Z2214,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4083,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1447,Z2385,Z3495⟩,⟨(R (R Z673 u16 16) u30 30),(R Z1654 u92 92),Z2653,Z3758⟩,⟨Z932,(R u101 Z1898 101),Z2808,Z3906⟩⟩,⟨⟨⟨Z159,(R Z4029 u90 90),Z159,Z159⟩,(R Z1207 u20 20),(R u37 Z2281 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z467,Z4105,Z467,Z467⟩,Z1540,(R (R Z2456 u44 44) u64 64),Z3570⟩,⟨(R u7 Z725 7),Z1735,(R Z2694 u124 124),Z3801⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 Z1940 101),Z2859,Z3928⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4046,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1242 57),Z2341,Z3318⟩,⟨⟨Z522,Z4124,Z522,Z522⟩,Z1569,(R u57 Z2497 57),Z3651⟩,⟨(R u80 Z798 80),Z1788,Z2760,Z3835⟩,⟨Z1064,Z2035,Z2907,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3975,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1126,Z2154,(R u57 Z3106 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4069,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u123 Z1387 123),Z2371,Z3386⟩,⟨⟨Z605,Z4148,Z605,Z605⟩,Z1598,(R Z2615 u59 59),Z3713⟩,⟨Z881,Z1869,Z2792,Z3881⟩⟩,⟨⟨⟨Z88,(R Z4017 u90 90),Z88,Z88⟩,(R u71 Z1172 71),Z2253,Z3204⟩,⟨⟨Z440,Z4088,Z440,Z440⟩,Z1476,Z2392,Z3505⟩,⟨(R u80 Z679 80),(R u37 (R u1 Z1678 1) 37),(R u60 Z2661 60),Z3763⟩,⟨(R u84 Z945 84),Z1905,Z2817,Z3910⟩⟩,⟨⟨⟨Z182,Z4034,Z182,Z182⟩,(R u84 Z1215 84),Z2299,Z3292⟩,⟨⟨Z479,Z4109,Z479,Z479⟩,(R Z1547 u90 90),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3609⟩,⟨(R u80 (R u71 Z740 71) 80),Z1751,(R u37 Z2712 37),Z3816⟩,⟨(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1974 7) 37),(R Z2883 u64 64),Z3936⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4051,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1253 57),Z2345,Z3324⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,Z1578,Z2544,Z3661⟩,⟨(R u80 Z803 80),Z1814,Z2766,Z3859⟩,⟨(R Z1074 u69 69),Z2057,Z2911,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3999 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1137 7),(R (R Z2167 u105 105) u122 122),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z370 71),Z4073,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u60 (R u28 Z1398 28) 60),Z2375,Z3397⟩,⟨⟨Z635,Z4153,Z635,Z635⟩,Z1606,(R u123 Z2637 123),Z3719⟩,⟨(R Z885 u20 20),(R u37 Z1885 37),Z2796,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4021 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1182,Z2262,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z451,Z4093,Z451,Z451⟩,(R (R Z1498 u89 89) u125 125),Z2408,Z3545⟩,⟨(R u80 Z690 80),Z1723,(R u84 Z2677 84),Z3780⟩,⟨(R u84 Z952 84),(R u37 Z1913 37),Z2833,Z3917⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4038,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1221 84),Z2329,Z3299⟩,⟨⟨(R Z489 u90 90),Z4115,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1557,(R u80 Z2474 80),Z3620⟩,⟨(R u80 Z785 80),Z1755,(R u101 Z2729 101),Z3824⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),Z2888,Z3941⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4056,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u28 Z1302 28),Z2349,Z3331⟩,⟨⟨(R (R Z568 u16 16) u44 44),Z4134,(R (R Z568 u16 16) u44 44),(R (R Z568 u16 16) u44 44)⟩,Z1583,(R Z2565 u58 58),Z3668⟩,⟨(R u1 Z814 1),Z1822,Z2770,Z3863⟩,⟨Z1089,(R u57 Z2070 57),(R u57 Z2926 57),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3965,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1101 u30 30),Z2117,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4061,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u28 Z1344 28),Z2361,Z3339⟩,⟨⟨Z581,Z4140,Z581,Z581⟩,Z1589,(R (R Z2591 u113 113) u122 122),Z3696⟩,⟨(R u65 Z843 65),Z1851,Z2778,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1149 7),(R (R Z2193 u44 44) u59 59),Z3158⟩,⟨⟨(R u1 Z396 1),Z4079,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u60 (R u28 Z1407 28) 60),Z2381,Z3458⟩,⟨⟨(R Z649 u69 69),Z4161,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u80 Z1642 80),(R u60 Z2649 60),Z3754⟩,⟨(R u84 Z906 84),(R u101 Z1892 101),Z2804,(R Z3903 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4026 u90 90),Z141,Z141⟩,Z1198,(R Z2273 u124 124),Z3231⟩,⟨⟨Z459,Z4101,Z459,Z459⟩,Z1534,Z2433,Z3566⟩,⟨(R u7 Z720 7),Z1729,(R u84 Z2686 84),Z3787⟩,⟨(R u84 Z1000 84),(R u101 Z1936 101),Z2853,Z3924⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4043,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u84 Z1227 84),Z2336,(R Z3311 u124 124)⟩,⟨⟨Z512,Z4121,Z512,Z512⟩,Z1565,Z2482,Z3644⟩,⟨(R u80 Z795 80),Z1765,Z2755,Z3829⟩,⟨Z1058,Z2029,Z2900,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1121,(R (R Z2141 u44 44) u58 58),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u7 Z344 7),Z4066,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1367 u59 59),Z2367,Z3372⟩,⟨⟨Z599,Z4145,Z599,Z599⟩,Z1594,Z2597,Z3708⟩,⟨Z869,Z1866,Z2784,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4012,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1167 71),(R Z2218 u105 105),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u65 Z418 65),Z4085,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1469 u30 30),Z2386,Z3498⟩,⟨(R (R Z676 u16 16) u30 30),(R u37 (R u1 Z1666 1) 37),(R u60 Z2655 60),Z3759⟩,⟨Z935,(R u101 Z1899 101),Z2811,Z3907⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4030 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1209 84),(R u37 Z2284 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z470,Z4106,Z470,Z470⟩,Z1541,(R (R Z2457 u16 16) u44 44),Z3572⟩,⟨(R u80 (R u71 Z733 71) 80),Z1737,Z2700,Z3805⟩,⟨(R (R u84 Z1018 84) u92 92),(R u37 (R u7 Z1962 7) 37),Z2865,Z3929⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4048,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1244 57),Z2342,Z3319⟩,⟨⟨Z523,Z4125,Z523,Z523⟩,Z1571,(R u57 Z2499 57),Z3653⟩,⟨(R u80 Z800 80),Z1791,Z2762,Z3840⟩,⟨(R Z1070 u69 69),Z2051,Z2908,Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3976,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1128,Z2161,(R u57 Z3110 57)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4070,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R (R Z1388 u89 89) u92 92),Z2372,Z3388⟩,⟨⟨Z609,Z4149,Z609,Z609⟩,Z1600,(R Z2616 u59 59),Z3715⟩,⟨Z882,Z1870,Z2793,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4018 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1174 71),Z2254,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z446,Z4089,Z446,Z446⟩,(R (R Z1495 u89 89) u125 125),Z2394,Z3506⟩,⟨(R u80 Z680 80),(R u101 (R u65 Z1692 65) 101),(R u60 Z2664 60),Z3775⟩,⟨(R u84 Z947 84),(R u37 Z1906 37),Z2824,Z3913⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4035,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1217,(R u101 Z2311 101),Z3293⟩,⟨⟨Z481,Z4110,Z481,Z481⟩,(R Z1551 u90 90),Z2462,Z3610⟩,⟨(R u71 Z742 71),Z1752,(R u37 Z2714 37),Z3820⟩,⟨Z1023,(R u101 (R u71 Z1988 71) 101),(R Z2884 u64 64),Z3937⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4053,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1254 57),Z2346,Z3325⟩,⟨⟨Z541,Z4131,Z541,Z541⟩,Z1580,Z2560,Z3663⟩,⟨(R u80 Z804 80),Z1817,Z2767,Z3860⟩,⟨(R Z1075 u69 69),Z2059,(R u57 Z2923 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4000,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1139 7),(R (R Z2168 u105 105) u122 122),(R u57 Z3117 57)⟩,⟨⟨Z387,Z4074,Z387,Z387⟩,(R u28 Z1400 28),Z2376,Z3413⟩,⟨⟨Z637,Z4154,Z637,Z637⟩,(R u28 Z1611 28),Z2639,Z3721⟩,⟨(R u84 Z891 84),(R u37 (R Z1888 u5 5) 37),Z2797,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4022 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1184,Z2264,(R Z3210 u122 122)⟩,⟨⟨Z452,Z4094,Z452,Z452⟩,(R (R Z1499 u89 89) u125 125),Z2411,Z3550⟩,⟨(R u80 Z694 80),Z1724,Z2679,Z3782⟩,⟨Z954,Z1931,Z2834,Z3919⟩⟩,⟨⟨⟨Z189,Z4039,Z189,Z189⟩,Z1222,Z2330,Z3304⟩,⟨⟨(R Z492 u90 90),Z4117,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1559,(R u80 Z2476 80),Z3632⟩,⟨(R u80 Z787 80),Z1758,(R u101 Z2736 101),Z3825⟩,⟨Z1051,Z2011,Z2889,(R Z3942 u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4057,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1313 u30 30) u58 58),Z2354,Z3333⟩,⟨⟨(R u80 Z573 80),Z4135,(R u80 Z573 80),(R u80 Z573 80)⟩,Z1584,(R Z2567 u58 58),Z3670⟩,⟨(R u1 Z823 1),(R Z1839 u44 44),Z2771,Z3864⟩,⟨Z1095,(R u57 Z2074 57),(R u57 Z2927 57),Z3959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479494 ok2479494)
