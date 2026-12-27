import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2288038 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 126454307012636) (lf 286727) (lf 286727)) (lf 56628003282983) (lf 12027664488512367419398) (lf 131957302051020)) (node (node (lf 95118293049477) (lf 123158187999296) (lf 95118293049477) (lf 95118293049477)) (lf 3984766962290204688396) (lf 53331750395977) (lf 8188166204)) (node (lf 47832447000599) (lf 132504104607889) (lf 6510256157) (lf 3227941)) (node (lf 6375596055) (lf 69823350956063) (lf 495453140528414758) (lf 10200743943))) (node (node (node (lf 4630585349) (lf 131952670539816) (lf 4630585349) (lf 4630585349)) (lf 6715398561535624495238) (lf 468418346611146760) (lf 140203907735787)) (node (node (lf 1302673) (lf 13422461000) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 132506252353681) (lf 140203706269886)) (node (lf 13745439023113) (lf 34088551858214) (lf 69825364451359) (lf 3277107)) (node (lf 53330676293663) (lf 140200686117039) (lf 66528037642343) (lf 13422362631))) (node (node (node (lf 1237127) (lf 139649520484396) (lf 1237127) (lf 1237127)) (lf 15637815465) (lf 1486246157188972620) (lf 4169459615997977296944)) (node (node (lf 5436088337) (lf 16107823216) (lf 5436088337) (lf 5436088337)) (lf 26941189365801) (lf 51682885648406) (lf 3285391)) (node (lf 102815008792731) (lf 34638710399019) (lf 6510338081) (lf 3293509)) (node (lf 106113677893785) (lf 35738356260897) (lf 128108608430249) (lf 1106040))) (node (node (node (lf 110510650499205) (lf 109963645616186) (lf 110510650499205) (lf 110510650499205)) (lf 129204227498147) (lf 15906513101) (lf 1007667)) (node (node (lf 3025491222364862709779) (lf 126458870415456) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 91880723694654925561987088) (lf 1794139) (lf 3326223)) (node (lf 88521223397517) (lf 4094124077) (lf 811043) (lf 3178845)) (node (lf 6644129827) (lf 1630403) (lf 1941613) (lf 126454038577176)))) (node (node (node (node (lf 1204357) (lf 94569274638376) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 7896134315035445444742) (lf 69826572574827)) (node (node (lf 918820095555379332) (lf 139650862661696) (lf 918820095555379332) (lf 918820095555379332)) (lf 130304007577771) (lf 53331750363153) (lf 69826438225983)) (node (lf 84022336846697872777953286) (lf 8855301943827363070096) (lf 5704884253) (lf 3309863)) (node (lf 10805829783) (lf 69823216705583) (lf 131407277777095) (lf 11274616839))) (node (node (node (lf 4630683653) (lf 102266124582956) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 128107668971721) (lf 140203907735727)) (node (node (lf 1433735) (lf 131954818023496) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 6107619411) (lf 141303419248833)) (node (lf 13745371906056) (lf 12819292327) (lf 105785658223678075989245982) (lf 3244349)) (node (lf 53330676293661) (lf 140200551866551) (lf 8121098345) (lf 1695879))) (node (node (node (lf 22541129293829) (lf 109963377180726) (lf 22541129293829) (lf 22541129293829)) (lf 32438747504683) (lf 1925327) (lf 132507191877809)) (node (node (lf 11879456909) (lf 17047347326) (lf 11879456909) (lf 11879456909)) (lf 62125695688745) (lf 999917878962077846) (lf 3178761)) (node (lf 120409073885339) (lf 4501284810151336230938) (lf 141302345490649) (lf 3162443)) (node (lf 123708011454621) (lf 35738289143856) (lf 1925227) (lf 92369177608216))) (node (node (node (lf 110512261177481) (lf 117660227125306) (lf 110512261177481) (lf 110512261177481)) (lf 129205167022243) (lf 15906480269) (lf 67076786634802)) (node (node (lf 46730922074131) (lf 131956831289446) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 745499) (lf 3277079)) (node (lf 87971467575436) (lf 4362575901) (lf 6644342821) (lf 3244383)) (node (lf 24741763391523) (lf 5704851525) (lf 7315742765) (lf 92369446043676)))) (node (node (node (node (lf 1335431) (lf 13087604776) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 44535120453701) (lf 69826572574767)) (node (node (lf 385041) (lf 14362894422) (lf 385041) (lf 385041)) (lf 1062946280693907596) (lf 101553901283135817486237712) (lf 69826371108926)) (node (lf 118209782145171) (lf 3959840803) (lf 1826911) (lf 3260715)) (node (lf 14966579355) (lf 96114251527134608856825886) (lf 1071984270166769830) (lf 12214255623))) (node (node (node (lf 13221601413) (lf 11543371820) (lf 13221601413) (lf 13221601413)) (lf 468400752277372964) (lf 8560226109437932765320) (lf 8855513644349823500462)) (node (node (lf 927837191354318982) (lf 1695828) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 5704933397) (lf 141303352131776)) (node (lf 14563877015) (lf 1499305) (lf 140202833862871) (lf 3211583)) (node (lf 53330676293649) (lf 140200551833759) (lf 8121032745) (lf 14362402902))) (node (node (node (lf 22541666230281) (lf 117659958689846) (lf 22541666230281) (lf 22541666230281)) (lf 10994520702001000833058) (lf 1679437) (lf 9445818464107210014928)) (node (node (lf 14027202705) (lf 16107044948) (lf 14027202705) (lf 14027202705)) (lf 62125695672361) (lf 122060220711062) (lf 3178765)) (node (lf 981871590655615122) (lf 105015911211163) (lf 1153045214564909264) (lf 3293515)) (node (lf 8265006124671624741008) (lf 12953575601) (lf 7449960547) (lf 105563317338136))) (node (node (node (lf 7379454317793767399558) (lf 12483231802) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 59926672416811) (lf 647239) (lf 1007675)) (node (node (lf 46730922074117) (lf 139654083887216) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766697) (lf 14899962010) (lf 3244315)) (node (lf 2214846491) (lf 35738356244535) (lf 57181181870116) (lf 3211631)) (node (lf 3020234789) (lf 5704818693) (lf 7584194605) (lf 105563585773596)))) (node (node (node (node (lf 873787397950718084) (lf 11274977320) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059360931) (lf 468418346611163204) (lf 110620845065368920025317422)) (node (node (lf 647199) (lf 1597560) (lf 647199) (lf 647199)) (lf 3288719403) (lf 132505178579089) (lf 140754603065566)) (node (lf 7896026205551489900678) (lf 34638307680295) (lf 53332690001951) (lf 3211569)) (node (lf 1318945) (lf 106115691405487) (lf 7584161895) (lf 12885426183))) (node (node (node (lf 188423) (lf 123156845821996) (lf 188423) (lf 188423)) (lf 468400752277356552) (lf 876621) (lf 62129856716849)) (node (node (lf 2214731785) (lf 15034081376) (lf 2214731785) (lf 2214731785)) (lf 16040452263) (lf 1761367) (lf 3219847)) (node (lf 1269787) (lf 1384601) (lf 9371954918371161129118) (lf 3350935)) (node (lf 106113677910173) (lf 9371810785588483047582) (lf 62129453998121) (lf 15436144742))) (node (node (node (lf 79791760533807327459983364) (lf 12214796342) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 96218878664867) (lf 5436448781) (lf 9445818464106941382832)) (node (node (lf 3422724115) (lf 126458199326806) (lf 3422724115) (lf 3422724115)) (lf 35737416572945) (lf 123709622395033) (lf 3211535)) (node (lf 2214830107) (lf 12550750362) (lf 9445746397715736690848) (lf 3244369)) (node (lf 3422855203) (lf 17248559281) (lf 4501501009324950700074) (lf 13892780056))) (node (node (node (lf 95117487743109) (lf 12885549120) (lf 95117487743109) (lf 95117487743109)) (lf 59927477755949) (lf 1695943) (lf 8255266875)) (node (lf 30238247673875) (lf 132504104607917) (lf 6107602973) (lf 3211553)) (node (lf 2080595991) (lf 35738356211759) (lf 61029808365639) (lf 3342703)) (node (lf 1368103) (lf 109964384813188) (lf 892973) (lf 13892812828))))) (node (node (node (node (node (lf 286739) (lf 131951865233436) (lf 286739) (lf 286739)) (lf 56628540153895) (lf 12027736546106405347334) (lf 130307833036972)) (node (node (lf 112710479093893) (lf 126456722931776) (lf 112710479093893) (lf 112710479093893)) (lf 3984766960640735870988) (lf 62128917192781) (lf 2089087)) (node (lf 30238650327059) (lf 7084346957107568115856) (lf 794701) (lf 3309861)) (node (lf 6375858207) (lf 34638576148527) (lf 468430992672604198) (lf 10201653272))) (node (node (node (lf 1409392645) (lf 11275272232) (lf 1409392645) (lf 1409392645)) (lf 8486285992611741450374) (lf 114912455614601) (lf 132507192090799)) (node (node (lf 1433745) (lf 117661166649416) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 5839167571) (lf 141304358904033)) (node (lf 18143619768329) (lf 34088551858198) (lf 69825364418591) (lf 3309875)) (node (lf 18143888220177) (lf 140200686117023) (lf 66527500755017) (lf 13422878792))) (node (node (node (lf 1368199) (lf 102266795671606) (lf 1368199) (lf 1368199)) (lf 15637749897) (lf 1695949) (lf 508967238280806448)) (node (node (lf 5436219409) (lf 983119) (lf 5436219409) (lf 5436219409)) (lf 35737416622125) (lf 47834259308566) (lf 3293443)) (node (lf 120407194837147) (lf 34638710399003) (lf 53332689952801) (lf 3211591)) (node (lf 123705863938201) (lf 35738356162593) (lf 132506789159081) (lf 17046683655))) (node (node (node (lf 110511187370117) (lf 12482895930) (lf 110511187370117) (lf 110511187370117)) (lf 129205167038635) (lf 14027432077) (lf 811091)) (node (node (lf 10403111059) (lf 131956428636256) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 778331) (lf 3227925)) (node (lf 87971467575436) (lf 4094124061) (lf 7181492323) (lf 3244381)) (node (lf 3615787041520735256611) (lf 1613893) (lf 7584194667) (lf 131951596797976)))) (node (node (node (node (lf 1335429) (lf 100066832859176) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 8486430125394151096454) (lf 62129856929839)) (node (node (lf 918828891648401540) (lf 13423370312) (lf 918828891648401540) (lf 918828891648401540)) (lf 130303739125901) (lf 62127843385361) (lf 69827176546398)) (node (lf 84023517438318590189256710) (lf 3959873587) (lf 696349) (lf 3326247)) (node (lf 12819112095) (lf 69823216705567) (lf 131407143297191) (lf 11275395112))) (node (node (node (lf 4630814725) (lf 105564659515436) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 128107132035209) (lf 140203773485287)) (node (node (lf 1433759) (lf 13422755912) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 5839151123) (lf 141304291786976)) (node (lf 17593863946248) (lf 12819292311) (lf 123710025195735) (lf 3277117)) (node (lf 35736342700049) (lf 140200551866543) (lf 7584161865) (lf 688135))) (node (node (node (lf 22541666164741) (lf 12214460470) (lf 22541666164741) (lf 22541666164741)) (lf 32438613270563) (lf 1794243) (lf 141303419347177)) (node (node (lf 10805715081) (lf 14362001492) (lf 10805715081) (lf 10805715081)) (lf 62126769446959) (lf 122060287959190) (lf 3211529)) (node (lf 102815008776339) (lf 4501284810151336165402) (lf 123710025113761) (lf 3195211)) (node (lf 123708011454617) (lf 35738289143840) (lf 7449976939) (lf 94568200896536))) (node (node (node (lf 6198790635083801870468) (lf 123157785346106) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053937981860438178) (lf 1062963875027648652) (lf 1040507)) (node (node (lf 46731190509587) (lf 15436021862) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849709) (lf 6376087635) (lf 3326231)) (node (lf 10537353356) (lf 4094009373) (lf 7315431461) (lf 3277151)) (node (lf 2751766563) (lf 46734143692805) (lf 7315742765) (lf 94568469331996)))) (node (node (node (node (lf 1335443) (lf 109962437656616) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 40136939708425) (lf 69826438324327)) (node (node (lf 647185) (lf 15033983072) (lf 647185) (lf 647185)) (lf 129753983303820) (lf 101553901350691461298487312) (lf 141304358887647)) (node (lf 118209782210711) (lf 3959840787) (lf 53332690034775) (lf 3309867)) (node (lf 12819095703) (lf 96114251527134608588390430) (lf 127558852591782) (lf 12214919222))) (node (node (node (lf 107761535877253) (lf 13892943916) (lf 107761535877253) (lf 107761535877253)) (lf 3837138962656239321096) (lf 8560262142083443769480) (lf 9372026984762365821102)) (node (node (lf 1187857) (lf 14362001487) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 46734814781461) (lf 3162371)) (node (lf 10805780617) (lf 1499289) (lf 123710025162911) (lf 3277119)) (node (lf 87046200935750735069642768) (lf 7084410014100092207262) (lf 7047028777) (lf 15033171975))) (node (node (node (lf 40133852274697) (lf 123157516910646) (lf 40133852274697) (lf 40133852274697)) (lf 10994736874783114616866) (lf 5436448837) (lf 9445818464107210014896)) (node (node (lf 7674638256168252833928) (lf 983124) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 123709622509769) (lf 3195149)) (node (lf 981886983952629915) (lf 12752216234) (lf 1013431976446263456) (lf 3342667)) (node (lf 1335331) (lf 12953575585) (lf 8255299691) (lf 13087473688))) (node (node (node (lf 1155085) (lf 139650460008506) (lf 1155085) (lf 1155085)) (lf 33538124898341) (lf 778319) (lf 8523833451)) (node (node (lf 10182981046450943836164) (lf 17046683768) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 97318390276241) (lf 6510305365) (lf 3277083)) (node (lf 2214846487) (lf 35738356244527) (lf 59380607778852) (lf 3260783)) (node (lf 2751766533) (lf 11953868503918762827780) (lf 7584194637) (lf 13087506460)))) (node (node (node (node (lf 1089541) (lf 117659019165736) (lf 1089541) (lf 1089541)) (lf 127005338427555) (lf 360328107062231048) (lf 110621361578709332567638062)) (node (node (lf 647215) (lf 17047249022) (lf 647215) (lf 647215)) (lf 3288719399) (lf 132506252353737) (lf 140754603065534)) (node (lf 7896026205551422750854) (lf 34638307680279) (lf 69825498701855) (lf 3309873)) (node (lf 35736342749213) (lf 106115691405471) (lf 8121032807) (lf 12886007872))) (node (node (node (lf 319495) (lf 126455380754476) (lf 319495) (lf 319495)) (lf 11879653543) (lf 745551) (lf 62129722499121)) (node (node (lf 3288473609) (lf 15435874383) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 47834326425623) (lf 3227907)) (node (lf 10404368998033204142098) (lf 12953395353) (lf 9371950412022486253726) (lf 3178821)) (node (lf 123705863954589) (lf 9371806279240076607646) (lf 66527500509225) (lf 16107044871))) (node (node (node (lf 79791760605864921497911300) (lf 139650191573046) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102816082665643) (lf 630853) (lf 9445818463007429755056)) (node (node (lf 1812127763) (lf 131955757547606) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 123159866687688) (lf 3244303)) (node (lf 1946378261) (lf 35738222026797) (lf 1153045214162190496) (lf 3260753)) (node (lf 2886000675) (lf 17248559265) (lf 15906726059) (lf 10201235480))) (node (node (node (lf 95118293082253) (lf 13893107776) (lf 95118293082253) (lf 95118293082253)) (lf 2213825486369090469900) (lf 1827023) (lf 1007725)) (node (lf 47830433718291) (lf 132503030833297) (lf 745501) (lf 3277089)) (node (lf 4228112411) (lf 35738356211743) (lf 56631493189671) (lf 3252619)) (node (lf 30239321546787) (lf 112163408068740) (lf 7315497005) (lf 10469670940))))) (node (node (node (node (node (lf 1161947396767268868) (lf 10469965852) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 56628540137507) (lf 12027736550504854511622) (lf 1957999)) (node (node (lf 112711552835717) (lf 131954281152576) (lf 112711552835717) (lf 112711552835717)) (lf 3984766962290204639244) (lf 53331750395921) (lf 69827243663455)) (node (lf 47832446984211) (lf 8855301943827497320616) (lf 794653) (lf 3211559)) (node (lf 3468267126628559306774) (lf 34638576148511) (lf 495453140528185382) (lf 10469212167))) (node (node (node (lf 2483134469) (lf 139649252048936) (lf 2483134469) (lf 2483134469)) (lf 1384489) (lf 128107668906183) (lf 140203907735783)) (node (node (lf 1695889) (lf 123158724870216) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 6107603027) (lf 141304358904001)) (node (lf 18143619751945) (lf 30239925518358) (lf 105784551419033653416149022) (lf 3178813)) (node (lf 35736342732825) (lf 105015911309487) (lf 66527500754985) (lf 1695751))) (node (node (node (lf 1630343) (lf 105565330604086) (lf 1630343) (lf 1630343)) (lf 1044931881915957384) (lf 1679555) (lf 508967238012370992)) (node (node (lf 2951695242168969035784) (lf 1695864) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 62125695688749) (lf 51682885550102) (lf 3326211)) (node (lf 102814874558611) (lf 33539064487979) (lf 6510223393) (lf 3227975)) (node (lf 106113677893777) (lf 35738221944865) (lf 128108541313192) (lf 17046757502))) (node (node (node (lf 110512261111941) (lf 13893058618) (lf 110512261111941) (lf 110512261111941)) (lf 102816082649251) (lf 15906480325) (lf 811059)) (node (node (lf 10335994003) (lf 15033368672) (lf 10335994003) (lf 10335994003)) (lf 91882494649641645491191824) (lf 745555) (lf 3326229)) (node (lf 87971467575436) (lf 35738221912093) (lf 6913024035) (lf 3277149)) (node (lf 11476983971) (lf 46734412161093) (lf 7584194667) (lf 10201530392)))) (node (node (node (node (lf 1597573) (lf 102265856147496) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 8486466157489704943750) (lf 69826572574823)) (node (node (lf 139271) (lf 1695939) (lf 139271) (lf 139271)) (lf 96768634470540) (lf 62128917192721) (lf 69827176546366)) (node (lf 84023517546408279781031942) (lf 3691405347) (lf 630813) (lf 3195179)) (node (lf 10671579287) (lf 69823216672815) (lf 130857454854342) (lf 11543085063))) (node (node (node (lf 9463472261) (lf 13087637548) (lf 9463472261) (lf 9463472261)) (lf 26940786647049) (lf 8560262142083443769540) (lf 140203773485231)) (node (node (lf 1695903) (lf 139651399532616) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 12470404365078758055954) (lf 141304291786944)) (node (lf 17593863929864) (lf 104465886920854) (lf 140202833862875) (lf 3309885)) (node (lf 53328528744465) (lf 140200551866527) (lf 7584161833) (lf 1106004))) (node (node (node (lf 40133852209157) (lf 13893025846) (lf 40133852209157) (lf 40133852209157)) (lf 58826892337187) (lf 1925315) (lf 141303419314353)) (node (node (lf 11879587985) (lf 15033172052) (lf 11879587985) (lf 11879587985)) (lf 35737416605737) (lf 118761685827734) (lf 3227913)) (node (lf 120409073901723) (lf 4501275802401721630746) (lf 141302345490593) (lf 3244363)) (node (lf 123708011454609) (lf 35738289045536) (lf 7315742819) (lf 100065759117336))) (node (node (node (lf 7379454313395251101828) (lf 126456320278586) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944579064422562) (lf 1695823) (lf 1007723)) (node (node (lf 15944596496389) (lf 139653412798566) (lf 15944596496389) (lf 15944596496389)) (lf 132503030849705) (lf 6376087579) (lf 3162395)) (node (lf 10738704524) (lf 11658630518499585654812) (lf 59380608024644) (lf 3318163)) (node (lf 3020202019) (lf 4899512325) (lf 925805) (lf 100066027552796)))) (node (node (node (node (lf 1597587) (lf 11274936360) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 57729259986953) (lf 69826438324271)) (node (node (lf 253959) (lf 15436636262) (lf 253959) (lf 253959)) (lf 129754184654988) (lf 132506252353741) (lf 141304358756543)) (node (lf 6715326495144419672198) (lf 11289668611578869858322) (lf 69825498701915) (lf 3326251)) (node (lf 14966579351) (lf 96114251522628260181950494) (lf 130857387475110) (lf 12482723847))) (node (node (node (lf 1105927) (lf 11543412780) (lf 1105927) (lf 1105927)) (lf 468396903785332744) (lf 8560262142083443753096) (lf 1974385)) (node (node (lf 2214731789) (lf 14362992726) (lf 2214731789) (lf 2214731789)) (lf 16040452267) (lf 5704818709) (lf 3187075)) (node (lf 14563942553) (lf 1581225) (lf 140202833862815) (lf 3309887)) (node (lf 87046201075363972919820304) (lf 9371810785588751548590) (lf 66528037642313) (lf 15033491552))) (node (node (node (lf 40134926016521) (lf 126456051843126) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318609451) (lf 663629) (lf 8892402629997261095088)) (node (node (lf 1204243) (lf 17046683732) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 123709622509721) (lf 3326221)) (node (lf 981886983952621714) (lf 12752216218) (lf 1153045214564909216) (lf 3178833)) (node (lf 2617548835) (lf 17248559295) (lf 7449960491) (lf 109961363914776))) (node (node (node (lf 9887797112474236461060) (lf 13087801408) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 59926403964965) (lf 909391) (lf 8523833435)) (node (lf 1237015) (lf 132503030833321) (lf 794715) (lf 3326235)) (node (lf 4228128799) (lf 35738356244511) (lf 1892455) (lf 3285391)) (node (lf 3020201989) (lf 112713432342661) (lf 7584194605) (lf 109961632350236)))) (node (node (node (node (lf 1409359877) (lf 123156577386536) (lf 1409359877) (lf 1409359877)) (lf 127005875298467) (lf 468414498119122952) (lf 110621361574202983892762670)) (node (node (lf 9961593105864873607174) (lf 13422420040) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 123709085524113) (lf 140754602934462)) (node (lf 1253401) (lf 30239992635415) (lf 69825364451415) (lf 3326257)) (node (lf 35736342749209) (lf 140200686117051) (lf 7047274569) (lf 1597447))) (node (node (node (lf 581639) (lf 131952938975276) (lf 581639) (lf 581639)) (lf 11342766217) (lf 876623) (lf 508967238281003088)) (node (node (lf 5435957257) (lf 15436734566) (lf 5435957257) (lf 5435957257)) (lf 8781505959783715651750) (lf 52232641372183) (lf 3252619)) (node (lf 10404369013426501156891) (lf 105565331456152) (lf 1843297) (lf 3195205)) (node (lf 123708011454623) (lf 1581121) (lf 132506789404873) (lf 16107233392))) (node (node (node (lf 84122371432581) (lf 105565599039546) (lf 84122371432581) (lf 84122371432581)) (lf 129204361732267) (lf 893005) (lf 1007715)) (node (node (lf 3422740499) (lf 14362280022) (lf 3422740499) (lf 3422740499)) (lf 62125695639569) (lf 119311374549144) (lf 3260687)) (node (lf 4093911069) (lf 35738222026781) (lf 843875) (lf 3342673)) (node (lf 3422871587) (lf 1153027620231053472) (lf 16040943787) (lf 117657945423896))) (node (node (node (lf 112710479126669) (lf 12885590080) (lf 112710479126669) (lf 112710479126669)) (lf 3984766962290204688420) (lf 1958095) (lf 1007677)) (node (lf 30238650343447) (lf 132504104607913) (lf 6510256205) (lf 3326241)) (node (lf 6375596059) (lf 69823350956087) (lf 61029808136231) (lf 3187075)) (node (lf 56627600613411) (lf 1630279) (lf 132507057873069) (lf 117658213859356))))) (node (node (node (node (node (lf 1106053) (lf 139648446742556) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 127008023060679) (lf 62129856929895)) (node (node (lf 112711552966797) (lf 12885884992) (lf 112711552966797) (lf 112711552966797)) (lf 97318390292621) (lf 62128917192777) (lf 69827243663423)) (node (lf 47832447049751) (lf 8855301943827497287824) (lf 696397) (lf 3227943)) (node (lf 10805829787) (lf 69823216705591) (lf 495452590436827174) (lf 10470088732))) (node (node (node (lf 2483200005) (lf 100067101294636) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 128107668906181) (lf 132507192058031)) (node (node (lf 1302663) (lf 126457259802696) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 5704933395) (lf 141304358772929)) (node (lf 17593863946260) (lf 34088551759894) (lf 105785658228184424664121374) (lf 3195197)) (node (lf 35736342732817) (lf 105015911309471) (lf 57731273269289) (lf 1105999))) (node (node (node (lf 1122313) (lf 13087719478) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 1794255) (lf 508966138500743216)) (node (node (lf 10805715085) (lf 17046683727) (lf 10805715085) (lf 10805715085)) (lf 35737416622121) (lf 122060287959238) (lf 3350935)) (node (lf 120407060603027) (lf 4501284810151336230954) (lf 53332622835744) (lf 3342663)) (node (lf 123705863938193) (lf 292768064666468384) (lf 131957033337000) (lf 85772107743256))) (node (node (node (lf 110511187435657) (lf 12482936890) (lf 110511187435657) (lf 110511187435657)) (lf 129205167055019) (lf 13758931085) (lf 679987)) (node (node (lf 15944596496403) (lf 139653010145376) (lf 15944596496403) (lf 15944596496403)) (lf 97318524526761) (lf 1007707) (lf 3211543)) (node (lf 10738704538) (lf 4362575917) (lf 7315677221) (lf 3211615)) (node (lf 11409866915) (lf 5167980613) (lf 893035) (lf 139648178307096)))) (node (node (node (node (lf 1204359) (lf 105564391079976) (lf 1204359) (lf 1204359)) (lf 96218610196643) (lf 1646665) (lf 62129856897071)) (node (node (lf 253969) (lf 1597524) (lf 253969) (lf 253969)) (lf 129754184655018) (lf 101553310987325458780586000) (lf 69827176415294)) (node (lf 118207768879251) (lf 3691405331) (lf 12839366270349736509468) (lf 3244331)) (node (lf 12819095707) (lf 69823216672799) (lf 130857454854310) (lf 11543830572))) (node (node (node (lf 13221568645) (lf 109962706092076) (lf 13221568645) (lf 13221568645)) (lf 57727649128457) (lf 7969930299079227113608) (lf 140203773452463)) (node (node (lf 1695919) (lf 688207) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 5704933445) (lf 141304291655872)) (node (lf 10805780631) (lf 1581239) (lf 123710025195679) (lf 3326269)) (node (lf 53330676293657) (lf 140200551833775) (lf 8121032777) (lf 14362001415))) (node (node (node (lf 40134925950981) (lf 12214501430) (lf 40134925950981) (lf 40134925950981)) (lf 58827831877675) (lf 1053962173398220994) (lf 132506789224625)) (node (node (lf 14027071633) (lf 15435874388) (lf 14027071633) (lf 14027071633)) (lf 26941055115281) (lf 999917878962077846) (lf 3326217)) (node (lf 120409073868947) (lf 4501284809600976371738) (lf 141302345441441) (lf 3260747)) (node (lf 7084274890716363292816) (lf 35738154827808) (lf 7315742763) (lf 102264782405656))) (node (node (node (lf 7379454317793297612932) (lf 131953878499386) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1417261) (lf 663631) (lf 1007707)) (node (node (lf 46731190542357) (lf 16107110512) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 14967070875) (lf 3195163)) (node (lf 1302559) (lf 1564735) (lf 59380608024612) (lf 3342687)) (node (lf 24741763391493) (lf 5704884293) (lf 7584194637) (lf 102265050841116)))) (node (node (node (node (lf 1597603) (lf 13892911144) (lf 1597603) (lf 1597603)) (lf 127005875314855) (lf 44535120437257) (lf 69826438291503)) (node (node (lf 385055) (lf 16107724912) (lf 385055) (lf 385055)) (lf 1433647) (lf 123709085556881) (lf 140203773386943)) (node (lf 7895918115861830975622) (lf 1499191) (lf 69825498701911) (lf 3178801)) (node (lf 14966841503) (lf 106115691405495) (lf 1908841) (lf 12483354682))) (node (node (node (lf 73735) (lf 117659287601196) (lf 73735) (lf 73735)) (lf 468400752277372936) (lf 647245) (lf 62129856946225)) (node (node (lf 5435957261) (lf 15033172047) (lf 5435957261) (lf 5435957261)) (lf 12819226791) (lf 46734747664404) (lf 3195139)) (node (lf 972865490711134344) (lf 1581209) (lf 140202699612375) (lf 3326271)) (node (lf 88521357631641) (lf 9371810785588751548574) (lf 66528037642281) (lf 15435874311))) (node (node (node (lf 40134926082057) (lf 131953610063926) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318601250) (lf 7315529805) (lf 9445818464107209818288)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 62125695672337) (lf 119311441666201) (lf 3162383)) (node (lf 1286173) (lf 104466155389082) (lf 1153045214564843680) (lf 3211601)) (node (lf 2885984291) (lf 12953460897) (lf 7181459499) (lf 10201194520))) (node (node (node (lf 86321394720901) (lf 109964048269376) (lf 86321394720901) (lf 86321394720901)) (lf 33538393350181) (lf 1712335) (lf 8523833403)) (node (lf 17044108140563) (lf 106114751766673) (lf 745557) (lf 3178785)) (node (lf 6375612447) (lf 69823350956091) (lf 61029942616135) (lf 3309935)) (node (lf 10773096719422698307588) (lf 112163609419970) (lf 893005) (lf 10469629980)))) (node (node (node (node (lf 2483101701) (lf 126455112319016) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 468418346611163144) (lf 132507192090855)) (node (node (lf 1187975) (lf 13893173320) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 132505178546321) (lf 1153061708313116862)) (node (lf 18143619768341) (lf 34638307581975) (lf 52232909938719) (lf 3195187)) (node (lf 53328528793625) (lf 140200686117047) (lf 7047274537) (lf 1597575))) (node (node (node (lf 1122439) (lf 11543707692) (lf 1122439) (lf 1122439)) (lf 11879653513) (lf 876635) (lf 508967238281003056)) (node (node (lf 3288604689) (lf 16107044943) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 51682885648454) (lf 3260675)) (node (lf 87421711769747) (lf 1531963) (lf 6510338129) (lf 3227973)) (node (lf 88521223381137) (lf 35738356260913) (lf 132506789404841) (lf 983047))) (node (node (node (lf 92918464454789) (lf 13087752250) (lf 92918464454789) (lf 92918464454789)) (lf 102815948431523) (lf 630797) (lf 1007699)) (node (node (lf 5570224147) (lf 139652339056726) (lf 5570224147) (lf 5570224147)) (lf 62126769446929) (lf 123159866572952) (lf 3293455)) (node (lf 4093878293) (lf 4362575931) (lf 876643) (lf 3227987)) (node (lf 6644097059) (lf 1614019) (lf 130857723322538) (lf 123155503644696))) (node (node (node (lf 112711552868493) (lf 117660629778496) (lf 112711552868493) (lf 112711552868493)) (lf 3984712917445207425036) (lf 1712209) (lf 892989)) (node (lf 47830836387863) (lf 132503030800529) (lf 794709) (lf 3178789)) (node (lf 4228112407) (lf 69823350956079) (lf 495453140528414790) (lf 3219847)) (node (lf 30239724216359) (lf 56630687899719) (lf 132507057627309) (lf 123155772080156))))))
set_option maxRecDepth 524288 in
private def p2288038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c25644418ea2110218ac72306291b7e39083148db71c7c18a409d8dbe027236bc6d701391b0e36d809c800b1b0c00246bf8d7e0012362c6c50009276e01c89da8e9711d43a549b186ce26c2487c59f121d1b2601b86c8931f166c4c7498b87c2262a4bbc30b12ed083601d820c841300ec104410980720422105c03b0415186e23a861a892311bc248461988ea186230ec4750c3914a623985288a4b11cc292452788e6149a02dc03700b5016601b8058880b00f42024403807a100a200c03d0801123e237848e892711bc249410d80720432085c039021527d62df89f48c630ea4350406d807e01b2035c03f00d501c601f8070822f010408b411b8082046a08ac0410229046602081188447010c111453988fa18c2110c04304410fde23d853887bf0f7c1fb43f987be0fe2319c47d0c6514ee23d853a881b0f84206440987c21022205c3e1081501be01f806e93f30ad44fc4929808224a2510c9590d4e14d434f8a210aad292631a86a911fa0dbc4d983210d1a07fc2e8874a948f18344bf4a4589a222d2521c4a30202130236ec6dd01392636002898d0dcd290630286a092571494220892b0ecd1ade35b8004947f0fa420e4a3d840608d251dc63d0c8e182416e892c84c309841474a398c0a160251bc5110d410abe06682ae946b14c424d84d30aa1192629a85570c921a7a378c2fb05d602c235dc13b06990ede12f8352876b04ec00286bb0de102ae1db80ab07691d2e22086190e961dfc3b84a3389b2126c2a94a3186a20a32517c04100860cb24fec86513f928b61318352944f289c50c4a2b873a1a7a514c5230a3a24b2513c39d123e264a512c6a50c4a194a37bc09d0dae1df437b4243848610ba511c62b0d35288623f86050c89133e20384ce8e670e44399809c8dbb1dd436e44bd897a160a50fc07b02c528762ff865694370dbc4f887c5128a21ca1fdc3df07f528661ce83dc942f010401f878712ba1e0a50ac5bd0c4a1962509c19907b9284631085fd0cad283e4ac80b105d20f72506c407098d282e0c980e48967198c2598570924b18144924a0986de26ca503ca070b76168c40f4a07902616944534a058f1616ec3d14a03875e0ec40584a0188fa11dc32c49ff8946130a4fec797016127ee07a8511099527e62ee826a93ef05140b349f5842a189c2c749f38c4a16f42c745138952144c25f49f18cd61a3a4f7c07b037e05b2359c77d0d66001239fc77b0e7d27b61b7832093d7040409449e981f204a2366c77b0d99279e312858c8ea71d4c22044898912107a4f2c1f10471278e16683ce93c319c44a549df87d212da4eec5630aca24224edc0fd01f2242a4ecc35f120d27161f489c493af07e411b49d582020c8a4e9c2f705d202c2170c2e11207240c04e49d18202049a4e7c2d5079d1b6636c809c939b06440aa49cb813a1d543be86d68d7304b409380510d7127260fc83fd0b251d363a68440938f06941e549c58aba15b24e1c3e90b5615ca4e0c5710cc612da4dfc3e9127d26f602b812c9377021c0b6476583de08e21adc35b07911d3e3b286c188821b043a749b9810e0a5235cc30b01f203f400286b70d721b6404e81ff07060c824dbc057025126d632e856e9367080c19049b18bea241a4d7c03900760c924d6c56f0cba1a024d5c59f040608c24d4c2030b4e08d24d3c39706a9269604e83950e671b743ba8732934717b434049a1819a02c22c5c58b0489267e29584c6933b06641e5499b86fa0f22176c2ed0161266631282170b1d265e3128995880e16324c9c30105de02c23a4c49f01611ad635a87490881264630685170d21263e2ae856e931b1dfc35b498b881a1704204498986aa13bc35049878cd61a024c2c0bb01720f324c1c5cb0ba215b24c0c4a3098125fe2ae858092fb19dc1a3497b8cc21a3a4bcc07b12e925de1c3832292bb13644ae497592d602c44b9c14112e30e9c1aa496b84b625aa4b7c40709a1083e10781e692db1d2c220496b874a0d4a4b4c3671071175e2eb834e92cf0eac1d680b092cb14c434e4963870e22224b0c0870519257e12f835892bb070c09b4945873225124adc5170d1d25561aa8359031625524acc3a1074602c24abc25f051d255615980b092a70df434649518c5202c24a7c40709992536335894b8bf21a024a4c55d0b3615c24a3c28d051e11a40444945873602c2157c2af031602c24a1c47708f210ca4a0c39d06a924fe25184b6927b101c2c946ef8efe1bba178c93d05e20bd4442493d90560bf441e470d8efe1c32447c88f003124ee3d688b10161217e42f879700311c463ba871092730cdc19c880e926f0ce4411493589ae2372499c19102a124c61c3868e925f183c303892d813a110436c892b8efe1d2a494c18d01c60452493c1a5079d2496288868a9247063c278492189e2063c1d946c9813a016c36b877d0d91247e0a08354923b16043328324923701ec14a46e18e8e1b1e04e86c70dc1246617c83dc922f06f40e680b0922b0f8c25b4913835e0f2a488c4a10aad243e2ae890d83e215ba485c005013a1adc3bf86d88d7b001435dc6bd0d75242600284410d761dec3a649078ce21a02482c4a105fe1962481c6d70efa1c5a480c351052123fe0e381bb016123f60e483dc889b113400c48fb8cca0c8247cc101098523de103860f0b0123d626086670645) (q (ReplayFast.packedGroup 6 0x2d760fd8b5b870e0c825acc755091d2d3e33885ed09fe13dc2838b4f16af11bc23a863c969f2c2c57c8b4f16ab03a407884b516a715b42af8908969f2c2c57c8b4e961715845854b518c8e18fc0608b5102e605c44db8129091e012c3ac86bd0626129c0704b51836a2b5c37c860b0e452d3e4de8127025a012c02880f7059208b42b785e30cc624b45948aee81ef191c31f848f0eb21d5c3aa86bd0e4603dc30586d6969b0d7c5a5c67113452d26556892c968f20c43c6892c968b2d0c35e876580961d92324c3dd0c92264a5a1c1e903f608c2510c32114c60c8a507ca21141d2d06558812a967f015c5534b3d8a6a02c459dc07b02d92ce6298891114061a7a59bc04b03e608e259ac23903aa08da599c30b06912c8e1068236959307ac5918ac89663021c2354b2f8c1618fa558cab1046d093e127827d050207bc03a4b2d81d203c425986bc96570e1419145ef8bc62b142f78722965303a407b8126964f1dc430e4b2581d212da591c3130d792c8631f86470552272e4e5848e963f09741474b1d870e2c6e197884e911722c44454b19859e08e258bc4950aad2c5602881a302592c4e24d8556962306bc1e74b0f85a20b6c4154b0d871e0e3436c4b0b83d615ba584c17f024d2c1e02881ab02592a6e3238a9b091a1b62582c9b9002d007e118801f046d2c0e35b86bd0db2182c3a64b018baa0d3a57fc29f0d192bf602b823495f715942c14af9807200dc0954af788de11d43224af585b60f32579c2c9054e0aac118856b0c7d2bc616486450c8e0aa42b582308baf175c3344aef8ea61b14449c31111252bb623784730a8d2bae025802b04712ba622d84b695cf1c143b38ae704192a0633b8ad3070e26cc5404ae78cee0e1c4ea868f09c61492572c19d06ea0f2a571c2c706e60f22570c7670a492b7e33b8ad90716049a56ec2d903560f3256dc19d0302049a568c1ad15a1263625184a7131a043256ac4ed15a90e2e33b818107152b660ba81770d1d2b5e37b81b495ab036c1da4ad388ea11cc3454ad180a20b7424680c489670c442594acf8cee146c1c544b383d6158425986689537191c31f848315352b3633b83890c221a32561cac30cce0c441898acb896e0fc435b4ac39592178c56189c0959307ac0f986b7094e2b1e3348569096d2b162f1857315870fbc3914ac187c600ca55fc817001a005c00a876c957b183434545e38bc6157c2b74abb8c12178c31f438b87161a3a55cc4d3098d2ade11881f90b1d222e006888a956b181434d4ab38a221302558c1f901ea0cb2542c87b15092abe2ca88bc94db00345364aad807200dc0944aab89221ad43aa4aa98cee0ddc4ad4aa787d21082552c1af034a1ffa551c84d002e003400a878e954319dc4ad4a9f89e613f43a94a9d88fe155a54dc6090e452a66306868c952f1b0c54ac72708052a4e101859f152315742c14a6f801a29ba532c00d14c92a3e04e86dd0e261bcc129813b069d2a3602881ad025916e602b85b904712a2e096812700a2276a544c04b04692a1e25380f901c129ce0068a72950b005c00a800d0efd2a0e5218868938717c44e14a818cee1a341a782a50baa29fe04e87770c3129f6241892c94f716cc51f4a7987fa132253bc5d514eb0014389825294e7005400b875e86b70b341ad4a71870e0c2c4bb8a63064129be00b801510bd29b600b80150ee9222e00b888a94d71a34302859494c707fc5314a698ed61492533c9d514860dbc288869c94b30e0c52c4a65802e00543ce4a6383f6276a530c2d10c8d297e0fd81e90469297623886e10809296e16a864694b30c2c52bc1ff064129562d8881c82370634071811a94a701ec1464a51916e1ecc4854a4f859617944964a4d93e20f2c1e4817709c6149405f8a4b8d8e1dba513c62b0bbd262e300829492db0be435483dc913728b400a4899851600ca44bc05f01a522562af86689127158433448918bda2082447c945016205041ab488d9162097c131800d111700543c348758a2e27c2423c25b04be1d44058482d90f6098c006887b04be098c00a877e90231a9451340198f7a00623f9c7b510211f4e3c187d28f3b1f043f9478f8f261e723bfc79b0efd1e1e3d6888e8efb1ec43be477b8f721dea3bac7870ee91dce3e287728edb1e2c3b6475f8f1e1d7a3adc7a30eb51e7e23c898a889f1ea42274739806a1ce21f0c04507c1103623c840c881311e4204440b88f2102a3a8c7a90ea110162388404880711c4201440188e21002227c79f089d005e00b844e801b00342274015802a113a00cc8970031204644980188fa71f4c00c47f3913200623cec84700311dfe43a80188efb224400c477b912a00623bac7f300311dce44d80188edb204400c475f905a00623adc88b00311d4644680188e731e7400c444b889600621f0c3e10031111622280188d8b1ce436247378e721cda397c7390e5d1c7639c871c8e2b1ce438a470b8e721c2a37ec7390df91bd639c86f48dd71ce437546e58e721b9236ac7390da91b3e39c86ce88831db4220409d8eda0272002c76d00091d063b687408d7f1dd435f47458eea1dca39ec7750eb512b63bd84ac8e0f1dec38347018ef61c02371c77b0dc51c9e3bd87448db71dfc36d47238efe25b235bc77f0d6d1c863bf873c8e3f1dfc39346d38efe1b4a36bc77d0dad1bb63be86ec895b) (ReplayFast.packedGroup 6 0x218c28584ff0cfa13dc283886b0d4e21cc5d682d103e22b1411c875700a216e25d6c36d0e561c443608ba58abe2aec30482c904a217624c6c98d02f621743e78867174a17b42f385f710de2dfc431879509fe13dc43586a310e62eae5d38ba9925a06741c083ca974f0b1c1bf83c8974b19fc4c64b9f8e9a1c9c4968523080126360bd8867131a21bc5cf898710e613fc351886a973f05ec433885d06d20d9c3f7867d0f9e2634437885d09fe13dc283886b0d4621cc5aa833c973b0df45ca8adb14420c3c35b86c50db218543a94b5590c61e545858b5516160c5c41488630f2a2c1c5ca892b10c22e7c3a987230d8a03545d28ba70db20dfc34686050c2e2e725d3c19d16512e9642f8ba3810205b25cfc82910c61e542e4855f17362e7c2ec868b0d1a0a8c56d825117431c3436c4b9f8c0a184c5cec86d0b7a2e625cdc86502da059c040808710be051c5374b99843a163a5cbcb7f0d020f3c1e4866d0cde141c0ce82ab1259263631a86b10a0e13dc4c6833c963b08a4193498d8f9e217429e88630f2a0c5c07bc2db0c7e2cdc58580f701d212d436289830ea503de58582db166e18fc3238b07125603dc24781270eae1d740ce87230c161b1a495c3e9136e26f425b8173131905ee0bd87db163a24aa5cac3f103e6270258ecb1d0fc61aa427f87de97270cbc3e64b1d8ce2268c2f68b1d06c61f1c1b086710a0e1f5c27f84f70fbe1d4c35387150fce2b34585825302ce04e419787cd17230c2c5c54b1d8ce2179427f87df0d4e0d043f3492b8fa20d7c3eb87810ce22b8c34084ff08ba13dc3ef83d90fc61a8c3f3837716ca0f2c1e485cb15b20b6449643d9969a1f420bdc67107b205ec468892b0d521a9446688d5150219fc28287fb163a059c19781391666213a580c30b13652a0656788af0f5619c4340836106c6140c27a87fb16021d4c38a8167065e04e4427830b070e2a04190834f012207ec1294b018ff6059c1978139109e0c2c1c38b010d1924ae45787ab0ce221f41af8ae315ca2dfc34086c708ba24ac3a984f509c6233435188d506ee27c2495c87d06be19c40f0c5e70d0105ee338817b03c2142c27f845d09ee179c49580e901e22e4c35487b3116e2e425c9c7bb117e2e463a984b30d892e3e1c3868c97170e1c1a74b5d8e360b920f0c6710d020d8c27f84f70a0e078449580e901e22b9c35486a70f7622fc47887530d8a0cbc1888b5d10ad2e1e0fd832095cf1ecc45b874d16161af2495c3bd155a24ac35486a7117e2e34478492b955a0ef445b88e30e461d343528ae711cd07860f084b1170e1aa4353880311e2059c19781391256215a5c3c7ff11c6059c352832f0272239c429892b86160e1c2eb41e1887a0ef4556892b0d521a9c0f088f092572ab421e83bd11c61a9447381e195922dc45c3417b8ce224ac44288790f322e2c340850b09fe117427b88810d4622242f387530dea2e3407480f109621b14188866903c20d341a3817b02752e363a6872315cf2b7c5734b8b8cfe0d8c3cc8879110a19c427f84f70a0e2204351888916a62e2656f8b890e461d34573c6fd0122014409680bf166a08dc59b86bd0626129c334855d15cd1bf639187670ea61bf456f8b49036a0e24093812d0d1e012c29284a301f62bba5a9c87901d203c425a8b5297132dc43cc887915922e1e028812d017e2cd41a2c2370abe2cdc2b684af0cd20c2c18983450d6e1764382861304192b2656f8ac916e30e2430a868c95932b5c36c86c3025a012c2af8ac90add24ae338835f15c61a0427f845d09ee179c5728b7116fe2d242588b8117061a8c5c2837707961a3c08f892d007a130c4954b858f8624b25c1c7bb12592e063d9892c96ff0b645bdc1ab079d2dc623a88b7117e2d9435188c696cb0ddc34643d98ce22d345b289a310fa0d841b187fb16e205b40b385ed106a1fec197884f0616021c040807b00e622bc3d5867107b2233435388d516f625dc1c3811f064207ec547cacd061625dc1c38121071603e434784e30e9e2a3c22a82dd01892dee31a85c90c122df415f863e87b3021c040807b00e622bc3d5863515a20f64197884f0a0613d41858b7d0b922dae5b58b7b033e03f40954b7d8f5a22c4445814702861e1c05882590c020a3a5bdc30b16d624b45bcc2c903fe08da578c30b151a140c27a8b6b15e204b25bbc6090d192dd6094822b06492dc61b1887d0bda2dc446686a711aa2c2c5b9474f8e9e143a5b9cacd10fa22bc3d58adf0e6a2d8c56b43418abe18242ec83410d192dc62f6887d115e1eac31a86710a7a1aac5468b0b0a0613d41c9873515e3067c2a2892d0592191a39ac12d00962dc21c9cb0b151a1a0c43e88af0f56178c2af81f30ada2dc40cf85450c7a191c57885d5160608b404e831302521cd407c80db07260d3a5b8c8af0f561ae458d4b658ce22d944d14b6f863e0d225b5c051009628841c2838312592d961b184ff16ca17b45b54b6d80ae107a5b5c0f101d213fc2838b5709ee12d45a78b63161615b42af87530dfa1b1404a81b496a71e645858b5296cb0d8c2f686710a0e2d5c5b24b6996a22d3a5b3c6710a0e21e42f68b65969e13dc5a84b6385ba2d8606086468b73191c2dc848e96bf05fc0bc834e935f26bc3c84b5196162ab45a882c905ba2b5c0b981710252012c116856f0bc6199433180e115dd))) (q (q (ReplayFast.packedGroup 6 0x1dba089c5ed0ce20d843e5832f0f9a141c52c830b06c61f5c58584ff09ee1f7c089832305ee1d4c37a871504a60d3c5af817085ef1f643c1832f0f9a044c185834105ee02cc16e863f141e18243f342f78fae1e0436e82f70de612c406b834486830c2c5af838b020e17543f387dd0c7a14c454e42f78fae1e0456186d882e3036c09d41138fb21e0c1b7838707ba1f9c15f82f7141d03ce3ed87d106be19c428384f709fe1a041ec87e30bce2b8c3eb87530e2a03cc1ba800306b60f2c188825302e20d2a079c7d70e461d9c3ef8ae30f0224b405982d9079e0f2405c836f06ee08dc3f3852703f203cc1b887cc81e71f643c1832d01ea26043ee8b3902262542001c375158e0f2a000c17b0002000c1a080f282b71c343b8861881e72344197884f06161b8c21c86710cfe03cc466850f069204e40ad81670ff5143e3d688b106de0e1c32488d481e7234421c832f109e0c2c33f850f08ba1b8c45786710dda141427a8051035a1fec3a9812b02ce1b9407c813901e60d24013831f04691b8e21c873511a20cbc427830b077a22bc338867f08ba143c3718051162a04a4096874f017e13a45b782368dc7296459588cd115e1eac371892d09f62b5a39aca8d0ddb10e4468832f109e0c2c5958a59115e1eac33f845d09ea24b4287c6710b9e17ac1a3883506de246221cc8d10f5a22c4338868106c20d8c19788350ff6213c17c830b16560f741b789d506460c844d980f903fe05b403d895911aa2a04347868d0872138c29286190e8a1daa21cc43f0872143c3b18761095a1bb41a243418bda0d02371c30b115e04b4093804b020229c451088cb11aa0dbc4b245d780a22d8c0964393809604a21a2c13b0bad0d0645887ad0ce21a041b08835065e213c1b187fb0c6a22bc3d58b0b068205b40b3807300f6020404383450b920e4c46686e307ba0afc4e9864703222a72371c30b115e1eb445887ab06de256419188d5023e2a3a1c9c30b09ea140c5688b6a868b1eb4458888b16fa050c4e94341961622c43d686710d020d8441a832f109e0c2c1b187fb077a22bc3d58341119a2dcc46a873516c60d1459d8a0e868b0b245ba80fd15ad0d063388681115e1eac27a850315e20e4c1a088d48007000443e835f15ca2dfc57186710d021eac457809d0e261b0c371845d06be19c42f385f9125a13ec27284e91126094c001834d0cca0c4c0798029004e15c2001c25306960d3418986bd00962d4c59b400182f600041a285ed00052b2618986fd894e19a2001c50b068a1bf4001492b85520a7c11846fd8bf217dc2f386710cfe13fc27b86fd117e1fdc41888b7065e059c4b6884b02720dbc59946fd81e203a41de87230e9a1be425986bd011a02540da8af880070d142fc85f70bce19c427f84f70006024c45b88bf10620cbc37e896d10960c441b78b8680072e5455683bd171a1d3400186fd12561af402889e88007000c0f589c1095e2bba563c1710691173630e8644868b19c4340836106c613fc27b85070b9a0d1456380e901e212d45648ae695d70a7c3a54ac9965a15b4237847108ea11cc45f88310aba10643458aea958f2ab45858b950dfa024c028874d025a1af405f8313094e2b1c11c46fd972a2ab41de8ac915a61bf2564cac912562cbc5a48b4708da1e9c45b88bf0fee231c5b2c96d0742256459e8910965f0c2c04d8b2e95d7231c44e88bb05f2126c50a492b955a24ac5754345868a12d45a8c55f0ad92d3e4888958965f0e0c5104ac995922bac595c30b01fa2caa564c9b702e626f21a2caad087a0ef4585855f0ada12bc1f48b2f15922dc4028812d017e0d12597c66906162bae19788570fda209c42d88530f262134424896d07422cf458945cd8a0e13dc1de8b570b9a2bac07480f1096a2cb6585856d0cca1d4c362832f135d2bae5ab86710a0e13dc27f868106c62da24c6c6630b0517361de85cc90f30b2459745cd96ae19c428384f709fe1a041b18b4f0abe2d4425a856c8b73188434c40018b7217e428384f709fe142c2dc86710b9a000443c87991112179c3a68b2d17190006338898d0cfe179c000498d88ea2d94463400195ca2b8c5bf850709ee142c33880008b9b13fc28585b90bda05ec2e6887b0f3622143f8888116ce20aa35dc74d0ac21af22e6c67f16fe2b8c572898d0a0e13dc285867f0ce220c43c68b470d861b742e685cf0de61aec07480f10d7a04ec575498d8cfe2dfc5718ae5131a141c27b850b0bda19c42f3800108da1e9c45f8b670fed00060008b898f0a24b2000c167027200025b3c16d00f60cf4501869d0d3618a459e4001925a1d4c01b803b00022be438a823704a60f0c1a54aeb86220d3235dcaad0d861b7437986bb096e19a418883130d7a04ec0258aeb06962d4e1e1812c931b141c27b84ff116e179c5c046bb8cce129c35d45b98ce205ec340835f06c20d8c27f84f70a0e21e43cc882b0fe222045a985b9110a26345c48888931b1e6c43d898d16ce11fc24d8b3f10ed2d9e2ab8a1105d62cf24c6c98d0aae155423f849b09ba21dc02b89b7083e03d41fe84d0931b14b44dd8a848b7319c4340835f0a0e13dc5a984ff06c62d9a0bdc17b0f9e219c4c685b9175a21ba2dcc5ed0b712ec618f8236975f2b6407e81268b732eb443785b9130e21cc27f86a710d52eb63548ac589fe21aa2dccb0b077a) (ReplayFast.packedGroup 6 0x2f5623e847b0d312f4e2ae85990b012f46221847708f200bc2164117831a045a212c58f084a16525e7c52d0d3900be01783fa94db1fe45364bcd8cd6268a4d0c18713412f2e1598bc9856e079a5e3c47908f613425e2c015002e0f843be853109a2131c26a811484c317f41304b97972e0c920f0c66d03c12f0e25b86630ad92f06332856e8d77157c35d4bbf8d661cec1f94bbd8c5e0e8434d4bbb853e0a6c2c04bb9852a0a342fe826c93e707144f94bb78c3e26525dac2f51371254e43889530b5221ba4f9c1b90161254e43889530b6220324a9cbb910ba2ed42cb887106620ce442187cf0b3621b44a981f913e621cc31289e7132a0ff443488f90946219a4f9c66b06fa1a34193860502022eda4a9c9f30b1e21cc302866b12a52ee643885b1066a20325dbc99510d12ed643885af10c11d2650a8baf0e912ece05d80bd0c8d1d863b08680976314c43518698975f189434c81970d352eb605e80b90a8d26364c684be975726cc10186650b012e76314869a8e2f0de41bd86c70dae1c5c27a8503169e1d4c17185eb8cda17ac3404a4f85be17cc5274b9b8ece149a485c1ff03f6242a5cbc229025106560ca8114971b1e5c36c4b878cce130a5c0c5e703d624225bec10107fe27fa5bac5ed0c7d2dce0948b7181d203c435b4b6f89ee24b25b5cbb102552da63cb832496cf138c3a54b6587920f3c5078379036224b25b1c2d903620f3a5afc5ed0c8d2d5611b8b7f079e0f24153819d13492d4e1bf838112592cfe2f28b3e969f0b2c527892d167f19b43404b3d8c2218244964b3981020a5414685db04d9042606b8108948f16645234b3386ce0f22597c6250b292cb6243854695370f34348895b034206c430886090cea24b422e8a9a958f19cc5634af1894612fa573c0dd02112b1e33a892c9587198c2bf4a7d891a29f2547c10113aa199c2604a83845a04b21d9c2b907652a062f8863e94930df454c4a1d8ce2210a507c37b141306841e542b9856e0ae434d49518d6e1d0c200426b856209aa17fc14506a909ae0f2826a85db0bfc17646e18b0215fc10086e1080110d624d8434929f012c076812c925f198434640ff81fe03ec48547ad83e20b444d54797861a0c3c35b476382020c9a24cc2fb093228723b0c65d0ad918b6316869a8e8b19ac39ac37d0d1d1c5628b868a8deb17e448646ed868e0d242e7813b0dea1d4a372c111129d1b8e16d89268baf174433444398c8e18fc2468483125d0d6e185838713650d162ab84290aa90d061c283830d8500062d8800085ef0dbc34f42a38c0a1a2a0bdc8b7170103ce452840711ad000600087cf02f603cc151886705ee0d6c43382f70cf6219c27f886b134621bc21c896d10e60dbc34785111626155c430847f167d0bde4318681130e1984336866f10e613fc283832f10d611044218439068a1ddc437855708fe18f4323860505921a7c504861c85470d0433d8001068219ac439866f0cda1f3c079886710ba2dfc43187950a1613fc283886b0d6a1b44287886f05ee20a416683cf07921d940ce8075125a0a8c140450f85b62e5c31f4341800203cc340834106b717e441443418002219c3e780f309fe21ac285850709ee1a0442e88630f2a179c07b887305ee268c43740f796fe2eaa079c00102f603cc33e87cf10ce03dc414836b07b217e41ad886f065e210c431879509fe13dc283886b0d821d4c21c86f310e62c2c0f8856f0ae6199425a83f1175e0d0436243d98bd60f6221cc8650f2e0d145a7864887b3157c486435b90c61e5428385f505a2191c31f84ff09ee11fc43585570a220d14439860913e21c8c3a6832f10862c345a280e90bad0d16288832f0a622a0c42140f790ce0d1443383bd065e210c07b886f04de055c1b687290e561c9c17c83dd06de21943cb87cf10ce218c27f84f70a0e21ac3608b6510e627c434685110c262c4c2ab855510c211fc26e80570972101420f40f781ee0d1628587ee81ef09bc0ab836d0e521cb42f6850710c61e5427b84410b922e6c0e9855f0bc62d440f984af0d7a0c3c33440f38cfa0004079886f10ba0d9c1b4886709fe21ac33f80010f9e219c3f7882910ba218c3ca84f70a0e03dc3a982f710e62c2c5aa884306fa2b744f8868d173a03a407886c485ef00043f7817b05ed0d0609e8a8685ef21943cb8b6681ef000443387cf0a0e13dc414885d02f603dc4398b5116aa0fa4421886106fa2c4c0b8c51113e103de2e48b9b0f9e03dc4218b5107d2218458981138a2214c454140f790ca1e5c07b891114061a7207bc01310ca1e5c2988535167a045c1d78219065903ce000885d06ce20a41b487ef0bda19f400087cf10ce217416d864708fe18fc431879502f6141c27f84f710d6155c2ad851101e61c8c398875702261a3c1be80f68227144443587cf10ce21943cb88730a622cf443484dd052e290c4c0840f01fe123c1ca8adc81e721942e4860910e614b44dd8a6e800305ec00080f30fae1f6c338811316961f8c285868109fe13dc28387df065e1f3418581710ea61bd417b83490646036c0bc813a85ef1f643c1836f070e19243f341718ce2173c2f583470f960dbc4b641138fb60d841b187cb0f8e044c3f187d90f060cbc3e6830b05f20f741b783230fae19c427f84f70a0e1f7c5b287e70d1e29241c586691592128c08585250dd6)) (q (ReplayFast.packedGroup 6 0x2443286710d020d7c62a4009888e02b4052828d047a251c004815106b108f62f0847908ee02044588bdd06b205143a88211047a22f42188c5f8b3a227a62bc0d706493126169892c98871124221860298831a0c1dc4c3f8b7e0c22038c449088601c43014a01888e112423b847b0886261c1b5828994da07242ab407180e2230461f828914020a2c45885e10b3a227c4a188b1088e11242218c510a9e05b42858a6c987f230461f80710bc2192c620887b188630846244c43989e2302620c5e10512192c62b884d05160cd440b8203145623242cb855d0aea23142e2840f0b02263c2b68b0b03e63102515c47b08fa28aa620c2030f4a185c22d8c410332310c3ec8c5b177e317618780f90649316e2368c59896a2a2a62bc47b08fa18c44648111189e308640b866b0b2e15742ba846d088e112423b847b088623142e2868106d229b44588be5131e15b45858c4b03e612d445c83450aa2134c0cc81c3116a1f645838c20989f170c44f8c458b3a22c2038c4490886230445e8603187e23146228c4d0b7a192c2df807102230cbc43d407188fa11ec31888c90bc2261c145825f08f2111c052844908ee110c1b48c4b14da22e41ef816d0aa2070c26e8071022222643a84c4d88fa11e42c64c45909a22f446085e10892110c30182890516311440b85bf08fa11dc32c8c4d11920c240fc8c4f06fa315643d8c538d52314662588b8989f261c22384490886312c45c86a910f60da4536816d0a9e0c9c07a847908ee11ec2a984c9038622d408087d8989b11e44f34c4b89fe22c2622c4490886180c1458289118230fc12f884d117a1784057822504420c243258c4518932f544644c45917a230418485bd113e16c43358c4510f60df434689f109c622c41f4850716a215b43a58c47855223ea622c47908f631040cc8c430fb2015c09580f502022912620c447089211dc23d844307ba155c1a888b902d23102621c4470892110c0e581c1117231062828a6c987f11e4057844908fa2194136801303ca30fc43d8aaf066a205c0568337065e1f6408a884d04062d6c46486a5102e2134101847b08fa1a7c5e3836f0ec622d25adc30b16b530fe432835f0ce217843404c3d88f211f42ca4c3b8b3a20ba61cc011016230de0a08166986730cc4104c35904a207c410860d0c7d30ce2d888ee984b0044612825f076e0a34157816c98630c9c0918236985f16b40f983f1184530b602b8236985720642d888d291f3128c47c4b598d6a2d62612cc25076d30a62f688ee984f207416d88e2984b097c008807b128a259c1ac818f12ea2f2c1dc45998b32167c2d688e88b3320842cc881e984717b42b94c2181fe049a60fc8f311ca1a8c477448980aa122260dc0f117290f6e1ed8000981f0e741a94c0787320d5a480c2590519118632c84610ca5092e12581c9180d092e1258c1b1202059c0b680870102303a480cc1b04960be43c9884d128a01ec0b48901029217fc2fe8aa284971e4c426824b10b6204460d424b8496307c603424984920d2a607c149181e2a8a60fc3010d5224441ee8c1d8a2223f61b789f088c716bc1eac3e91785092e0b6824b08c611a40b383d50322307c2ab8c0687ab1e4c426899301620f5460f83dc87ab0f5415d86568497059c09c816d104e1e4c426808b0012006c60e8993183e0f741b78959128a210c0aa88fd09c2216c33b884b0f220d2412585eb130e0c4c35e85fb0e99307e3548c06983b059c0a08c1b90b20cd44058337000130660408294982f1a3c155868a982b06b4609c0510255304604e8776981f0bfc1a982690f1d303612d828c981705241aa45db8bb60d4a604c07702d923f6005884306c2209c17c8081051a2ee415988fd07b605b247ec82705f223f4603c853180b13fc4274c03838627da086c6dd0dd20432600c1e1130e17dc27a892c8def1bdc0d94bd192f626ca4f2c5b313c90ae615c832c976b080c02b89b3064e26a411b830d03e60b6416389da8c3f098c2fe861f0bbd2e7e0a484f095ef00ec57b49c581d227125a7c043008a1642184c47908fa1642182c30501460c2254dc51715352c8616f8b4e94772d5c51d4717877e1c5a57bcaf7164110e657b8438971b11cc5cf4b0388ea2c0a579c5ad15e519263548648971300dc5c64b3d88ea2cf253ec46f14f9242e01d890a81ff00e407f4a2988e628a259cc00b16712e164638b84970722fc5c143118fee2e22125c31104952a1e2ff8bb4938b0c3c543459d8b3a27124a1cbd112852f663528bd894bb00f452e4bb78b7a2eda539c83314e529be4328a6e94cb2314532479f808a1e7a206c0450819102e022840a849719c4125834e97ff05b40b38081028a1dca5f9c8c9001a2fca5fec1e504452e36028804b17192fee15983b897f3096c1a94a9f8d8e2a7a5fbc26306b12c061b88b0097eb1b1c3b7852697e7232400b80150ee52fc606080bf0c852b0e56184c2927b170449e42c58be20b1431f4409808a1022088c11109a12fbe0a2816a97db0f9c1f6890897d7145c4ad865f097d2a461ff859d15212fa6335868a97cf0ea434d41178bea261a071c0e3022d24962038995124a131a5f2c37f0c2e1a325f1c66b15312f864fc86a097bf0d9c4a64bdd88ca0fea5edc87d05aa20d238ec71d0ea52f661d08b9c961b2c3436c851b0d1d2f5e2ae85990add) (ReplayFast.packedGroup 6 0xcdc22484470886054c53781450012089431a80af014a21ec18382db166609b641981e306a5044622484470886054c5378351001203dc31a8601066e00241128635015e029443d830705b604420aac449088e110c0a98a6f001223142db82250c6a02bc052815506a218042f68681130e26b411e88c903e2303c41983070c050556004847b08fa1a845e688c882a703dc004833710f60b6c1af83c906e20ccc42640f7889203dc05780ad088e0554009826d02a6219433888c5001218d4221839706c220cc300822505260584000439793460022181c90b064903de3ec80f706060d4c112800908f202bc23d847d065e213403886a10b2a232406e88bc86070d4c00484470892110c43d830914da0bfc181430986d21b8a181c87b00120b6c05282250c6a02bc1838247118a16dc3d2846d088e02b40a8815703c620cc2fa83670bd60a0432386811622143c22c866f0e9d078e00486350f5202b405284490886211c040898a81ef00241128635015e02941b7835101ee21ec183800905b618d422484430c020446599828f106503de1b787d9001211e423e8397073a213449488c90cd62a6445e8bc70b2a22d40fc876281bb080c52340d98ac2078a038c1e50441002662881110fb211f423b8009118201c43288655057e1e9423686a90d4621ec46480d910660d9c1e781ab033a2ccc4c385eb06fe17ec49684f71161036600488c108ee11f4038865505ea205c32886a3119219ac354887b02221f6415f87a508da03641e78ba7130e2dfc22e8ad90db222c427b85e70e45036600488c108ee11f4038865505ea194435481110fb2231419e88b108fa11dc00488c10ca21aa443d865505ea205c35188c90cd60afc3d2847908da11ec06c88b5189a22f45f28bc701ea131c269889f00ae26dc0958ad90356281c59a8b710db1036618b86a910f60d7c17a88170d46232433582bf08f211f42518303113e03dc23c84770b4a2cdc2ae866901ba08c411b81eb008e0c2421880d9122903760fe830901b20374094867f0452263a184c7a50d7e1b7a181c0570b7608dc0fc8309117a0ffc51f411188fa11dc00488c100e2194432a82bf088e02bc05680a50892110c62886a90d4621ec464864d0a9e04441818333109a0ee44cd8a4506be29b4537816d050e0d4a088c47d08ee002446081110ca919364588447089211dc23d84430a16154c0e18a6c81ef163445e407180e2312c45c80f7109a1d441b388330892111c2218071189622e407b884d0ea22914536867f0892111c221835f14de0ef446088b10c9a16fc2e18c5f1179193600488c108ee11ec19e8603038619342ab47518f4a11b44f688c90cd60df44cd868f0d1a261c1e585cb053e11742718750948b1e94236836909f627b4464866b06fa266c34689870796172c14f845d0ea32b6405f892c81ef312c45c8071088e112422180f706ce0d7c1b4883314de29b419987d90662205c2cb800911821ea405780ad014a0cac515875106a60edc4238081052a0afc55081f9148a088a550c47908f611f42ca832d0b8a2ae4071475186520d440f3829301021d42515c7a9015a02941aa835906de211c0408163052a066415f83cc8657051417f832b01c903de07b8331102d03de11e8681116213dc45c89ed119211743d2846d0bce03dc19987d8940306642ab49ed8012230423b847b08fa1a8c32b869f057e0dbc1e446038f5202b40528295051e0204423814501ca059c097833c8513080c193411185ea2f7c419407190f601c419a881680e321ec00488c108ee11f408888b90d52195c17c883317aa01c2088c111109a21ec2cb88c1088e1124221828914de28ac464866b0c0627b43ec8a010202165c43d8111109a2304224844708860a245378a2b119219ac4f687d9140203d45e388b4948b08dc2de8057113d28063d2846d064a0c9c60a838d071e2c345c48797046a009c09449ed866e21ea4a1c4bb0b05180e088884d03f2080c61e88bc8513213414488c90d4a2f52144c47908f60e1c4bb8aa101ea2912038c8c90bf22802004c8c500120a2443d88c100e2192c11285e10c0607ac0f989ed117a250c61088c893db165c3d2846d088e112423b847b088616f444f8bd51192261c1b48a6d1162312c1f4850709ee22e45a88bc30e9a155c35e81c301d21f624a3c3e90ae5180e2cb898f117a16f42b9889f07d222c2144c0711182192c4588447089211dc23d844309fe142c14488b880e323040388c53089211dc221847d0cb20be43014071918201c44648943989622e43518bd480e30024462887b0b62178423c846d08ee19ac58580710aba263c5f2856d03e60f8c62588b91162167425a889f1286134c21884d9116a011c3ec8129160e03fa038cc4d1179002646288c1188601c40048947102e0cc44268c3f117a166c2ae826f0bc211b422384490886263c34086610ce219bc3368a6f0ada00ac22d86b50dfe07dc10289ed06a528ae3528a2a928f230440b8c43001230fc45e82f50bc211dc23e8947189e19624a3c071102e230462182f5051a002422380a50892110c3258245005a251c19a887b06be29bc1ac814517bb079c3a8423d888e112423d844308fa19c43358a6f0c622322004c8c11886205c2f0800905ea11f423b86590b86227c2df8c451179002640b88c1188601c432582f50bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x20c44f3493587e215c2418cc05026204d426b883106be0d9c4f88867106a14444aa86df1746259a418c5b110622e8c4f8851109a20ff449a835f10c2255436f875a926b0fa429f8418906327c428884d107fa0d9c2d8882f17aa20c420c841d0a8608b41e648318b621e34418882f17aa24d42b8865d0e692f561f4882e926b146c28a83e90ae219742af84fd0a821a3439183cd12560b6436c4109866624d428b810911d61edc45d881f1106233c42a837d0e6a291c33086730cea13f4348832103fe1d2a084c9350a2e0ccc0848845101e221c43e82030b4a128c5e8898106361574343c6690d0e1602084c333126a2f541998c25023a04225eac517101620641be87350cc20c844c9857d0d21042628b899112b62fac4bd865f13661304084884e926b24d45e3c4ff119d24d61998bd5126a21dc26b887e926b047461e84d7126a214440d85a506fa2f1a61ec849102622ac1be8a07178d2f565ea8c3989fe21f25eac333023a2f745ea8c2586fa3012610c37d06ee210a5fec3e912912f7627f881897ab169c6028bc7840626cc1448bab061e25ec01c84750c2e146c08586e70dd21e5c5e2c6dd05b2007a554caa910e12e862ae86f496c30e9405849a18a161ffa279c9a109e52a6e0a08a9a962315742cf86f4960b030c2a34ae78ee2186a55cc2f3016106fe1e583c9017e0b0c37b41b7836e06fa557c39705292aae1588bfc95430f241e582d90ded2a6e0db8162949302e437b4991807200f4262410988e2128c28b899112b61a4433986750c2e042423883cd01ee292416383ff0e9504260d081b1158e1b7457486e902112a5e003876c94930f3407b854705b22aaa033c03f00cd291e16d85b7153529160078145143e02c20f2c32d03ca0d4a111c32d06a60ac41114a0386d2280a51fc1a914570da41e54a1b8ffe283628588cc94070f2c0d489f389fe1fea4f6c87513cf13fc46549d38cd61a324d3cba104a513ce07b84f30e452686339871512b617441c08ae70cd1265e1c08a089327145c578498b88e22a5a4bcc039007a27fc3d7497583d61af24b3c3e109a1256660b874b0d1525560a280e4928b01f40b648c5801a005c462491786a60d5412d8915828202c247fc5370d41232641f85ff0bfa2992462c0150fa523061bc82cb079106fe0df80b08d0b003434248bd800a1dda068c65101a2194a10ec21d0b25019e03380b09173172c57548b58a562fca3cfc5950f3e163a458c62b0b29227e2d485af1151226e0a4884c911f0ea4196418982ce05ac0c480c703a121ee269855890cb003400a80170ef9213600a800d002e1fca419c9191075205e3128bb09023134c50647f98c4a16f432847d985b60f3a3d4c5bd13cd1e962de89968ec716ec2db88a88ea3010402284cc8e9318a4058470382fe04aa378c6250b1d06560ca84c68a53138c2944009801230e236fc00918491afe00489a08d0b00245e2464d80121d22324c00913e50bb600482ec8bf70024582447d80121922006c00900190056004801488f7002444d44798012274a23bc009111d005e0048016855f0024157446d8012280a22cc00912cd11260048958888f002440844438012286a1cbc0090de10c560048992860f00244bc425d8012245a11ec00912a908ee004897483c700244a240b1801202c20aac00911fd046612e82bc822308ac09540f788aa151a057c3710791029636287468013002443d83350149002600488c4815b001438181f6801302b407b884d001217b43d2846d0b521a04330865d0cda19bc2b6811108b60de41bd8b21125a2d841e740ad801217b431a8449088618041de80a508f202b423e835f06ce0da443288330ff223142d488b106620ce442687d902aa02bc08a81e3178e0afc12088b50b1a22f4004847b08fa28ac1a886a10c7e290c4648685149102be004863508f202bc056847b08fa051417f80e50772046434c84c70d62153c0b34155814a0d641478293028a08ec0408bdc814b029440b4111801217b407b884d0f4a11b42d4832307920f2c3b0817305be0b2c22d892c81ef08f41cb40dd87fe12fa052c3151066029411280090c6a02bc06e830710f6044407b84470892110c0aa836906be29b423b8a6e862b002406e887b05b6231418a884d0b6e1e9423685f506ce2ccc32383cf167e1a041bc837b08aa0304337892c81bb02bc11283150bf601c422c80f712822324004884d08f211f406e8aae8bf7116407b835888b303dc2238449088621942fd836314da22c427f84591171180e040816a8bf7219433883968a1f094c1a64315847a00241128635015e029418a887b060e268c08880f7088e1124221836906be0d9c5368a6f106611de0f18358862b00242f688b1062a23244c384ff117203dc22384490886269c432836314da11660e48166862b11ec23e839f0d4109b61b089a282230554462800901aa03dc2db87a508da111c22484430cfa19fc0888a6d02ce066458588b109fe13dc2838c2f1172001435e81c903861d3443d87d910f22d442af835f18b612bc18a866882ab00242f6800901ee111c22484430d02261c33888c914de0d544a0836f10f6054e16d83c881ef03dc2238443089229b4088c50b116103de22484470886054c537814501ee08940048635015e02940aa811106de0cdc43d830706ce09b2088c0f70222) (ReplayFast.packedGroup 6 0x128c08083271392130a63ec56d16a2158447d87230e0a082a63bc609167a1c8c07e870518ee0c8a4f6c19d13d91d7602c875d091d31ee0d5890298f30fe40dd8007072e26e202ec05d01a531de193830d04151b6e5bf8ba70db21b6c0ec81dd046931d60f986bc98e7071c11e4c7186a2058a637c1770ded2c8e59a8b2298db05cc37b4c6b82ce05b40a28c6981020062633c1db0415319634683cd033a06ac27b818a98c700dc22a89ca98c30b6c55d8b529397014402b89ca98bf01ec11e4c5b974e0f2c0bb8aa0974316645d04c558a1620125ebc3fd13fd1e7e2d58bd6842f085c3cf4c43812206ca5ebc3e91845045e1b3811694a3141c39140dd894603722edc1f10be22f5a0c4c59d0fe905ee5ef84ff0d060ef40bd881d00c61f7c52887b3116e19ac346818910d60d7c572868107920f2c27b8a4f017e0a7c481418989fe1a0c1de817b103a20e40318a5113e214444d086df18860f3415f8b9f03121fcc040860302da0a54146814106a2176c0e8884d00be314e2328032988713fc34183bd1072018c4d086df033205b40c480810fe529461be833110a527b60d586d882f705ec41884ff10720ef4341806309fe1f7c0bd866b13421a344f6886b06be2b945d38b7f18861a024f6c6050d060ef435782250dbe0ef40c487f30102180c0b68141029206640e883cd019a309c14a84990bfa21320c4c14503120392088c111064d05ee34183bd09fe018c3ef817b077a1a0c03184ff06de0df4429837710d627b41c0837f0a16239411287df0f661ed445b87ff0dbe29541838c1b03d60bfc11d87f301661b645288b71094e12dc1f1816d019600ca4f6c4ff13da23920bdc38106fe25a441c8b7f0bd6141c0bd49ed877a1a0c03184ff0fbe0e041bf82250f6622dc52a89ed160e27041f784f7125a157c2f3856e93db0ef4341806309fe1f7c1128a5518361ecc45b80e90a0e13dc4f64c5186623082086c039021930fe0788c3e989f015c2dd8238989b09fc1238352989702cc11d441b883610842d1840493cb0b344f24c49854e16023aec6cf0eb931162f58c48975b2eb40954c4388ba172c0bdc4f702f530fe025812c987b1294253813a9207240c1714c25894619a25b2ca4502da02043e946758cea1454347496788b6259a507ca0f0bd631245b2406380c6239c5fdc4ff11a92f465e889fe8b9b1dc42e64beb80aa242a5e8c74308052c762ed8aa280c70ce403149e784be0edc1ac8bcb031e0ee2348c5ab0be2121c52d410f88ea11cc348410985ce3032031c10f119a220440e833310a60df43d988b70212047447285430cd629544f8868d163a235c28e85230a161ffc4f388e511022074418883914aa233436f8bd100c61fcc0a282ff01ca0d640c98bfa80c70204031803317460f8c0cc898315ea0f342838aea97a318144728a5511c2229420483e90b1a16544c185c70442141c31a82970e952c761be89f10a22047445b87b30a86238453588a507d2309426384cb0cca0ff407a8571163a10722a1c37d0b4a12f42a1498d8b4e0ffc4c64a7d86a62fac1ac49fb97a227ec144448594fa18643a58779090a1b1a612c32313f627c2602c35f10512b1e59e8ac70d19300625184a702152fae0c78150955305145fb8014821f043c61c49f3840625fa4f6c4b512ab1aec2b84935925e0c82087c10f126a0df451f49358666142c427410f93e6043c554837d13d9043e0878bdc825f07cc49a410f95520df408484ff0f5622bc4f888310a22146c41a895510ce043c36f8787099604bc5d14bc5803e0162535c407099e03d45354bab83320b641e64b0585520c82535c327064607e43308a6a95530ccc602450184062a42084c5010212286a501c2d9034e0f32280c10914061fc4280887c9407042419989f3184a280a523c03900760c9a4f3c86b06be2964550495586be29644cd82d91801136e1af82db015d043e087895489af0294201418b8a0e2cf209ac18b077104c650388eb0b4e22aa084c10911020ccc429837d103a04c409a88e509b6135c46b84bd11c219ac418868d107218145d1842503f22d6c43586df12aa1fca4c9c3ef12cf11742b9495b81821bda25ec2030b4a2f4414488fb0979136e40e888106fa239446684db114a16ec4f883e917be144441c84d112b60ff4435841d16b60d7c11583c892b7255436f86e997461fca2a1c37d040626cc5e8828917560c3418781810c2e042c37386e9178a1ada084c109187113f62d8823689e702fc582410997ba04242ba8333023a150c25c851709b6103c27e837d07020dfc3c8884b109e128c4c089930806262c3a1874703621bac27944fd8a8612e426d8109026204d419984fd12b62e8c4b38aa892b720c441f48518c0a07e42c844fd881e15d427e884f0aea103c27e88af0f56145c39a86610cbe291c19084bf0d2223440fc83fd0c0a16f42c844fd9326256c23884030ce619d43a184fd0e45150e1998131026a150c1be838106fe308442c88510f22212c427895509ae21242dd89e7104e2a7e36f8a7f97461e3a4f3c2cd07b2279402a8a9e8a87150c4cbc4ff11a5259e4aa86df0f3920c61668b328a8704241998c051062279c2ba84d70b622e9c1e583c9132e06c416d8a5d09fe1eac45788a10db2259c2a1841f009e08ac3cb832092cf1cd44bd86910ce626bc23a8a7e9063)) (q (ReplayFast.packedGroup 6 0xf2a62dc4f70cd61a045f285f70bce1c8c4f683ca874f0e9c5ef88d3146320fc08b850b05ea201436f889118b61e7430180811461325608e83bd067931c66388a52874f318408e83bd067a0e9c4694c9386ce0da45f6c83f11222012548c3e7083912a61ff855d0b662a442bf81fd0d12184c25f84a909562fb420e4c918dae1d5424943a78f82045c2858bdf100a20fc44883a7074a0e5c0588155191f01ec51881628db71b6c3344c8d920a02c25c3c101170d322e1b38826970f2e1c4ea4c898bee2d4a643c495166317fc5984c8387da1072428c101125e21441934c7f874e2d8263dc2d9034d31de286874a934f0b3416c89a697d7013c5f54c6f945a302c46246ed88ba1bb2630cc6111a531ae51487fc807b00f401d858298cb1c2c3bc4c6198ca21643f2817b18c219ac635887106160d7c28588050386059c09c834898d731843f2893702f6142c40281c3106227ee41f86df13ee27ea634c5f70ad9319619987e498c30df43f2833310b1316e3e0814505fe0d64159815513ed133e26984ce925f24bc4ea4c5189a6102a625c9ff0256015c028898a988b055459d4c378bda141c63f4c358c6a045a5ffc17315b2198419149358c2207fc49a497b82fa05e44bd8322976b0f2c1e480bf18dd2b1e1618ac6953b1b7c54e403788de00da5d4c5af128d2b1e1b38c44941f0d9c50749cb821e2b1a242c475090900de01b89ca87b708941ed4a57871a295a4adc46f12b52e8636f8bfe8003089400049f38b3e27ca4c5c03d131504c6112813080e30ac4038463b8ac20fa42b6863b08412a5e5168a6c8c0300dc01d878905b611a62db8236844718fc3228457091d069e0d383ce842b1e5c1914117822e23bc45f87bb0cd6088c112817b0a7a085454b87e30a16200c4f8868d0a2229341b3835f107a21bc36f8b9f16de141c0cc8331079a215c15f8adb0bc213dc4e88aeb0b9218042348bef051a006412d8ba093a3184c2cd855d0ada2a0c25a89d095b70a3c4dc825b04c6113c0aa4a838a0e15b427b84b50e462b6c5704a4d8cd61a340bd853d15060f2414f8a4c952f0ce41114a8389ee141c33589f10d1a0f241e58523053e311405f8902842b045c0bd850b10062a5c5ef883c822f088c08b8a83042a0cc411285a90cd62b4c4f885070d1a18243088b65170603c40748a991752291c30884f718ed2ea63c885ed09ee12d435d856c97072b6c2718b4896cb06ac16f83cc9507045c10a82230662141c54182df05962f8c33584f70a0e216446187bf044a31dc3464a8389ee230c3df866b0d1a1824308872313da0f32448c6df0f820d4c17f825b11221e7208bc22318a2088c08b850b06fa0dbc0bd8331104e1fb43c986df06a60bfc12d86cf91221e3a184cb3f0f1a2d1c5908b7a842b088c19c86cf0cd61e043eb82150f9e0d7c2838308842b088c3678a830b52142c3e387d702f619ac1128a990d1a045c28387e10c0a18443e583310dbe1f342f684f718fa0fa43ea85c1142e163c10a8155153b30dc5b24a8386721f92367c22306fa0cc419c87cc861313dc1e483cb15b22c82111c2230612208436788ef0a16200c45f87bb0cd605ec2d88bdf0a0e20f454b868d0d1e2a741af886f16de06641e682c705b22a0c2f3874b0c3214846084a838a0e13dc575855f16a215bc25a8a8296df1b7c6354a9d8a0e07845d384f70e952a5e1b7837706fa21bc42b86df05fe25ac00c80071123020464246cf8d9e208240acc5b0d1d1b3e3f188bf0f7619ac0bd853d0a162f7c401883d0d9e1a3c62d835f10de1b7c0e18c0318d205b2367c37d0666215a184cb6f061219ac4118507022e142c40a8789112216a44d1835f09ee203463f8a970d1a1a3c30486110ea61c8c36789ed079a0b7c3638adb030203c402d812a952f1fa440486df102a1e241b7837d077e202c55d8b5301660bfc54b823a86132dbc111866b0d060ef4356830915a62e0c33582db0b6e05ec57a8a9d0d1d2e0e2838b829743001c0aa4b838b6e2e0a184c2db0cd61efc63285ad0612201446187bf0f820ddc1be8bcd10e221641b3883f0a0e13dc6258c6096df05ec5b787c90cd62244340836706be0da45c6c809101a1fa460181c30dbe05b4040876c949300dc5244b6f84462dbc335850705b616c45698683077a1ab40bd8b830d1e0f3454ec511033217b454e864697070b6c55d837f06fa0b6c2f68b0b0c8e13dc3a9870b041a08dc01b80bd18c12dbe0bd87e5179a0d9c1af8369107e21c440281c30dbe300c4fdc16d01021e722cccb7f16dd088e2ba817b0b3231ec1118c83104222fc477885706fa2ed425e88a911b6134c4fd42238aea16640bd866b186a20843dd88bf11de2e8441e850b10062f945d4835f10de1b7c111836f0d1a1a3c3098b83057e0b645c685e1065631a414a4b8d8a0e15744c7859d044e13dc5c685829707141c1e6819d035613dc5c1422392d61b7c1118041060e32160aa816c9903088c0718354975319ac3408b7f03c217dc27b8ba8986b15d42cc8bcd0cd615d434185ed190a320461a4c858bda183416d863e98f731ec2ba8599190620843dd88bf11de150c42b4c838cd618346418bcc98f731ec2ba85990c1a0ccc3e482db16e9320e5ba8c81877e2a6263dc3330fc52bfe1be866b13360f2c57f8c7a98ff0fa42d58bc30ada03a407886ba9393) (ReplayFast.packedGroup 6 0x5040a288150eda2a1c17a828f1236098c22788468dcb1b7c0bd8603050e27c428883570eda0bd40b38b9f15b50d5e0078bef18be27da143c36f06a901ae36f817b00d60dbc1be8c0b050e05040a288150f1e28bc6058287028a05044cf8352850f0d5c0b58167050e2b6a226c5b101fe0fe633f8b0a80d719ac0bd811d13e21a34288860500d61b942268b9f07f21d6e5f7808715510fe630186df0ef6187c1fc8603044a1d6c1ac807b0dbe0f8412d823b044216523adc169038e06ec423839705211136335868d0c0a1b7c0bd81490282051440a877b0c3e11341fcc44f169e321c2de83f8889b0524226406b93e214445cf80f101d20874335868d0c0a2b4c11286df02f60474501816b0c06059c043807b03322aa41fd806b15f20f341f082bf0b62141c4ba83e90eb6126c217854f0cad280e36f8141028a205439c821d0cd6141c2d880f101d21a3456984b512eb13dc4c186bb0e9a25d42b8444d8dbe05140a0881507c20874335868d0c0a27c42888397088a11344cf8353052201ec058823b056e2a8c08a859509a21dec25e8864933f096c6228846902b001c0408aae8faf14444ac46e58cd61a344f88be50c2619ac5698b070a0e2e0a370c3671809185636f882680ab025c02a8819021f0ce43ed4055812e018c3ed810f0ff6070c3d588af00aa14f43358831102a20d41af88670a871b7c4fb8ba30f0d043e04b87db021e12a619c8818821f025c3d588af00aa280c33583690d0207841e58ba709f617dc0cd892c812f150c02a84a9012e1b84031850b021e0d9c1af83391719043e29e866b148e043c4f8868d133e0f222a1c0550952025c37083391015025e3708063022e142c372853d043a16c43eb810f148e150c418835f012e293426c89f10a222a74535861515321ff230ac53d043a16c43eb810f148e150c418835f012e29344f885110cd61a3428384a30a4628c42af8615025e19a43cb8a3317561b6254ec8011533070c5194a4d8fea218441781c30dbe27dc5d1875a812f19ac346850713e20fa44c184f70d1a30d404b8a31821e30d428e85230d822bac3a586fb18860f322a1c54304391f5e523810f174e0f2c5ff8aa08dcb142c087853d0f221fb441886e50386209c1af88430dbe27dc53f46e180c61f34370821d0f021f5c28587c70cd61f2461a87e30a7a29341af8367146227c434687cf0f96144430282f515321f5424d85c30caa17f45cf88c4953319ac283868d13e21f5c2d783e913062a6433f859d09ee025e1d380970e952a661f485af0a3a19fc2ce856d188e31f2518c367150e1f2a50bc5c30cb1267e14f8bb489530ccc28587d70f020154031853d09521f3c1af86e58cd630d440a8a4c8953142c3e3811700aa018c29e84a906ce1f2c36f86e5074a266c0aa8a9c9337003c00387d28dcb1f1c3e586df067e31bc0438c8717de266c1fa8a17088912a6285866b0fae1e0419888150f91015602a80638d060ef4031817b0fb5015602a899f0dca0d9c1b4833306fa12a2372c055133e0df437289a78666213a372c37d066630844a686e4933f0ddc1b787db0f9e045c4d3836706d2267c3e549a78fb6045c1bb87cf06de25343e5850b133f1f1c63786df010e321c5f783f50fa50e9e569872315c2256202ac37d00aa0d9c1b483a70f9a12a661084a9104d0e9e1b48367074e0ddc1b781170666266e3e787cb0f8e31bc0438c870bfe31e40b6405586fa253402a87cd109e3084372c8270a1612a63f681c318062a7a02ac055074f0ccc3ed4055874e0ccc25c821d12f20dfc1be87d70faa07842d78507066213dc5a987230f920b6402a870509522c8a1d3c333043a1e043eb87d50cd60fa434084f70bee179c198872316a61f243a182d900aa0f3c060841a840b0c841918207040a276a10ec8d302f6234c61a88ef074e324c26986e5043a21642858805134e208c5ef883f146221c4543899b11d6101c5db899f14c9266e1af8c610cd6230c3df899b07962b940d58a98934f318408e86e1877a0d2e112833c843b1b941d384d30972234c61a88ef093608744758c970a1614f461a88ef074e20c464d887106be167c2ae8c6116fe2e9c1e48ae5074e103c3df88c30d8e1d1c200876f06be19ac370858313e2184c0fe8525134e13b41a546e5874e134c4698c3511de126c1b7837706fa21c442c821d11d6325c588850b17d9087620386e50b7a087421684330f3a0fd40174c9398c223746498859020232845ef8a31193d32866498c9518c1327e4bb8870993b15f41934c939926325e1988822992730d447783a71926142c4188c9b10e20d7c64b4c9b907e201424d87c1060e1b7c11d81c705f6034c4fb80610f3932662b5892a992f230c3df8c61174e2b9428381e10b31324e1b7837710e2324c285894d17d92c761b7837d163a308262dc2d510412bfe18589d49563134449484f09173261c22e84e311712a6654c8c5a95232ac409443a7874e05ec46943a7874e21c454888d3044a0d7c46187bf18c20cc442c8c3517be2b9457f4c5b97ca240a548c82311a60e9c438837718c222ac02b85b306be14f446187bf09ee316c64b84b9193206740d5866b13e21a3429287690ed61c9c36e84050c2a2a443604c9986be0f2a64bcc61115616cc1f4805706ee047426e89f10a22325c0cc855308fe108264bc35f06ee))) (q (q (ReplayFast.packedGroup 6 0x1dc25884b50a0e13dc33580f101d22be41bf8381186a240c055812b01cb08b4117895481570cfc090808b87020df410e85b10d761b6a03bc077010b19ac5694077805a141c1e7812d01760dfc1c084f700c307845a4402d86d200b4030806b86be1fba030c02d0dc2045c0bd806100d60bd403b8011010a05840454085950e0bd4130801702860212044c06901a50216008816d00f602c412c820e80ef00b4370821d022e01ac54382f5044a018409c866b06be141c4a9879515a609bc0bd853d0662308442189f10d1a271403b8bb9052a0a5c2f085fd14de13dc0b681470332217c4e8801b18fa1aec257856f0cd207640564077810201ec42f800f028e04fc0588a6f0bfa2c7a035c06106be00b4370821d022e05ec08e880d00d6004400081bb02c201da035c02d06be2034030821d0cd6141c4a9879515a61b8408b817b077a047419e80010332071c0dd816113fa02a41758295051a17f42ff82b1056629bc04481470895018601686e1022e05ec1de806100d60bd45438261010a005a045c90102a902161988c21108d01de0aa8397120101ae008811d067a059c0aa82590432079a030c35f0cd600b4370811702f61a0c1de806105ea2a1c1988c21108602ac4f8868d0a221814301885f001e039407a832703f2059c2788155023229ba030c02d06be0874335850712a61e5456986e1101a306c301885f01aa280c08e880d01ca03d40008199096a049a016c061005a0d9c3f5402d80c2045c0358367043a19ac569814502f614f41de802d00ee05b40cc80850ebe001c0aa808b06de0e944f8868d104e053c4fa81351075053e08e833c8117066410e817b06ce19ac569853d011627d4198883b104e0df439a868d026b19fc4e8408b843a19ac1b385070f1a2b4c1de811d101216c41a9833d04d6022600d832d01ea049c09580e9008e2b04501408582f60044042815480ef00b40b6821d0cd600b41b3814502f602243af808b06de1a3430289f106a2001c2e48ad3027214f408e819902aa0f3414b83a5056e209c49489c500ee27d42ef883b0bc2274203bc21d0cd61a3430289f10a220d9c283878d101216c416c80771452132c41b408b800e05ec1a9826719090226008826906a605b45e58154805b0d9c0a2814102920584016807d01061d7c004808584ca2f241a9407786ce209c10e866b0a0e1e34569817b1012306c5018bd5084a134c41d84bd106d00b633583670a0e05ec61a83bd023a29cc2e48089000e01dc018802d01620a5c31182670bbe0d4c2f0836f074a1a34413833d09ee021461d874a8113172410e866b0a0e1e34569817b0a7a1a0c1de875f011609a405980a306a60ee41b789f10d1a144430289110bbe192c2f08b99107615742cd8be514522a0a042c49b0b86022421a406b86ce018403583bd010902262698431106e0ff45c3408590121a0c198835506b20acc09a816680d705ec1de811d044a01ac003808518e6058a042c00700ee0cf41aa897316c101ae112817b023a0d9c1de833d06aa0cac1d2875f002205540b34061822e01ac04280610fd217f42ff8a6d0112053408e83bd0d06053c0c68007072e13bc2f0866b0fee08740bd853d06621fb4494837d0e6a1a340c4828d04b602c4250805f112e22640cc83df13a2170c40089c912de1ff20c4c5fd0bfe29b40a68007072e1784145802d00f20d4c15b89f5048a20042e1818880c317f42ff8a6d0112053408e83bd0d06053c0c68007072e08944af828d04b60d4405880b3043a16c460d82250bc213dc33585070f0a1fdc1de811d067a073c346829307c60fa401980610fe90a4e4ba80e91785073e10e85b10bc20efc1e08b5316822d4402383e3113106363ba825f076e279c19481e6811317f42ff8864810b01ac08b8683077a06343f482f5052a0a3c12d8263011201e4372800f0296053c058807f14d901e60038079010a02c40a68a6c81131fa417a828f04b60a540bd83bd039e0c1c007808900fe02c4505835481131a0c04480a106aa0cc41dc41cf8fd20bd4147826304b60a540038079010a1e3c058418d843a01ac28387850fee045c0bd8683077a04742d88c1b08d60634372800f01aa052c0a78a03072e0fa43fa82950936003c1cb821d077a0a4c03f81cf0162096c1a9836f074a0aec4f887ed0caa14442de85531002134c25e87fc8527126c3358785011229b423d80b3018e172430f836f100227c45f2851118d6134c2a9418d88d608742d88225077a0474003895f05260a541318351057e0e5c0c6814d14da089408e833d065a07e411b804700ae00cc1fa87f492bf001c03c8085067a25ac058818f029a2a5a372c7750022255c1cb89e7031a063c0f2446b843a16c460d85070f0a1fdc0bd895f092a25c418380d50dca280c1f1846a940713dc35d8571170215b2372c11d12be25c4183822500fe003c1de86e492e308941de811d000e021414a839712e20cf24afcbf710cb29b41aa836f108f27c428884f08f1f29b429784f08dcb0cf463f8354860f257c3ba406b822e05ec03585fd0bfe19ac372814902820514006844f072e1e3c0a286df029200342278141051601ec1838aa3163a1cd434683530a22113c302836f07c204740588115056e13442ca88650ef62e1c0808c9c8f1f267c14646e582d60a2c1ac406b8dbe045c03586e50292) (ReplayFast.packedGroup 6 0x1d43fe810109460edc3c2837b06f204e41e0802d0eea001c00d807913022714047812b0166011c02980b100661fd40a683f514d901d629889650d42201435186050a72200c26787f50b6a2dd201cc11d06de00941aa831712520d4c1b383bd18160bfc0a0803902c203640808163076e098c12d8135004a0dbc1aa8039023a00b418b836712520364080816306a6096c13183b709460bfc605837b06f204e41b483c1077e0ef403a81c702aa26040038035089e2714093812b01e2023c02880bd01162a1c00c85a916bd058e1b38355125203640a0835312d2071c4c0851117c2004413280b081b30d540b0814105fe302c1a983bd00de0edc131825b01b204d63da87f3109a074435f80cb18a6246a06cc155000e01143be853112ca153c264406f92d220dc29886a1056a27e4008815480730dbc012835307820de41bd803900de096c1318101094612e41aa8141181604e40168981138a25e409380f1011e02cc05889bb089d023e36e86c30db21dac35e87970a4e0364337866880eb0dbc072406f82020d5409c835306ce1e344c08511138a049c0788be103a6099400486bd01661b0a01cc35502820bfc605831702720d4c1b389c500720edc13181890dd100e657c8969106e14c435082b50bba27e4539801103a602c405984970d861b642a986bd16e2134c096804d105d00961b7802d007206640d2802506a6023c1b7802d007206640d2802506a60d5403a83c30356067419f811d02c6073c4d28297055601bc25c80e3026a2a943f6888f06622aac3f481e50c621a6c28886a31302200c08f81230b6e2a420f2c6251006077e2db8b7483b318c44c48932826b0bfc0c683b7026a29fa0c6c35502820bfc4138a2f03ca02c4604875e80df06640d281af005a073c0d5833f077a04740378aa50fda1ff44b286a3100613dc59f850706621c8c3f487570b6e2d5402b822280df0d4c1aa8c0b0282002c131806f026b28bc0c6406f8312214a005c141107204d441b88270c6a14c451786a1016217744fc8a7300160cc424b807d060a154c06984d300dd073e01a878d0f0a1e440c6cb3b0475058e0128039035e06ac0ce836f005a0c5c1bc84f702c612e4521897917e9058e0cc81a5035e06ac0ce8163031a1e14046418d86aa0504605835304c606243d9808c831326ec342416389ee00b409a85070611009601c83c3035606941b78353048e13dc2f585070ea61b542fc8024829f2514058407586de00e40d28075035e0392047c841100e098c60589bb17e501d601c83c3034a00b40a785f909ee17ac283808e804b0a0413e802500e9053e01c83790f7e27b427b85eb14a100e62858038811f0cfc1b78353048e0a0413e8753004a1b5439b80750122023c1ca41478a4e29443b340d983be0c9204acc1f0d3500e606c83cf007200b416981470bd613dc19f836f0a0e053c04a817f024e141c27b80e901e217ac0b1894a82f71a8c34d41638cf61d3435a86bd0da201d41a9824703da0a0a0a7c3950e461cc20a3c37b15f2050e27b8507158d00e6285803901b30a741e7408d89ee0784283892c80c31444521403980c22c24030833f005a02345838039134a0234030833f079e0b6457c8127025a30fc04e831f063608b44ed871303c2095406c408d80c2023201cc039024d02361e78af9025a13dc05d808c80c30dbc030813f89fe03965f688e4815702ac41f880505e60bfc36f8c0b06a61e7448d826300be22642328a6481571f0441f8917100901861b78061012a023c0bf80f101d204741e7812b09fe141c09f84f7077a12d407287e9011620740e380aa827f141c27b813f096a1aec2f685a90ad904fe11282e30e3207843914135908220e441e88370d462592030c061067e00b41de811d079e2be44d28317069613dc046c9030a0e2c82030c3bd023a02cc030808b05b20f3a045c7e910121e2c11d833c80c300b41e782bf05be02ec061812b09ee0784283808d01e203a419f836f0e461d4c39887710d8a0e5430d831f02020c3427f808d0ea61b140e987230e8602cc25a84b10836100403086810cba0d541a985870ada165c045825b02320504058803f0086091208cc8070ffe200c40088170ff9022e4208839107a20dc4fc8bb080c319ec35d8668805b00b410e808b079606641e480bf00c2021461a811d0cd6261c34684f70a0e0a7c2e5800117be1c74171408b80c20ddc610802d0a0e1e541bf8381010a07842cc807786622032030c02d043a01841e5819d034a06641e480bf057e02140bd8c350cd6261c34684f70a0e178414f85cb16920c4407480f1096a05b40b38141028a01dc0458bdf168d022e4ab80810eda1ce42d88a0280ef2f7c11282bf12062d1c01a8c19133e0a3a030cbdf0a1601841bf838106fa0dbc08b802d011606ac4c384f70a0e178403b81e1168d01de17a807712360cc43f6408b8a160214030822506fe0e041be836f005a30d41e78af9057e240c05989870bc201dc198882680ef0a3c198835504b61fb43c9891480c32f7c3358ad3043a0cfc285836f00ee0664016850709ee19ac1e1806101d203c409284b10156022c01d84fc81571fa44048c0b145a05b40438abe80c3142c1be802d0a0e13dc055837f0702018203bc02d0a160df4055866b15a601da055c0b316fe1e2c3f4880b0476202203bc02d079e)) (q (ReplayFast.packedGroup 6 0x84c42c809b0142028c29682010c0a188434b8a6501320cb419881f91046167c2c0420181ca23744758511137e22ac29687c10426216404d84a10166230c35182671046023c4c0801b078e048c2cf893f07e22cd411b820101fd084e07288dd0036142c57f880510e201843e086a30d321a74314838108b1064e0588459173903960c980e504460d5a072c193097214c410983a50782204444f83c3134617b432e856d07d203921e1c8bf077e22a21e0c8e911761edc15843a5803615742cd8309033a00f41e484f7074a17b42838b5716410e962cd855d007a22fc1dc42138426064e25c863503260e9411188b70f660ee447083bf114a03cc3d443bf8446006c1f485af09ee141c1e581e103561d3435a87270eaa101424984188773006c2ae859b061206740d583c9177602321d2c193072b006c48988e487031f0403b4357916e1ecc15888e28427006c3df88c3042623ba1a5c309033a06ac04682c70791064e00d88170d462ec44b28193133a0a2a0c9c6290a621a8c20584d10082064c05884a114020f2a188c31109a10cae0d283088653134c265431198a2132a184c01b07950c1e29b8ab08573107420f83e519210ac600d821285271a8c51a428b8d46126c298887a81cb006c1e5819d079222743d088a90596039204dc46d01350a0e0a2835684fb0c34484426b96e22b2a134c2cd00360f1a127c19d0bf20b344f6892d0da6093a047c2bf011e0b3432b8a650bfa20fa133c5c31209095658984dd0aa908be25c897902022e1c521832708e2149c14d8a4a84270f2c1e4819d0425088e00d891284330b541e442138a0e13dc590414382860f22107c0bb059a1b220f2c123023e2a420efc5ad03b307c411841d385f607462ff89b8839f11cc0a7418982ea2c220bfc17f030626020b1c5870b02105420040e38cde19b4071413592962022049c01110bd023e15f82cd0cae17fc41f407782aa244200dc01b005a023c03b887306e60dd41b8885b005a0474439835f01260f3c0cc800106622092049c87306be231c3e1833102c6209203bc08f00360dbc049807706e60dd409a835f023a13fc0c483cf03320004198881c83131ecc45b833102c6207209ac189033204d4338835f023a268c0008331104106261af83cf026a19c41af8af90312268c45f418981ca0cc4410816385b2023209ac35f145e1a8c04d89650d3a14444bc8135029f11c40a6caf1116504d6059808c80ef006c562809306de28bc047801b00ee0534155829d026a0da44a986e10fde052c5ba886e82971a8c04d869b179e01ec17d8621052a17fc5374135945e052c09a886e82970474351809b12ca1a7434d8bcf0142128443485110c4a18844938af110da29bc1e787ef07fe01f40cc88610002022440640778126006c1b7817502fe060c4c0886912ca14c435186a110de18140a5886f0fb201da0a6c01b10c61e54049836f005a28bc18b808f023a2694059809b10de0b7c0a68953029e21a40b181890d4206363028b74831314442a685351302000405880f5101a084c19641638d3a144429a8981016203d415c414f8a621a84302867f0c7d0536431879501c9026e351869d0d3614d43a440938126026c1b884ff10a5026e049801b1589024e1b7814f12f205341af837306ea0dc428584f710961fb428380e510ae026c41386a30d3a1a6c5e785350125026e2f58ac7013505360a7801b06de210c4348a430a22058c520814c82c7290c28886a30d39053e1b789650a621a8c3508605029a0d7c33883711346215a0a6c01b0f2a21bc431884306f20dec072814b877e04d64a98b7481cb141c27b8b3f01c72c8404dcb7b1259023e016808f11e502663e080b1023a038c285880502aa01f40b2408f80360dbc04740938f2618a4310839701622a8c03d85ff0529023e62a808f09fe2392047c8710ce20d7c01689a30a7a307c477869d0d362f3c29a808e81130bb4044408f8f8218a43108155016201e64a28a648037006c1b78079116e06bc5764079805a231c238847315e222cc21e843b086e026c04c809308ea11bc29889650d421a8c45f8079168e023c28587f6811f1e9c1aa835302820ad4045cc45016101e616a85f50c8501d6277893280df0994134801702aa053a00dc4ff003500962ff8814803700941b3836906de00b41a9801b0f8a239c420880704c6096c6058bf302aa26ea00dc36f004a0d4c1aa836706d20f041df833f005a047400d806f0f0a1fac3f687ff04c6096c51780e500ea1ff4071888f06622aac3f48c3f00f218c434d898903b214440c886a314da03544c080b1100611440bf80b30b6e26945798a0280f318140f240758a62259431886a30c0a200c19881df0fd101be1a9835506ce302c17f814100de20e43da88e510a60edc131825b01621fcc426807b0662207452a8b41008e015c01983f5114901be17f835306ce00b408e800b076e096c01c8053945e08ec03d8a2f190900e63c986ce80170d4c1aa8827145e002c25c80e3111e0ac40aa818c8017209c605835306aa0ef40378837001614c415a863080370dbc012835306aa0d9c1b483bf005a047418b837906f624a401c87850fd61ffc131825b00ea1ff4080801b001e052c05880b30dba1dac4c084f70a4d006e012836900720dbc1df811d06aa0c5c49483670fd61ffc1a9826304b6) (ReplayFast.packedGroup 6 0x3f408087fd0a62006416584f7149e022c02683290fe9022e3fb822508c61b22037c5a10b6a200401cc4cf0fe900663fb87850232240c14f829b11f60c840b186670e8612dc0108796801301e4004835f158a01e41af800901320064198880d023a016c04c807900120d7c4a988630f2a006400d811d079a0cc44068af515ba0b1c43786a3007221a403780e907f230fc35b80ff0e861b64095898113fe147c116822b00ae144420189930d32277451c406f80f20d7c00d83cd058e30fc56e8863089a049a01cc6a31762259431483b113fa071c000401980f20024370809900f2006c1af88430f2a218c4a98019101a306c005830f061a141c50183e910c201bc01c8ac480df047402dc199000100e656e886315ea0f3443782bf058e1a8c24d89db142a0a24436401980f20d7c562807906be210c00c809912a6006c1de8039033a06ac1e28843022614f4112879504de016c43785ed00be03a4078811f00660c8a02fc64708c62f0c22a806e8073026403c835f1086006c1e68019022608944a9886304de0ef402d886f16ca0b2c2f6803908c62f0c093812d004203f4364405b8d462a1c2dc869914de18a4490401980f20d7c08989530d3a1a84351860510de00641e28b74803301e41af801b079a0afc02d8019001e024a02dc08116720ad4146401980f20d7c137801b079a0afc00c8039029621ba01cc0f101d2089403c835f12a6218c3ca801b16ca0b2c2f6803313aa0c84191820510d207e409089db10da24f431d886080670c340568bc08033049c09680f50202011c4348531027e028c268858b0d41002e00d8add14410026004801901320ea45178c0b00160cc411d8a2d09fe0ef452a884d03a61ac461388e3031a1a6a00ccc950032002401984ff0071014e02284d10f6100e61d683ab0f6a017c058403389fe0d4c131825b06aa050460582ff0dbe1ed43f9884d01620204019846501350066004800b80f213fc4b440098012002c64a896b0752014a005c53d00f200b408e8019062e0ea41b3800a80333254004c33100120a0c36f8225023a00641d583ad022a00e400380350f4e010c022879301160d6409c8149138a016c4588593089e09044b0405b80361dec051877d094604044ea8b7d064e0c34103826b0d9627b4093812b01e2261402d40a38a620c42045c26306a205ac043844f0a5a2e7a01cc0b102aa0bcc6474019801201e414186df04de089429e8099003604741aa8353181604e40a0892904b6098c01c808b000e00d42278087150e05b400c819901b217b42d489c502022754093830d178203c4056406f95ee0fc424783210f2e1d5a004c33100f202ac645814301ca05544fb80790156322c0a180e502aa006c08e80a30012028408a814700de0334080832703f2079c1a880c680df2e7c188806f0422079a0a3c353181601ba051c0ab014603940aa8147181211620a3cbe106a5050e03c85110a62290c066413f8a62134435085890621031e0b580c702cd03961d58353056a1a82066c367106d02ae00780070022028e1b3875e81371b7c17f835306aa111412d81411572306204cc3bd00f20da41b3835f10e2026c08e80990679026e1d4813e813301e41b4880506be21c41b3883f0f8202ac22c805f80f60bcc529835102d500ce02f803280f300b403c88c70f86026415888f0813301e401688c70f86006c0668825061202640ce81ab023e02341e4829b06620c9c42d4099805a01e406688250132231c3e183b911da18d419588070446239c04d83091082067454384f703c2028c46f83bf115a20445db88b4819b00b403c88c70f86006c1a5409b805a01e446387c300360c240ce8142813300b4479807980f2039404d8099044600b41d28309033a073c27b81e10146047c0a389808147128c57489bf0e9a1c8c39387670806149c578409980f2088c04c80e50036028c45b87b306120ee40ce81ab11c2023431283c9058e085c40e40a380f2026c07286a3094604741848199039e25e427b81e101462604578811f15d226fc1dc80c9952a1d32051c51104a9026e07287af1166026c15888da8137039403c88b30f5e0ee446c822311ae1ec404c86350d46026c31283bf094205ec45187f90752178448388688133039404c82230036235c45b87b310a60404184819d03560234193829b0791026603c80e50446006c0168309033a06ac0e78979079213dc04c822f0f26023415883b9052e0b1c42b885510161a8c3128baf0b7e323204cc01b00f20f2415f80e50f620ac41dc808d11b623641df82970d4619344514095880627fa03cc39500f2006c477850b012a0cc40a98822812b201407288dd0f82006c42c821915fe20fc438889108b20f240e3807b011f0afc6384079872a1a8c07287c10426216404d84a100f2189434c852d012a165c2de8c97081222ac047859500ae275a04ac21310b21a8c03c86250d360ea443886710f82026c25080a10166230c3df801b0cb2241406683970192208c41f84f70a16141c402826902ca093c09c824880f31f0410988590136028c351809901de20141c0809901ca1f0410988590136128446e86a30036144429680790d2e325c04783c7023e260203cc7c1013603bc40281c70a7a18d401680950c4201e204cc7c10426216404d80a30d4602641c08c54813323ac2ae80e50f82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c095805700a2007416f89ff119d0c1e181817f0446091442a88eb066a207c2db853d066e1f841de88bb0f6e233c153ca43054e0c94186830901220b240da801f0f2e1be2153c2a703f60c22181c17f0446091442a88eb066a207c2db853d066e1f841de88bb0f6e23644678303060e0c9415382e3024e04ac61f805101d2242a184cad705ba014406081290c8e19145b885e50d122c9a183c53d077a22ec3db8319061621b416588ed071a2e2411b812b017e2b5a181c53d077a22ec3db8323064e07fc5c4812b05c72b5c13ec2dd01822d7a0bfc24510aa0cd440f83370fc222ec3db8b2b01fa21b40bf88d904e20b2c467850711da0e3c56c89f10d1a0c8c5948c3f0a42182413e422981fa049c0c4817711e905fe1228855066e1f8407e88eb066a207c2db88cf0bda290c0bf817713aa0c9c09582291781068e0d18c1285bf100c4c5874303fe2da201bc03702590b2e1ce829a84e319ac13882b191da0a6e353896485170a6c52e428586d6268a138c6710cd621b41ce88ec84d717e4134c36b130d099e1f886bc849f088c4004245865e0912124c3670bf21d8204bc009012d091644183330481090e2d8822e82b322ec001c67106be0dc418583230692000c1e5868101b613a40ac86ec8483233c00487e082b707ec0ad8252807317d459f86810c8e19bc2a280388263207c45380570262297c25c87b716e21d0c2028a7a84770f24118823902ea0a9c524422f8bf207c44d642238a16233a10bc5ed0b5615b2109c50707d2280a03bca5d04060432027c5bb04060ffc4c680770a26161428c86650aca158c47d83250556041402742118bd6141c27b874c841f13bc4e640318062119c1fd420585920b7436e404f891224b436c84810d6e013c20f4201848610b208cc8c10a1a069c1bd8118834f2cfc27d850d125a2c840d341e785ba08da0f2c677171d077e101832483a719c433441cf8c4a2f9a0d7c1010946130c521832513aa07ec10181ff0306262c201805116e61d0a0c9c30b16560c0a0c6c5a7185905ee22c81930d3a06441aa416b84060a244f9832505562e220b1c67110b9055616e82c91259052e39f8758828f127c32c414386ee0d7c09fc66b13e21a341e489870c6e22e209ac517098904961cc8bf88243302c23d411f8c7e191c307895a823313ec1e483cb03362c8208ac64904b6301a089c5a91845044640a80810c06061c0b640e58946260425f810509ad038e16881de81b316fc4cc40cd8cd60da463d84fb19121a02055c82b13c22172051c1f1101d026e2c985950c4a171a04cc2cd18b5024e370882b06c22172045c80d0ce204d203cc6710d020d1c00183c9053209c4481407787fe168c2c1406f82ea1c0a035c4751822186a026c37905862cca019c009009a00cc02fc331109d00ce00488350f5622bc1de805f119a1a8c4688bdb13620d9c019404d8662006c004883506ce1eac45783bd109e017c0268bdb136200ce4e7819d04320de44f6870d0065013600488cd109e20d41b3811d11a20134433830b06e227544658531102e16e41e58199162e0a2c445840b060d013600488d1119a213c41a8367023a013446581010bd601ac0cc85f90d02197c559825480d70024465810111a21eac4578683079e0f2c093812b05a60b0c1bd801d0db21b1c10787970ef2103c192861b081207e459788cf07fe168c561405f86ce06bc1e782d30e2e244a026c0090a6225941b783ab075a24ec04f8077138e1fea023c5fd001900e622a874e806717ac2fa868101c6117c140828503ae095a016c4c3098a13ac293401b91a600260048079005a006c1af88728037002403c802d00360da4403401b805a002403c83671082006c01987c50476071c5d0401b805a002408e83bd00f20d9c420801b006713fc473401b8dbe1f14141877301020cf408481551741002e14a807b0161002603c8009001600661b4806a8017002403c8369001600cc00d809900f20da41b387eb06621fa456e87f70f0a047429e801910062bd42db82db033a00e40928237166a2dc42f686d9055218fa01cc09900f20da41d483310fd2006c4018af50b6e0b6c0f28add0fee2a444db80390bda21e4323850709ee2d6201cc19d05b6318c5af401987520edc35189650d361894640400b813201e41b4800b003200ce27f87fe80171fb43fb807900361fa456e85b11836002c187830d006606741e2890b186100ce56e83cd058e276c08840198a7a026403c83690fda0d9c3fb8785003600b41128019007203a4078811f042a0c9c19189ed040e011c2f685a90065011e4008803023216fc4e4403980f20da43f68019035606743fb878506ce006c01c8047064e0c8c09486610cca199c187830d0a0e12dc27b867f0042242410a8b0313da0a842ec404780f20f140d5819d06d214f404c8785003603d408087fd0a6201bc2f6805e80731fac11287ed0f0a200c17a8039064e0c8c09481f90cce0c3c02384b7048a19fc0108597006500e6401804d0fd9006603c836906ce089404c87f70f0a006c1e6801901d203c404582df059617b42d4803313aa0c8c10287fd01ea04844ed88010a6218ec01c408b879a1e14401804d064e04ac10a829b130a1c64171404d81ea04043fe88170145006604c807906d2006c1e682250a7a1fdc3c28367005a04b4093898501ea) (ReplayFast.packedGroup 6 0xb210fc21f0059093e203802c848b189c016423b8c5e00b2064c62b005902a62df802c814f1704016409f8aea171204dc5bd0059014e2ca802c808b164401640438b1e00b2020c593005900fe2c6802c806b189401640118aea1032007c39d0d35001e05480a7013e24ec1278245008a010401f87b1000e00243c184d50992144429887450f89001e01f87b1049e1e9c01a80110f360cdc4cd800701d203c43a884d30f4616bc19a82130f15001e3cd8007001e00442858775049e0724122803f0f62027c02080530ea214442a4853109a61f143d180ed08c6110c2f685f907ba1ef417c875e807f0044007800701921dfc04b8011000e003c3b980c90efe00243c18245049e0ce43c5803f0f460114021850101361ee201fc0090022001c007803f0a161dd201fc783007e01044ae40c9894612e412782450022001c007850b0eea072419b899b0202290c2618511050603243b986a70aaa155c26e8429081e08ea064c24f000e003c008850b0eea091419b899b0506290c0e487a7006a147412a86a90f7a30dc1278007001e00442858775048a0cdc4cd810103920a0c12a86a90a0e290c28e84a309860a6c0644255848a00444cd8a430a3a14442518101098612e4127855504aa155c26e8429081e141c064423b848a290c27185110f4608ec3de810109460044003800f0a0e03243b986a70aae11fc2f6863d0c0a2d3c34f802d06de3272064c7bd048a0404054804500861e9c341866b019224bc14987b9080616443a186330b921c8a14dc2451486138c2888007001e00443ba81c90f4608ec3de84a30202130c1de853d0f4e00d41a286a70f8a141c3358523019224bc1c682930f7217043c582a718950a4e48e83190af619a2064c7a70c121834064428b8e560db2141c2450022001c007850b0eea0cdc4cd8a430a22093c0e483350f1628142db823b0f7902ee11880bb046909f602b8a3c84e3015c62789a9051608d2136c1ad175909764c7802b0ad9093e0088007001e1fcc27f8786848b1e4c05480a7013e0044003800f0666266c197877f001224ea11dc6a91625088e632861c834708ec1e7417f86f6256a03ac69b0d3a01d44fc835280eb004c03a835482b319c41364153891a0b7432340c58c92045412d81610521017635282f9018900b60ac802d11061ee45e388e102a623a41118801034604740e1817f06ce20ec36f828300aa1dec47680810d4605ec25082fb00b905fe0d1811d02b2088c400802d1106054c4748bc711c223ac3dc805511da1a8c19c817b103e090c4f7883a82a7233c016888302fe207c16d815282ff00b4441800902fd09062fc8ba882a70564016888300121f845e388e111d6091442a88bb0f6e16dc08c88010386054c1b3883b0dbe0a0c5d1877a82a730d4004815311820f3c59f850709ee0dec391895b0b9904661b48118836b0dbc19141a3805a0904441417f86721f820acc02d1106091442a815910d905c62fa8a6082630e3449a40ed8cee24c2011c503004503161ee86490c52194c32b869f0a2203b2011c66b165629641c3897716b627c434680f903f614543048b3d121212140aa81ad151a014401180c481db11fc3278a130a8d039e1ce869c80ef01cc13f402d805a2f1c470402d849e00b41228855066e1f8403b88d9020225dc436833502e223a409886a90f7207241ee891f062900b6476817111d22f64016886d11da091442a8335066e1f840b888e900ee236409886a90f7209741ee830102f500b6476824510aa0cdc3f0807711b2040429e8335103e0ef445d87b715fe0e0c1c2817f005a015c095812915ae039c076819282ff091442a8335066e1f8403b88d90202207c0d1817f100100b636e898b0ed600b20bfc24510aa0cd419b87e102e223a403b88d902621ee40e4847c826314f440f836f02020ef445d87b90f6e2e1c4ea832711ea0c3c18581ff10da0e740f188ed0166148c4c586dd12162e244db86fb025603b40da407782e223a435487b900ee0b2c476813113e214440bf83d31222078a0bfc17f0392093a0bfc33511d605c447486a9103e0cdc3f087b912da0f740bf883b057e229c0f88c4e8263233c1b7817111d21ee4098817f0392142c400417f89a6126c35483dd0ab214cc18a413186de091442a88eb02e223a43548335103e0cdc3f088a7140e015c098831f046e0afc1ee8199039204b4077880082630cdc3f08335103e229c02b824510aa26dc0958131033220ca03bc24510aa21b403b836f070e0ac203bc24510aa21b418584b902e223a4475853d066a207c19b87e111761ee43db817f11da0a4c4538a0700ae233c5958a5906460c8407c829b089202cc03b82b882ff21b4138817111d6091442a8335103e0cdc0bf8801039200020bfc36306162d6c0ff897d0d1a13ec2ea8c7682e3088c122885511d60cd440f85b70a7a0cdc3f088bb0f6e05fc16f80f902022364467850704fa30fc0b8836f053623b41c685ed1616316450141718446200419b82df066a207c47581c90002091442a83370fc2040446c80f5059623b40b8831084fb091442a83370fc223ac19a881f0b6e0ef445d87b7024609f45bc8ad684fb23ac19a881f0b6e09f216fc17f0446091442a88eb066a207c2db853d077a22ec3db830305be0c1c19381ff05c50b7e1228855066a207c19b87e10f6e)) (q (ReplayFast.packedGroup 6 0x2144ed4471810a1b2218ec665063a160a237c0850b621e3425b8bc3094e1174501416b810a0404114816b0251110e1db83f484c309842fd43df86ae0a520e8c4a3020219a4261857b064906e61af8680829f1f2c004882a829b10c40e68006810b02140dc88c2810b230c23a88c3115e11c4237808503a22272042c08508fa22ba042c14f08f2021404d844311390216457847308e202141ef802f08ee11140a64477915e11cc2388433049e0532042c47708ca194401a808488fb13fc214414f8886227423c8429013622bc239814f08f7093c222842c8887230c22188ae88ef230c23c847708e911e627f88ae88eb11d445f447785fe021604288c68373166c0dc447588ea11bc2f685a90c7906e62ae81b8819f1144067844e88db10a432d444388e211bc0e8c5af03a110360588315048a196203cc35f00f102ae11280328127024c055435d872a110a13ec5a704f9066e1ce840c81430d740cd4089814202220e7c6a5039d11ae29e86aa88cf14f435744618a7a137a22fc53d0d610fde29e83f6800f156400344598aa6001a22ac557000d11462aa8006889f1544003444d8ab6001a0e6c1cd000d06ee0dd8006837b06f4003444b8a56001a0e5c1cb000d11262a78006888f1354003444589a6001a21ec4d9000d10ee2508006886f152c0034431893a001a214c49b000d109e2998006884b1534003441d8a6a001a20ac52f000d101e2968006876f14c40034381892a001a17fc6a3000d070e0e18006838f071c00342e78d52001a171c6a7000d07260e4800685970e0413dcbd9077109462dd8b6c83a30fa420c41b988e211d42bf40f397b62342057c68d0d160e345144063929226a42098a9280830d7c0574007919a03cc44080090fbe018c435800711ce010428587ff0dbe27bc1cb82ff0fe6020454d83c481e723344d0806310d6010400388e7073a0edc17f87f3010203cc0dbc1b907720ec46064007800e2392079cba30081001e0208063141a19ac00388e3119a09ec40e85070b6e30d4440826f116e0cbc42981310bda268c585836d09ee1cac38886c104a218242af85d880c7018c4408337000e238c47288cd04f620740798853116e1ecc3ef85070b6e0cfc2f68c2f161600040cc82e70d7103ce1718063919a03cc429800906661f7a003c00703a22204031886b01e60ccc42940f3916e000a031c007141a1ffc0e88881023a018c47380410dbe03cc1d683ab036e291437441d1866e001a090c3c907960b1c63640f380821b7c17f8355181628b43f98141004a2132003c8e5000e21ac0908a0d119a1f7c00488810ffe09ec40e88b70f6607440cc83b90596239c61f840704f6207445b812d00a229c407944078a0e16c4173c0e9096a280a109cc3f137a03a410942cb8012220435282b883a3001c13d80011039001e46687df0012001a090c8e504f6207416588e7119a1f7c004800710d60d6c42988cd05ce1f7a003c041141a220417c87ff000e07440b680410dbe020403d87f303c604820e8c1d100810b2e46687df05ce214c2ae82ca85cf0024171c32f11010b2e46687df00122204352827b103a169402082f9141a1ffc16582031232160c2c083b9000e0ff430281cf10d614441858a43064a235c07a88ff099a18b4203884d09be10a42138b3085630bcc17380b0800f010400381150bfe17f444d427b84f61072063c0c7047a059a13dc2b106721f7a020c27b0fbe010444082b180122332020c04101e70cbc4294041907217e413d87df119a109447288b70f66105419a881d14aa07c41a58431114a235c079809b05c60ac402088e707b215cc30281f90cd60fbc25a868d017613dc0c4838d1691105641c85f9121e105221acb45046e0144361440d8d4a2f64206807488632f041a581ae8297114c1f9814b091d109647188cd11ca20e42fa827b0fbe1ecc0048881066a0cbc40e885314aa0b443d681f1069608c45e081f9035e18fc079860500a5107619a8880882b0cd440e427b867209ea0e9c30b03a50b2e1b7839d13660c2c435427b94360ccc429881d0596047441c88b70f66055c19b8881059a105441889e3009a0dbc1bd86f706a602d412381f104f5105641c82cd0666214c16580af10d50b2e4b483371101029e05382ca881b0ee41c0440b8556186a203c62d0c52118442643fb806a1a6a1fcc1f113850fd601a869883370dd40cd83ca87cb078c1aa43c7891629721e2c35304b602c21e1c10112ed0f0611a8277046d0316009825f0dbe29f2003c00701890176003805c82f7001c0bd4115800e04520dbc007036d002e003800a8113001c04443bf800e1afa1dcc0070c910bb600382ec8763001c23c43a5800e11da157c007055d0e66003846c872f001c22c4395800e11221c0c007088d0d5e0038396862b001c18a423d800e08f20f1c00703c502c600380b086a30cdc3f1434b83e22ea21a2c40115f50cb62f688d08657210c30a87ec849721143f6824b10ad0ca6004878686330b4431f4195832a13320e7c62907421a7a003c0070f8100b60e7802c81b3036401643118de200b2184c85100590c1e511802c860722c401642e38f4a00b216fc61f00590b764b7802c8597249401642b9977a00b2158c99500590a9e5d7802c81e703cc016429b944a00b2149cab700590a0e513802c84ab2854016421b8436) (ReplayFast.packedGroup 6 0xc8c0bc80db0a0200143bb86190d1a235401a83370cae1f6c23f89d504a2108420283ed0149001604e800503e60fb411c80c30841012601b886706161eac011800310fa017c19083230ce217841378347069205e406d81db0542173c53a82530e1e1c4c383809d18ce012404788d105f201e40f9809b0472228406183ed0841023e2f984e9088101e6329829b0c0a1a3446a405f866a30aa011c8d3006e219c3388023011d009617c83dd0a4201e2011c335103200dc03f8023030e234419a803710ce19c40128157065e0ee40e481c1109e0a5c3ed8b2b09ea140c02f88d50742017202fc8190f560d6c4bb81e516b61d2c0fd8c2b00bd009601b88670ce200920c3c1a7006e219c338868106c61fec197884f004629640c3807f0392070427a87db16561fec0e087db03920ee4197884f07a60a5401b886706161fec3d5807301022b4424486f3051e091c15a82590f0e035409d8b8b0d3623520c3c2e9077201fa011c8d3030e21f401181b9866e1f6a011c03710ce19c401180258ff60d8c3404023823a061c43e803710ce0cbc4278b2b004a234401b818710fa0cbc42780230b521eac19a881900020ee40e484f50a060ae44f984390c0e0552011c02511a2061c43e803710ce1eac46a81b906c61fec197884f070e0cdc3ed8be3066a20640008023039106e601b8b4b10cd061e01b89d910cd0096012884f006e219c338832f011f06e443e404786c6241a012c18709c218d401b88670ce21eac012881911a616c4001887d008e23541ad898716b60d8c0ff81fb0ff625dc0f2838b00be1d2c28181c900ff0cdc000405f8616157c2ea89830cd215bc5c5802b01be0ed2023c03710ce000c43e8337008e14143fd827b0001011e0c38407039e073421d828c804b00dc43386710d020cd4012403780fe023c02f887d065e213c19b87db006e011c3fd81bd034e23544c3850502ba057c4de81271142040421488cb088a113a0dec0470ff6017c43e803705f2023c46a85e1050e0f741fb81bd04c50a1e33585050351098e29083c483530dbc1cd81e30d1a10ec3028538806f0f7c468805f10fa0cdc3ed832d11a616a404788d500be21f43d589870a1a141427d815d02be06a419a8819065e213c1c78131006e28ea0d4c08f11aa16a44c3815f09f61434335805f10fa1eac4f8868d0c22182419a8819162a14bc58d41a7866a206202fc08f11aa1eac02a805f10320f7c066c0cd0321017e02387fb03220df402f419186d2271a047c07f0d3a023c03f836f072e0e7443e80470ff628ac0cc81a902a310ec22a408f80fe1a741b78397073a21f40a887fb00f614d41e583c90332023a0a8c8d100fe1a743d5839d075221f408c884e80ff01fc29e819107ee101c1aa8397143e1fec0a88be7109e098c14381a710f90646288807f050e064229ec26310fa011c3fd8369033201fc1aa836f079514e61ab865689df14d43fd43f7808e14143fd426380fe098c1aa42af837a0734058426380fe250460e88d4832327c446a407f8a2206440a882af072e01fa0c8c8d511fa064427783f70a222fe4058826310fa2354335853906621cd442745398f5620644f880cd07bf011c3fd4263876207341ee41518d2e1a4c03fc35509de064403f804702a101fe1aa84ef03220d4c131888b04b602c403f83df11a214e443e87ab028a1fec1b48119109e0cc419988190dc61f6a1efc18707bd14e61d88c0f1432096c1dc80b10ff614140e642af8d362f9c42784ef06de0e7443e80470ff6069e3d583690232234451f81a7030e0aba29bc047106914d61b3835f0a6720d402388668a6317e44c7446d8406015c13e818d14be07bc16082cf08e50efe0e483dc855f10ec32b428d85ce11520e7c2f905ce0e5403c83dc830f17fc2fe888a80f30be417381bd016218a40e78407086e284432b85ff1115010602083cb017e01e2065c5c308d9031e1db869c808f1b7c06385430eb61e1c30180810282011c0c38295051a119412d8899019602c20c3c2af17f20efa023c88b111a28b4157828c804b21f41b4835f0ff6219c36f80c70a861d6c3c38603030e009402388148a5f2c2c264847903020c8c332830f18ea15ba066c36903c20332063c149018d14b612286548a5710a404d8445089a103617381cd037a1032290c1cd06020f7217bc3f30e7e11e20d3c2ff057e0d5c1e4841d05ed00e61b383cf02ea17d431f80390556069a090c0b9099902160428120842702141094435810a10d208cc0850231000e04280028073021401c41a3810a068a011c0850045013e042804e840b02141024211810a08420aac08502a9064e042819280f3021403c41a7810a069a066c0850199147e0428a028a330214484408d810a023228ac08512a9144e0428c368a0302145f544fd810a2ed2275c085158d137e042890289b30214507410d810a04320dfc085037d135e04286ba89ab02145c442e1810a0b82269c08516191346042890a899f021439940ff810a03fa1a0c085068113360428ad68997021451044c9810a24b2262c08515dd12f6042874e896302142f744a1810a2d22220c0850881127604286b4893702143604497810a1c8a24ac0850ea5122e04286c68913021436e4485810a1b6204ec0850139120604286d688fb02145314479810a1d3223bc0850d8511d60428a8a88e7))) (q (q (ReplayFast.packedGroup 6 0x128c3358af107fa1a3c34581e70c0a19a42bc809b007d037605482e70392037419b88a10972137409a87d481bb02a417381c9077a12e4002833709ba11442888a4301ba0cfc000822c826b290c288845081bb02a41738005094619ac0e483bd0c6a12e419b84dd08a21134288843b12f2290c60b80b70d1e1a2c4c080dd06ba08b40f3831f12320efc2dd81350f960afc30c801f168622f2057c1c10f8e04044bb8785015219ac3fd800903aa1fa42d88c1b039e1fac057868116160db4394872b0d7a06a418780e9172d073e0ea87e90b6207043e387fb001207c40e741d583821f1c3fd8009066a1fc20e8c40d08a9073e0e087c71486148c33581010f0a02a40e881d509aa04ac0e7823883ab0e34495892e83a307043e38a430a4604043c280a913aa07440d7838d189e312c0e7c2cf099906a62b789670cc6157c24d851d098102be08089770fe219ac3f787850bc217b440182e703520be419a83dd0fd20664095805100ae1fd421485f70bce195c30280ae83830cdc3f8811d00a906de19b87f0826b19cc2eb40b78956041426040a98a2e02a405b8af0815321d41be80a90fb6040409a80b78a2e2fa443a81e70cd6141412c838d070e0df40e780b7036e140c27a81d5097619a40e085d108061c9c23c41d59322130419284ab0afa100c3a187470e3e125c38585d50b961a041b6827f03aa082c0f786b6839f145c0f3838d071e262c0ed85770afa073a12cc259066e0cd427f851710ea079c1c788190fb616ec02b8101025204ac13684c1064a151425584210052134212cc87506fa30e2116c9390fa20cd43e44215845a0b940f78a5f0d6d079e333831b0981073e0e7832483b7145c33181c1097d073e4a18686838319742bc8714816f02d405b8546837b08dc1e082e4836f145c279419b866a1fa20c3c33f0001048609381210251060633589f10d1a0c8c304818102f3126c53441698c3a19020b0c10101fa11dc23987270689055e3cb8215064203e40fd86b6822b2e8408a8161036d052e0ff85b1046a08c414e80570b621f0c62e832111f60c343628bc10bee179c24a857109ee2efa0a1c1f31511044602881e6821b10a40e180ff887a1132079c5f9004902ae05588d481d716a42f68bc281570ce43f38009066a2222050c5af07d215b41ea857316a2158401380eb0d8a13e42848494811f125c573403980722cca03bc1c70161002e20383f4800b001441a88d3001621f41b38bdf11aa01dc3ed80ab014101de469800b10fa001441a84a900670d9c121400b800a20d404788d5129a001441a800b0066023c46a8077066e1f6c31a87ab06d61fec1978335109e206461581f10dea0f643328967014a0dbc1c7838d077e13d406dc4c908f22a341678c1501ae2d12052c66b06421a344f881ff16cd01de2fc82bf062a0bf41778301103207c44a6836b06c21fec43383d7074a0504123807702d1023e0058005106a066c43383610ce2023a050c2431031023e4a588348067234c0508819014a036c40c808f00661f6a06dc81911aa02940028bdf106902a619b887c8143001441a81f10a61023e2548005162220d2005c8d3000a20d4468800b109e023c40c80a111aa0cd443e80f306fa2cca050c8d1109e023c40c85a9000a20d42f880a1014b0cd443e40a191a2001441a82d50c7e2ad41b783c906ca13ba047c005106a1eac01bc03700f31eb416881f10b5217c401186470c7e08e449583d90ae6121c24180210c3a0fcc3a08776806f0b440f885a90be2008c0988647047224342b9848709061234010865d07e61c84269400b865e002c43388d10b52001441a85f110fa03cc31f860517ce2f7c46a4033800a00ca012c361120d008e2d485f103e20b4411c85730c8e2ecc01084170295002e468800502b220d2002c005065e21f40478025000a008c2f0803710ce0cb403c82a707f60d5c1d7800a811f1fec011832d004a001401b88670046178403c80350d321414203841d0a7210ec1c0888b07320c1a03cc14311a90096002802500930cc440c402591a6009445085a3006e219c1af8005062e008c2f0832d15c6117402487fb0bce023c088878701aa0ccc3ed8001014a2b945bf8057033211fc095841f07fe043202ec0ff02190126011803710ce0d7c22e8048804b00dc433835f00461eac02e881915c6117403c87fb014231ec27d802480f300dc43388d3000a017440c802308ba0cb403c85e10bce0ccc052c86706be2b8c3d587db00022b945bf819909920f2c1e784f506ee0afc0e381bb11aa195c31480b0811f219c57187ab06661f6c0008ae516fe066426483cf09c20afc130407986be2b8c3d5842916c613d4012805f86ea282202ec3310009012627d80a10f562b8c63d802583c21322002c84f00460cb401b8867000a000c43e4005800a0dbc0244005800a008c2f0803710ce0cd440c802506b62352024c005006e219c185833513662062012c0250a0a01743fd4005806e219c002836f070e235401183fb0659001601185ed006e219c02483630ff60c2c011800310fa0c8433885e104de234417c80790bee179c054881914b207ec002834f048e094c14887130e1a021c220877109c21864445868d05062352002c03710ce0c2c46987ab0046000c43e805f064223442f0867105f201e4054881903f6296404d88a10bce) (ReplayFast.packedGroup 6 0xe041b2880711e207241ae43818c0a0e6c1c0888487370b8c34f83b7083a0ec41df83998f8e04043fe408f86c2141c2f584f7011d0dfe19b89f306162c044d9836f070a19c41bf811d04060c941c088850c0e141c1cc855d0cd10e662528c010dd612521c0c60505fe0c1c34f887f0a22128c57885790cd10dfe18589b3066e0d961b8896286bb0b9c48c43498d9a11da1a3c5290a8d0d1604e8b5c8677063400f8950864301543e8431f85a22a0218dc42901361032020c30b06e20d7c02043118932019a183c2ff076e1a7a182c2ff08850c0627f87da827f19ac5f2837f027d0bf627184bc85f3025c61542e982022dc45e842e5802e003400a83e085c31f7400488ca8593080c2d68143022217b458584730592183c31f42d382ee05cc47a41bf96660b4c1b385eb037e122c27d850d09290b2e1b383cb079e0dec27542c389ea013428184d88313306c283850b09ee14640748189024105e627b817885330a6412942bd872e1a8215cc0f101d2135a15ac0570b662a9a150c3e9137e13dc10b80f1053703a428384d6851b11fc22a427985f2019a13bc0570b5629ec1e3842083af075c0fb4083810618fa133cbf900cd077621481dc841310a42b9898f07c6077604d847a836308940cd41a1830a125a01ec5af007a0b0c2ae8265166500f613383e70aba16bc01e82770afe1604208841313ca06843828279050e17e41b389ad09b207b410441a18b5e099c2ae82770afe10441f3803d051a0774383870b0536125414381a1036211da14dc55d053507762d7855d007a099c1f382770afe0a3420989e50b020fb40ee866909ca125c14dc5e90bb2263c13985ea851b139c336849683bb07743cb820884ef1a4413383e704ed0a1e271854684f306840d8848484ef2f7c1b384f503c2023a136c27904ee263a133c55d0b5e17e42b642658556312203bc1bb00ed098e2888454843711141db80c7029a0e52081c19f071e040a0abc5b1040627cc5498c5d08021d0c0ab86b70f2e0aac0f5832501760582103c94f08e908162f685a90ec106162e985d682d70de4582415591ee081c1bc88fa829f0dec191412f978a11a2081c0fd12f6146c0c2402987e600a4010812c80cf019c41a40838ada2d442ae861c80cf019c25a8067029e009c41f8083101216c4081878d0a0e04bc28f414f907e020c40485b10206019c3c6814f09ee141c19b87cb01e203a428a414f896a019a097c0e9066e1f2a094cc690a3d007600e8027046904361878c56820b141c0824103907e098c41380831012019c3c6882b001212d428380550b62040c082c55d0ada04bc33d82910a3d040e41f85b109ee13fc2838067096a1e34082867f0ae62d4458580270882125c24a85190eee1d9c08141058f1a20fc42085b10a16002403381e10882125c24a87770ece040c28f8c2f025e00740f9883d0cca197411c82ff056a0b6414d836f0109040e3c6883f04c6209c42085b100ce0c3c06b832305360de41bd82ff0916187441e82d916e9020e19a808281bb18fc136863c80cf019c19a806701070ce40a7406780ce20f441f816b09fe142c3f5808301ba210417f810d08c620ba06ec083023a0cdc02a882a81830afc11b4083907e098c41388090a161fac27f8067107a1f2c0a781c900020b2c42080dd0519019e41f8263104e20240b5878d0b6e13fc28587eb00ce1f2c0a780090392000419f8083167e21e41b6872b0e4a030407e818902520c8c025830d061e1aca060c2050912191c5d980c10259020e0b5850b09fe141c27b84410e5a0cfc0048263104e0db44c38841073a0b8c34e80c70a22290c41b406782d620fc13188271012142c3f584ff0a0e13dc2db878d0386118c61780eb161620bc257843d010611e428c826700ce20a426d828680cf11043bb84790e4e1fac417883f0b6e18d413188270f1a059c09c814101c203d40818105026e0554200833700ce18fc549882b052e045c30e4083907e098c41388090b6e18d42e4866d0abe19a4185816d02ce0cdc4148145028205244158305161e29cc08b863f010601f442086050c0e1d7c05883970436099415e416b8bda179c0b54291861e1bf20b5c83d02d61f2c41f878d0522141c02a882b054220242d88b9509fe0b9c0e580ff105e2f544ef84a70a3d03fe21480fe85430a440b5805510560cec3e5429189fe19ec3c68263104e20fc42084f70a0e11e4133849b0ed611043bb8495107a0bfc0b587cb052220a419b882b05360a8419082b5072e02cc19c88090b622e540ff81fb0a32040c24542b585fe031c1fd88370aba3092150c36f06f20c7c1fd861b0b3625fa14dc84104c6209c191836f06f6031c2938981106d099e333830d061e099c25b429182d61f2c131882700060a1e19b882a82d7179c27b811d029e0a1c2f68263104e17dc23c8727107a13fc14689bf020205ac04a428d906e20fc2d88b95023a053c173850b0fd607242378bd5085211142264287866a2022141c68b0d1a0e3c2924263865e098a13dc5bb15f909b606182e084ab0bfc12a4263906a0ccc0a7426185fe0fea12cc3611799037e06f81010959022624f80888417172428c401b8fca006c44341e7862200d404d840900a5076e57484e303ab125c5cd41cf8c6a11aa0d4c2e711dd04d6218800681bb02a417381c901ba10a422a8511000a)) (q (ReplayFast.packedGroup 6 0x6da037c41d04b5006603787f100121f1c00c80ac80df066c00cc8050b620064401800f0f0a13fc03780b90332072c18d87c704261fd205cc80505ce0f441b78337000228640f18807010b10ec13189f080df13dc28382e7100a16c4007878500de0afc13c8315045e1bd40f883d90bf205bc1b086650cc608e424d8ba90ae60cbc01086f30fea12d419b87ed09ae04f4295839901c101be173800f00de1fd418d83dc80df201417385b10f0a0f7419b819904261f1a00cc8030fe220140078097100e16c40a7806f003213fc137803505fe0fd40bd8407062229b2037c803001e025c403803500121f1c3c284ff04c20dbc1e482c705b213f404289810ffa0bfc1838447076e0dbc4ce8450809f19e444a401f8406169400f823713661e5c37c86e70d960c3c1448009079a26140b981b300b2013c085401182c2032a007c4ff00de201400787f100121f1c3c281570ffa0b243f681c100221a0427b85070cc219b40838497015a1dc44f98203136605ac205848505b61f6405c84688023003c3f880090f8e055c16487ed0382201c00883390fd220144f985a500de15742ce856d04ba2c2c3fa83e307de19f400787f100121f1c21e8785052213dc28c860710060bfc214844d026610ba164c00f0fe2002419987c682af003c3f880090f8e111c19987ed0562055c05642b18a220edc3a2880682af20144f986050b4a039c082c36f06fa1a84403406f801e1fc400487c700de0ccc3f6406f900a003c3f880090f8e1e1403780ad86721fa2037c0970b4a27cc28384f70b96125c3b885ed020a326430d400f900a1e140078335065e0cdc3f487ed0f8e1694057806f01f5023e2cd855d131e16742b6829104ba03ec25780ad061a19a2007c80709fe20141718335065e1fa43f6808f13e61fbc302800e829f0d9c1174143889a115422584dc81f716c40ab82030285025607d8094820f041c0a742ab91f60dec1bc808c853f1f5400488a0802f03dc410400d802e003214ec5b107d2147a13bc845109e00243e640158bc22c2a006c015001a0ca43e9411587d209da033c11500cd0a5629c8066851f150c03340c5818a019a146c2b100cd09be16f806680eb09bc03a4125824a019a045c26f0115024e13780928213042403342879742019a13ec91900cd09d61378b0e84bf20b4033425b8762019a10dc26f13f108561ab806680f701ec03341ef85f6019a0f4c2eb00cd02060408066839f097c0334087810e019a0d6c29500cd06862fe8066832717fc033417785e6019a0b0c2f500cd02fe477804b91a2012c05f40e793660a2407a8a79063902fe27f87e306a202fc44240c184ea009412b40bf81ee208401980670666215c001886f0a16200c0e18b6e814b014458c404b91a20024442804b065e215a025c8d101ee20843dd80a50b4a012c037c3e90209012e3dd80f71042012c10185a518ba27cc03789b311f60c9c1868583020203f4200833b0e860a7c05f86b680df1eec07b88210096080c2d289f3055601bc08080fd02ae02fe0048c3f003e02fc1a2406f84063174192830d01822dc41c986b68097080c2d28c5d13e601bc0738235017624ac025816105120c943cb80c081cf080c62e81ef03d21adc3a180e711f60c9c2c181010801039e0f4820318ba07bc35b82ab01820c9407e8473059e10d2060c2ab0e621d0c00486650616160c2008a430d12060c1c8406f8406015c13e846d031a297c0f78289059e0b0435e806f08ed02964688009110a03dc410811d0342200c0608215039200045b78067014a22a407b8821018f17e41a540a58a0e13dc07b882111e219ac3dd840f035a16c437a83d90cca02941c783a68183234400480f710421eec34181cf11521d8c02b80c70182236c0808a4313d604ac078817701ce30542688193046e0c9c14e84ce81cf290c2888009110a0b8c0738a668183234407b88210342200c0e788a900ae031c3b18009110a08540e482e3076e03041f5828d0841031e07489e88183002444282e3076e039c07b882100ae03040598395018d0306265836f00de0f7426880c081cf0c2c073421589fe23420e7c009110a03dc41087bb081e06b446d84ff037b0b8c10d41ad820206bc4ff830d061e100c174874313d6012c35b41a18a162342073c0e710dd048e4ab806682230a3c03340f7866a0ce43f188850012234206fc4fd0306075204ec25b00cd01ae3398b7680b7016c19b808f160230e202dc5a50406023c18589b3070a0dbc18b89af064a2d6c52c8b0113e60b2402d87e706ca317404e806b0a7e04041a382870ed21d9c28184ff01be068204ec2030b4a06640d68123013a121411b82350e360afc10a81cf07b9016e047805b060101ae10183850616151c07b835d02220274240848500d61c6c3aa86ef087e19e42ea84910276015c0de834c80b70c2c4d9836f13e6181451b808f067e016c27f85a5061626cc047835d01ee080c192810118ba0c5c4d78a5913e613d41a0435d80a213cc5b54341870a0c2c1a084c9095a0612088c2030222151c5968639003e0582164c505011f080c580808f059221f4171800485932d6c46a408f861626cc1c2836f04060c945ad8a59160227cc302850b06fe023c283815900ce0d741cd82c90fa10d764f98607040616943f3811109ee2e12047c50b0ce20dbc185808f00ce) (ReplayFast.packedGroup 6 0x125c26b82090e86025443f40e383e216c40528c1b0be2270c16880e3021e26d4585813f091e2bdc3ac8ad916521af207ac51101ea0b720d5c24f0382131a0c0c07b02d905960dd81c70301055e0d582708213073c062814906b1034e0a2877e80d31814132406580d210c403d80d2801f01941aa83590566042412f808702ca003a084c4f102ae31040244065828205140a4828d018a1dfc0328081021202c40e3843101a50b26098820685870ff412788f910fd033e22880cf057b06ec05842b1838e1152153c2ed142d0a960d0829482cb071c11e400f82ca003a0b3c167001d06ee0dd800e838f071c007407b80f6003a040c081001d07160e2800e80fb01f40074087810e003a0a4c149001d05060a0800e828b051400742a38d0611aa147c68307750a26341853a80cf1a8403342878d32019a13ac69d00cd09c634d806684cb1a7c0334263883a019a130c2e300cd0326064806684bb0eac0334255875a019a11dc3a300cd08de1d0806684670ebc03342238476019a109c39d00cd079e1cf806683a31a5403341c98c52019a01ac03500cd070e34b806683570ea403341a58d4a019a082c09b020904be2db812e82432ab4090419d8b7609c2060c0c104a5060e17381d082eb05d416941178b6e0c62016c5b10059043e2d6817081b316b418f40cd81ee30ca04bc5b10305006604b801880ef006443e406f8006203202fc2a514ed015603b800e8093101c033403d8cee24ac1c4868c80730e5c033401991a6006401c8033103100e601e80390096006402a8067000a045c17f403d8072012c02a806701b200642cd8049007a0d9c2fc8249135a13d4015806e809300e4025805500ce0bfc0024039803216a416a87ab007100661de80490fb6234c00c804b00be003c002845f03862d340e4405f91a6006402580490fb61eac08c89a6803301540338019001e001428282fe8033033440c805500ce1eac00282ff0a6e219c4ec835f0bee179c571805f00310336087804991a6012402580cd169a219a066c53700961eac00783690232069442783310fb22062024c00500aa019c17f8505001e14cc002805500ce0bfc1af891306be001402a806705fe1eac1ba837106e6213c0f084f50a0613245bf804880ab2f7c1de821d0d060014356863508ce033402a41918a820bf209fc45308ae15ca02ac86706ee0d7c02a811d027e2674000413f80aa0ef400286830d5a18d4433835f06ee1eac1e5813f0356067426f83c8819b012c00282ff00ce01540258537001e001417f80670f5606441be884f019a01220e5c2ff00cd041621481050caa0a8c03341c9851e219a0e0c3b700cd06fe173852082e705cc46941bd8c0a27ca0b9c1bd09fe142c0b9800e837b0cdc4438937066621644388b01066e221c19981bd066e221c4388c2913b106f627f821d00ce05bc1de8261060a0a9c1d981e682db05b400741b7866e1f920d9c2e70a5506c6197888683370cbc42c4185870e2752003c4450896001a038c0710bbd060e2d988aa8303085429680b082f70b6c61a823100ce07e41814173838627ea0b7c63505ce042c60f416b8cb6195c04f824482b3243c2ce881282af1054491414f87de0fc4262414b8abe17a42b74133859a09d44424117909e1eac161410b843a221a06ec30b0a4a1d9c3778497027617545c5408b8216203a016c5a90b36005c06e82f900ce0bfc0168367011503762d480170b36202c06e836f06fa098403340dd90160374085c00910310416214825481bb0d9c1e5804d0bf21e2434081bf0cc205cc191400b8016019a065c4410e25030e0e1800e815f09940c180dc81572ecc2384067815e222419780af11aa02ac41288f300ce16c42fc890d0cca07c42b98b0b07b2216c44487c307e213fc19b87e7014a052c26584730311019e444833711aa13fc06580670185032e47988d501562094000850b016f072400740af815e235400487e70666216c001887317f602dc061c50b001d02de00487e703860a1a057c0ab104a00cc47940ad84662ecc24740758be207c4071892b07b22c2c111820c801f003c3fd406f88b60bdc1b385ea803313d45b184c8801f006431a800f022e1fc4037832f0fd901be4028019001e13dc03787ef09fe141c057830b070e0602037c075003218d40078117067e02b428385ed179a13fc1b684f70e561cf424d8b510c122aec1f4863d0186123a007c4ff100e01bc3f8801900121f1c19c87e905b620142db80cb0fde0ccc3f6800f0bda18fc302810b061e129c0b581850c3a1de40828511056202dc3fe41058f0a0af408280b3079a0c8c0b9848a8217006440282db0b6e17b431f86050c8e30bc58587850d7a141c3ac829d091e042c05982bc8217003c3c28511056203943fe40cb80de1fc45a6801880df0064402806f0b6e066a037c80500de1fbc27f83370f8e1e140d887e900020664109832f0fea1fb40de830b035e1ff2037c075181e027427f839d05c60abc34e806f143102b600c85a9100901d627f88050032056405680090fe21fbc3c28335065e1fa43f685b705a22d0c540876500ea201c05781310c12141c27b8519061e03e40c4818080eb0e741718074815b006400787c7015a06dc05cc5f506ce0b5427b8507167e2ccc1e784ff093611040ba86fb0eee06cc048861d17e102b600c8635022e)))) (q (q (q (ReplayFast.packedGroup 6 0x16603b8003010617b443b8331001e058c03b804304ee21dc02187d10f32003c42e806d00b2290a036c8870f3221fc04781c1088a0a1c11180ce80b3128c18581d311262cac027855d05d2076a021c225127100fe04d804280671b2c3b88059012202f40b440038006006e28580768007000c00d808b0f91006e01f801b0066000c3e8801b007e01b40e585f90b6207c403b890f006a031c43b84290136196415f829280db1e64099888500ee01162d881f1150217e44c78bc100ea306c0528b43046224ac1ec84cb08fa062201fc0030036011403b80090f0200fc0cc81bb038e02c414b82670f9e0d7c1e583cf06ea0b6404640458036000c022807703961f443cc806d007e06ec0e380b10392099c42e8287055221fc13b830b035d01b603681f30fa21e6402b803f033204ac4de850701ae0a72036c1cb00da21dc214803f0376071c10a80b103920a5432c85e1131e026a036c5b10fa21e641f489c101d203c45d485f705390116001801b110a01dc2f687d10f32007c01f81bb038e02c419e8233008a09c42128066808b16c430282230c7e089c5e9403f81ca000200fc5b10bda13dc58585071836044c2f189ad096212d424a85190e5e0db419f8001033206ec0e3812d165202c402882970909006e001801a803b00243f2400380ee0474022816f000600b400e80c3003e072c01380ff1025009e1f48248803f0474022816f000600b400e878906ce17e404c804b0666202c10c89cf06f6047c05c401d86ce07c416681a2800701dc02280030666202c036806e80170fa42d784630ae615b45a880270ac2127437f81f6800701140b780c3003e072c07f80c3003a07cc0f58333001617842f385f70ace021c0018791108628741af84f7088214640b3871306262b8c09c850e8007072c1048287000617dc4bc867b05220a72005c03f109216744ec800b108500fe0e5820913b200fc4308795031d00fe0e5800b00c6027c21d81ef0cb1007631a811d007e17842f385f700e2021c00e8333109100762fb85e70b62030c08e83e917fa270427b85710cca19742b08497088219fc3a187050eae1c4c0b381a302720b1c16c8299041a124c1a6801d08321e5428a840501be035c4c040878396002c031809f087607bc32d4071841201c4043800380062182043c5b1062e072c31a83e90ae213dc3328497135e1d0c3ab81ab03460b1c16c808d0556124c083822b083501c60e5800b00c6027c068403f931e002c01f89d910c100fe2d88946801700d40e582670212055c13780630442002c188825e803f05bc02280c30096007c061843d007e07ac0f985ed05b616c44ec86010c8e11fc03684f70a0e05b40b38459010e01241078a6f01aa082a036c0c301c900fe2f682db0b62263c0b689d90c8e01ec043847f08b2144413181c1009202c4133886914de2bc41fe817a803f17b416d85b1023a171c03681f3066600fc3d0884913b2218413382d5021218fc11080b10c0a02cc021820302aa007c097837b069100fe2f682db0b620fa407585070c02085c2ce89d9053a18fc332816d01aa035c302803f008602041f081f9064a0caa036c5ed02da276403d879f10c2018e13382d5016101160b7880f008a028c03b80c300c6072c12080ff10ed018e2fc80c3110a04cc0418877087a024c087847f02da113422c807303a23132022c80f02de030c03b8045110a072c07f880f10ee08bc0da85e110ee0fa40e5880f0b621e6406183170cf605b40b3807b010e0204036811b088e1024031856703e60a440944063862e072c407806300e2002c542411b88a204dc0e0811a845f072c3cc81b5031f082427b8507031d06d619988448357082427b85070cfe063e1f485b11752118c2b681f30cca135c06b81b504e1011606180770bda020c02286810ce22174072c16d04ce0b5416940458b6217b41998845161630bc3cc80c309ee141c33e816d02ce01ec022855d13e60a443038518808b21dc21e83330356211443b843d0f3221fc08d80e5026e144422c847f0856108c31e860500ce01140c782b7016105be0b98887104608bc0b782eb05ca0012175c22f02de030c07f42e582e6208c15dc1f10bf222ac04b8946845f0d9c47785ad045d08d615d8255016104360d2810d04690b06109835283ff084c13840db88f2036c16081ff18ba2d12171c3dd086e195a104c605041106fe05b81bf07ba0bbc0a042df84c609d2141c26705aa096c05881c507b9062e0908ad9024d05e6335848b03161dbc141406b8a0e0f0c1c38b2b01da01ac0bc42dd8b421834540414187ca050405842d584aa0b52133c25d04cd0b560a0835485a701ec0584235840a0ad20cec05701f203f40808235033a320c26842cf93b217b4001885680e303240388052856b00d40d28270856709941318314855308cc138428783820a1a146c3351045097e1728052841327cc01a4205847608dc058400d801a2a120e7c8ab10460ad43f2414b806a069418a823b04e100be216802f0865051e15489830e95043604d8146814319dc1a78ad50d1d020e1f488870bda16bc3cc80eb0a0e13dc2b98b510ada02840138495092e199426b872f0ee2081428980d70fa20ccc19c8939108a028c191810d06da0e0c11389770105025644387990b6207c460d814b01c6221437a85f91622141c5d484f710ee) (ReplayFast.packedGroup 6 0xcd4013404789fe06e4013404583e20112020c0ed01ea25da01cc49b0a321bcc09e89c480670e1c52c81e50cea1d2a012c6130bb1000e00185050082000c02b80470066009427f80490072219a024c11d067e13fc1ed8004807300e40314041800600cc19b8300807307140c04035978215bc4d784d6804b011c02b80030092013402b804b0006015c02380490066069401a81ff009e01040128505077a0cbc12540258bf216c40f883d9004a13d428187cf0f2a218405280db033e00e2027c035009d015e4cb8002809f052c086404d8b6217e427f811700f201d2024cb11008f000c0198045866a2f72020c337006500e62d88057033a04aa019c003004f13fc03b40158b520332008c9d511b9000e0018335004e000c00a801100660cbc40540338006098401985f9004a20341098274806714440e0881b14862062008c011004e0054019832f000500ce0018261007209d400180330a22070402080390bf2243c15a40418b62215c46d81010982198c37a40398066098410281cd0072054402540398476079c109836f0066070401c831510de215c57f88da8073079c0e081c306de00cc0f885b10bf2243c5e086f500720434204805303f209ec47d88488073215c4ea88da8067098406c860504e217e401282d1077a084c0f387951086011401b4015804e00440018261002a00e400b82790066011c13281c90081011e0018261040a07340a840338066000a01cc003009217b42d482610072013c03280471019012600180330bda09841b7821303ce0814406880b0616275440d80050016204c222814c8067098428882630382096c40d8033009e142c40c403386de079c547880a802b009c008800300660cbc0018261009a09d413082630092096c1ee82af086e005442b81c9052a0a940c98aa2802b0984131825b07ba0abc14b8199009e16c41308005009603bc10482e3002a081a032c26107ba099c157404d8006098411d8205039a013442b843b08aa10ec02481c306220a94551404d840a0734059821306de16c413083bd00ca291c0a8804d10dd01961b785b1148e0194026c30b165629641a28b37099500e61308038806717b4008800304c2013401985b10006098401c804e809b0044013811d0099019628881c1151e21a2026c003040a07341098000804f009c001804d1725013e05b83dc804f000c01383370f91009e013800304c200ce2858004804f009c0088003009e013405b81f10bf209843ed834b07ba0afc4d580330fc60824159403383e216c42fc84f7096208e41ec8c2f0065013e00185f90426013401287ce809b0cdc00140278006013c01383370f9e0d8c33887c904c2268c3f1820904f20134157823704ca0b8c02481a103262312026c27904c20f7411d804d0409013e0088003077a08b401380b700fd013621d8311054a115402488c480730afc12d863f04c601a2008c0390021010e214865b0cae06f404d4041855e0f7201cc50b11a5009e130821304ce0abc01c40118006066c0088003016e09840028823066e1f9415d840f004e2374080804111de010c438830b15fe077c1b7803505660f72021c261042606fa020c261000a237408085f90f7e0ef42d687ad008221c457f8383070a2c2c1748120808302dc130821304ea0b040ff83dd04c6012415680c914ca02c403e816c8023000c008819a804f07041308445029a081413a40118022000c130802710e20c2c02081c104ea000c05b81810409010600188dd016e09844ea836f00730f7416f825a804f084c141401d91ba1efc15088aa802305cc3f24003802201dc001803900820074013829f009a0704222833100121e043e6804301ee072c214844e80870d9c2fc80090b52086408c8043139d0136008804100ee00e4001801d05c20cc4004802706ce17e43c087cd0a16141c026821103c213dc16584410e4e037c0ba871315e213ac0468403016a14c414081ed0181009e2d780268087296c1bc817e80830ce400140398006004419c833100ee007428580090f021f34112803901ee01040b087cf00c6071c03d8089035a0a7c2f0800a8073002411286350bda0b3c00587cf053e018c0e3817700c9004600883310005004603b850b0086000c00887d1110e211403b806f0f32013c0e580f70bf216a4283809309ee01641f183f1096a00e443f8101148608a409081d50c160b1201cc8870b5221dc11281c1088a00e422c820103320b0c093812d0aba23dc07e80aa8073070423f84310c7a181401c8066809f004402187d1108a01dc03788770bf2013c43f85f9004a290c42e851104ea097412a80b1038e10c422a404f83821114038804f004a2172038c1c7026901be443879900db0fa42d785f909ee2ea4231856d03ea0a6a027c1c1050e08d413a401180ee142c00840438086000a008c077000600440e580f7010621dc44380770f32010c3e8850709ee0cc413b800f10ba19c418589a300b212bc027814f138a03e41a1832280b316a42f680eb057215b2008c00300b22214178806f10ee170c214801100da1962037c077110e089449c87d107d201bc00584f70bc2179c2fb849b022206b4379824700f6018c42e867100e2021e198884480e30c2c595834d187a2c9409d406f80ee221c112867f001713dc283800a80db06840c981c9150a012415882bd08a9)) (q (ReplayFast.packedGroup 6 0x21743cc80050a0e19dc60d819900aa0a5c00f887700462c2c013855d0ada2b2425a86bd15be04b40288476804f087c122803e80470084001801900161e6419085b11836141c0cc801f10ee001402a82970026012c42e8677001217842f380230aba2b2428f856b004e13dc28c4027800619dc2d881fd112612cc05d84a515be1282011c4290136059200fc29d01d226f2007c00300420c8400585b10a0e006442e867718361e64002800912ee2d6c0f2800f01f207ec02f401380060064010800b0b620c8442e87990a0e19dc60d8005001201ac00f8acd000207ac0cc84f700b212d42b48adf002604b4564805100b9008601380230096000c00280b7001209e417383dd00420dbc0424027866e002c0028025816e0002011c0030cd6002c2d88507000a02dc00c85ed13462c2c27b801b066e061a00dc009051600240018711174a126a00bc977070e0e2c05040138cd6062a005c0030032005c40783310015003e076802309da2e42005c017000a00240018019101e0ce413b83210026141c33582f109ee008c42e801b0bc2002c00788768037048c088809d00aa0052009c003002e00140048019101e0ce419087990b5219ac04185ed1346141c43b84f700b2006c25a836d159a0cc40098024802f00140048003003202dc013801704f20b9c197833507ba092c1b7850713a627c4288845508fe10a421d8813004216bc1f4880d09ee10645ad857d028d009e1978003003219ac4d18009000a16a42f684f70a0e006c1b68335045a202c011c3c3165625dc07681e501f2037200dc00900061ca439587010936157c2f18b510c12176401581d6800b006c19b850b0036001417388d1000619ac4d1832d004616c458587db02ba057c1648b1a8047142c0d3801a8043078c13e401582da059c04080d28027000c2d485ed0cd600242ae860d17c602bc55e4009804e07c40048003002618d400a85f1006200d401187db128e0082011c009002618d400a8003004e0b440f88023005e08c2010c0350006002431a85f1002600540188027005a05c40f889671616176c16887db0f0213dc01084b10e0a1d5c10680ac806b000c00486350be2004c00a8031004e00b40f8896707b22c2c121836106d60b44061816d00e609fc12382570e26110427b84e310ce27c41b78352804f00dc0138003001218d4018833510321f2400485f1000618d400980150f12141c27b8059096a0fc4016866b13460d842858027077a0cbc0c5880b020203f407c8179006a0b5c0f68abb007100de19b8026806313fc1518004804f009c004800300ee00640414027806200dc0018321004e19ac004801300ee0064285879910ee141c27b802d00b212d401d8331004b0c8413b818b0202009443f403b800619ac0098009134609b416e4037867200c6022880e805b002400180130c6a0054016402f8076038a016c6110589008600482d103e2000c0098635002a17c401b80e3021e08e42b9813f0041009622280a680432ecc010875c8027004c455800911a60fe40124013800619ac0048285002500a619a88868027234c0048003004a096443885ad05a2176c10e8887132e0cdc19787e510b200a400988dd020200b43028bd700a5004e222824f032a014c009814504360d62016c0d9001100a60fc81d8804b000c10e828d110d002605f85f9000609a4014800905ce00140168025005e000c00483350bf20ef4197824b01e619ac0ac84f70a0e00c40f885b1018e2c2c60d83d9006a1e844ac89c502fa00e2018c8130f1201b2017c8d30012009445583e90bf20cd441181f1012e15ca012c00304d6000c01280290852002417383bd005a19ac2fc832f016e0cd412580050a0e13dc2268455088a144452189f110360e3c2d8890f07b20e9a012c8d3005210a4004802d065e216419a88231622026c0d988dd00c2060a004c0770006042c012802d00121e640368876804b01dc285802d000600a4004809501160cc40168009005200bc222887f0946011c22480030bf2025404580250b861e64207811d0cd609dc01881010a3a148c28382c309860c24201838d0d121d0c090849705d2157c12685d8805f00a4001866b005a002404a808b004a00ba018c009023a09dc521887f03ba00c40b6402f8b860024214811d066209dc161802f085a10cc232823f0caa0414122851100aa1162023c025005a000c0148009012a022c2148047089a1154222851110fe290c0434047885201540dd8245054d009601680030052002404a808b0f32042c33585f90aba25344c7827303da07d427b8507004a14641488086805b17e4014802d05ce011c024804d0f9207c42d8804f0faa251c002404f805200b41738005005200b4027809b0852011c024804d0f9216c4001866b09ee141c0c1851107b22562027c049009a1f240f88531008d013619b802c80930cd40164047836e00b62fc80290006042c1908049005a0114051804710ee251c03b4047808e01da016c5b1005a203a023c029085210f402480470006042c00c880f0b62000c33580290a1613dc28380c307b21f5c22c4049844a000c00c8938808f000c08585f906720114051898e808b2f7c00140298a0a13fc0138047009201144cb8531000619ac2fc8c2b103213d428183d90ae6125c24e89590e861cec28b81910a7e101412880288093) (ReplayFast.packedGroup 4 0x43f280bf0026002e00a800b11b9005618581850005004e1858003000a295c1ad80010fca22ac00e84b916560452007c8590006006400081b08017000c1ad8040800b00044118003003200a4000c00500020cdc03b4005800a000403b80b70012002c006c1090019002e00580050002009403b400d82da059c04081450f0d002e0008819066a01da000c003000a0004061802100160064004800d02ce04e4009800f10b9004e00a81490189003e00185b109ee2c2c28387990012003c01e85730ade2f041f884b5095e157c26b80e1088212541c587130e12122c12980bb002e263c106400f800619ac199884514b207945c885d501960302006c021000600640068001000a0024061800e801b0084001801910ba19ac00587990b62003400585b10006008400c885d007a0004009805b0369004e00280010186059c09c80210bda179c001800b0cd600640da800900062d6c0f2815b172100360f985670ad62b24094400180060064010800d000a0004004800f82120052006c02100060064002800b00020cfc007804b0012071c0098193034200340a4823c802700240028055000600640058001067e003c02581e9013a0442007c0030a0e19ac2d889a30bda2c2c27b801a8003002c00080210006006400788450026012c00585b10642))) (q (q (ReplayFast.packedGroup 3 0x4940a040058002003c00080030a1600644438009000a02dc0084005800221c40018019110e001c0d487bf0fca0014009800b1155004e27b8512800f000c00c8001110e142c05b8009000e00460b68167010205140a480c50f39001e00087e500060064443850b016e002443883870616004c00a88c9003a10a40038010803b0004438801300120054464800500060064443850b016e050c23f801c802b000400280030032221c00482790086000c00c8001110e142c05b800904f20f740028225062e007423f80030286115400a81970511007611281ce802b000c00c8001110e002413c845502d6109c1474013800a) (ReplayFast.packedGroup 2 0x39a003c3bd000200143d5800b0b62000c05488cb09ea140c0038867061607940208b5b0066051c45081fb0baa0fb400b4007800a002400681c5000d004600288d2801f00140dc400b8002000c33585b10bda268c0988503161613d40a9801b159e0e1c4e5400589fe000600088d3000200240b98004800f)) (q (ReplayFast.packedGroup 1 0x1403b832f000a004442781a7000a003c08e80010006040c05488cb0f560ef400485b10016001c10180fb13e606342078617068a13cc23085110d12) (ReplayFast.packedGroup 0 0xc28280008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2288038 : (runProg 6 (evenMask 217) (s2288038,get4 s2288038 0) p2288038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h33 h44 h46 h50 h59 h62 h64 h90 h92 h122 h188
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u94 := (R u122 (R u92 (R u90 Z1327 90) 92) 122)
  have u82 := (R u122 (R u92 (R u90 Z1329 90) 92) 122)
  have u74 := (R u122 (R u92 (R u90 Z1330 90) 92) 122)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2288038 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3975,(R u1 Z10 1),(R u1 Z10 1)⟩,Z924,(R Z1787 u33 33),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z290,Z4072,Z290,Z290⟩,(R Z1100 u150 150),Z2022,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z503,Z1228,(R u46 Z2342 46),Z3491⟩,⟨(R u7 Z723 7),Z1563,(R (R Z2616 u59 59) u179 179),Z3895⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3995,(R u1 Z39 1),(R u1 Z39 1)⟩,Z964,(R (R Z1844 u44 44) u164 164),Z2834⟩,⟨⟨(R u71 Z320 71),(R Z4105 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1141 7),Z2057,(R (R Z3263 u123 123) u125 125)⟩,⟨Z548,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2398,Z3559⟩,⟨Z768,Z1588,Z2652,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4016,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 Z1014 92),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2882 u184 184)⟩,⟨⟨(R u7 Z343 7),Z4125,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1183,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3324⟩,⟨Z628,Z1449,(R u46 Z2439 46),Z3639⟩,⟨Z796,Z1609,Z2683,(R Z3934 u124 124)⟩⟩,⟨⟨⟨Z180,Z4053,Z180,Z180⟩,Z1056,(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨⟨(R Z410 u137 137),Z4148,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1203,Z2276,Z3390⟩,⟨Z680,(R u62 Z1509 62),(R u57 (R u50 Z2497 50) 57),Z3742⟩,⟨(R u1 Z830 1),(R u101 (R u65 Z1698 65) 101),Z2753,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3980,(R u65 Z21 65),(R u65 Z21 65)⟩,Z938,Z1813,Z2808⟩,⟨⟨(R Z295 u69 69),Z4078,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1106,Z2029,Z3231⟩,⟨Z514,Z1234,(R u46 Z2347 46),Z3505⟩,⟨(R u71 Z736 71),Z1568,Z2626,Z3899⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4001,(R u1 Z44 1),(R u1 Z44 1)⟩,Z973,Z1861,Z2841⟩,⟨⟨(R u71 Z328 71),Z4110,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),(R u57 Z2076 57),Z3310⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u92 Z1372 92),Z2408,Z3601⟩,⟨Z774,Z1592,(R u50 Z2658 50),Z3920⟩⟩,⟨⟨⟨Z153,Z4038,Z153,Z153⟩,Z1025,(R u101 Z1896 101),Z2895⟩,⟨⟨(R u71 Z363 71),Z4131,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1189,(R Z2218 u105 105),Z3351⟩,⟨Z635,(R Z1470 u157 157),Z2467,Z3661⟩,⟨Z800,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2700,Z3940⟩⟩,⟨⟨⟨Z186,Z4057,Z186,Z186⟩,Z1067,(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z444,Z4158,Z444,Z444⟩,Z1210,(R u46 (R u37 Z2285 37) 46),Z3427⟩,⟨(R (R Z702 u94 94) u110 110),(R u62 Z1516 62),(R u50 Z2551 50),Z3753⟩,⟨Z865,(R u50 Z1726 50),(R u50 Z2760 50),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,Z1819,Z2815⟩,⟨⟨(R u7 Z305 7),Z4088,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1126 u94 94),Z2034,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z535,(R u57 Z1253 57),Z2382,Z3522⟩,⟨(R u71 Z746 71),Z1577,(R Z2643 u113 113),Z3905⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z992 u28 28) u148 148),Z1867,Z2855⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4115 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),(R u46 Z2124 46),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u92 Z582 92),(R u92 (R u90 Z1422 90) 92),Z2414,Z3608⟩,⟨Z778,Z1598,(R u50 Z2662 50),Z3924⟩⟩,⟨⟨⟨Z158,Z4042,Z158,Z158⟩,(R Z1044 u5 5),Z1905,Z2906⟩,⟨⟨(R u71 Z370 71),(R Z4136 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1195,(R (R Z2222 u105 105) u123 123),Z3372⟩,⟨(R Z647 u69 69),Z1487,(R Z2482 u110 110),Z3668⟩,⟨Z809,(R u92 Z1637 92),(R u37 Z2712 37),Z3945⟩⟩,⟨⟨⟨Z192,(R Z4062 u124 124),Z192,Z192⟩,Z1080,(R u37 (R u7 Z1971 7) 37),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z455,Z4164,Z455,Z455⟩,Z1219,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3445⟩,⟨(R u7 Z707 7),Z1554,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3820⟩,⟨(R u50 Z877 50),(R u50 Z1732 50),(R u50 Z2766 50),Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3990 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z954,(R (R Z1839 u44 44) u164 164),Z2829⟩,⟨⟨(R u7 Z315 7),(R Z4098 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1132 7),Z2053,(R (R Z3258 u123 123) u125 125)⟩,⟨Z544,Z1352,Z2389,Z3546⟩,⟨Z758,Z1581,(R u50 Z2648 50),Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4010,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1876 37),Z2869⟩,⟨⟨(R u7 Z339 7),Z4119,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1174 71),Z2170,Z3320⟩,⟨Z599,(R u92 (R u90 Z1434 90) 92),Z2432,Z3613⟩,⟨Z787,Z1604,Z2666,Z3930⟩⟩,⟨⟨⟨Z163,(R Z4047 u124 124),Z163,Z163⟩,Z1050,(R u37 Z1909 37),Z2910⟩,⟨⟨(R u1 Z395 1),Z4142,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1199,Z2267,Z3384⟩,⟨(R u46 Z656 46),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2486,Z3691⟩,⟨(R u1 Z819 1),(R u92 Z1650 92),(R Z2722 u181 181),Z3950⟩⟩,⟨⟨⟨Z285,Z4068,Z285,Z285⟩,Z1091,(R u101 (R u71 Z1997 71) 101),(R u57 Z3123 57)⟩,⟨Z496,Z1223,(R u46 Z2336 46),Z3470⟩,⟨(R u7 Z716 7),Z1558,Z2606,Z3825⟩,⟨Z917,(R (R Z1762 u106 106) u114 114),(R u62 (R u50 Z2771 50) 62),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3976,(R u1 Z15 1),(R u1 Z15 1)⟩,Z926,(R Z1788 u33 33),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z291,Z4074,Z291,Z291⟩,(R Z1101 u150 150),Z2025,Z3211⟩,⟨Z505,Z1229,(R u62 (R u46 Z2343 46) 62),Z3495⟩,⟨(R u7 Z725 7),Z1564,(R (R Z2618 u59 59) u179 179),Z3896⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3996 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,Z966,Z1851,Z2836⟩,⟨⟨(R u71 Z321 71),Z4106,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1143 7),(R u57 Z2067 57),Z3298⟩,⟨Z551,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2401,Z3560⟩,⟨Z769,Z1589,Z2655,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4034,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 Z1016 92),(R u101 Z1889 101),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u7 Z344 7),(R Z4126 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1184,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨Z629,Z1450,Z2444,Z3644⟩,⟨Z797,Z1614,Z2692,Z3937⟩⟩,⟨⟨⟨Z182,Z4054,Z182,Z182⟩,Z1058,(R u101 Z1935 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z424 65),Z4149,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1205,(R u46 (R u37 Z2278 37) 46),Z3415⟩,⟨(R (R Z699 u74 74) u94 94),(R u62 Z1510 62),(R u57 Z2499 57),Z3745⟩,⟨(R Z833 u145 145),Z1712,(R u50 Z2754 50),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,Z940,Z1814,Z2810⟩,⟨⟨(R Z296 u69 69),Z4080,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1112,Z2030,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z515,(R u57 Z1248 57),(R u62 (R u46 Z2348 46) 62),Z3506⟩,⟨(R u71 Z739 71),Z1569,Z2639,Z3900⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,(R u1 Z45 1),(R u1 Z45 1)⟩,Z976,Z1863,Z2843⟩,⟨⟨(R u71 Z330 71),(R Z4111 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),(R u57 Z2080 57),(R (R Z3311 u124 124) u126 126)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u92 Z1373 92),Z2409,Z3602⟩,⟨Z775,Z1594,(R u50 Z2659 50),(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z155,Z4039,Z155,Z155⟩,Z1028,(R u101 Z1898 101),Z2896⟩,⟨⟨(R u71 Z365 71),(R Z4132 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1191,(R (R Z2219 u105 105) u123 123),Z3352⟩,⟨Z637,(R Z1471 u157 157),Z2470,Z3663⟩,⟨Z803,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u37 Z2703 37),Z3941⟩⟩,⟨⟨⟨Z188,Z4058,Z188,Z188⟩,(R Z1072 u69 69),(R Z1957 u110 110),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z447,(R Z4159 u124 124),Z447,Z447⟩,Z1212,(R u37 Z2287 37),Z3430⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R u62 Z1520 62),(R u50 Z2560 50),Z3754⟩,⟨(R u50 Z868 50),Z1727,(R u62 Z2762 62),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3987,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,Z1822,Z2817⟩,⟨⟨(R u7 Z306 7),Z4090,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1127 u82 82) u94 94),Z2035,Z3245⟩,⟨Z538,(R u57 Z1254 57),Z2383,Z3524⟩,⟨(R u71 Z748 71),Z1578,(R (R Z2644 u113 113) u123 123),Z3906⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4007,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,(R Z993 u148 148),Z1869,Z2856⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,(R u71 Z1169 71),Z2126,Z3317⟩,⟨(R u92 Z589 92),(R u92 (R u90 Z1423 90) 92),Z2415,Z3610⟩,⟨Z780,Z1600,(R u50 Z2663 50),Z3925⟩⟩,⟨⟨⟨Z159,Z4043,Z159,Z159⟩,(R Z1046 u5 5),(R u37 Z1906 37),Z2907⟩,⟨⟨Z386,(R (R Z4137 u106 106) u124 124),Z386,Z386⟩,Z1196,Z2254,Z3373⟩,⟨(R Z649 u69 69),(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2483 u110 110),Z3670⟩,⟨Z811,(R u92 Z1638 92),(R u37 Z2714 37),Z3947⟩⟩,⟨⟨⟨Z247,Z4064,Z247,Z247⟩,Z1081,(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57)⟩,⟨⟨(R Z465 u26 26),(R Z4166 u124 124),(R Z465 u26 26),(R Z465 u26 26)⟩,Z1220,(R u46 Z2330 46),Z3446⟩,⟨(R u7 Z710 7),Z1555,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3822⟩,⟨(R u50 Z880 50),(R Z1734 u33 33),(R u62 Z2767 62),Z3967⟩⟩⟩,⟨⟨⟨⟨Z35,Z3991,Z35,Z35⟩,Z956,(R (R Z1840 u44 44) u164 164),Z2830⟩,⟨⟨(R u7 Z316 7),Z4102,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1135 7),Z2054,(R (R Z3259 u123 123) u125 125)⟩,⟨Z545,Z1353,Z2392,Z3550⟩,⟨Z761,Z1582,(R u50 Z2649 50),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 Z1001 92),(R u37 Z1879 37),Z2875⟩,⟨⟨(R u7 Z340 7),Z4122,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),Z2185,Z3321⟩,⟨(R Z621 u5 5),(R u92 Z1437 92),Z2434,Z3632⟩,⟨Z788,Z1605,Z2667,Z3931⟩⟩,⟨⟨⟨Z164,Z4049,Z164,Z164⟩,Z1051,(R u46 (R u37 Z1910 37) 46),Z2911⟩,⟨⟨(R u1 Z398 1),Z4143,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1200,(R (R Z2270 u106 106) u124 124),Z3385⟩,⟨(R u46 Z659 46),Z1502,(R Z2487 u110 110),Z3692⟩,⟨(R u1 Z823 1),(R u92 Z1651 92),(R u101 Z2736 101),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z287,Z4069,Z287,Z287⟩,(R Z1097 u150 150),(R u101 (R u71 Z1999 71) 101),(R u62 (R u46 Z3166 46) 62)⟩,⟨Z497,Z1224,(R u62 (R u46 Z2339 46) 62),Z3472⟩,⟨(R u7 Z719 7),Z1559,Z2610,Z3854⟩,⟨Z919,(R (R Z1763 u106 106) u114 114),(R u62 Z2773 62),(R Z3971 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3977 u124 124),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z932,(R Z1791 u33 33),Z2806⟩,⟨⟨Z292,Z4075,Z292,Z292⟩,(R Z1102 u150 150),Z2026,Z3225⟩,⟨Z509,Z1230,(R u62 (R u46 Z2345 46) 62),Z3500⟩,⟨(R Z728 u143 143),Z1565,(R (R Z2619 u59 59) u179 179),Z3897⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R u1 Z41 1),(R u1 Z41 1)⟩,Z970,Z1852,Z2837⟩,⟨⟨(R u71 Z322 71),Z4107,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1145 7),(R u57 Z2070 57),Z3299⟩,⟨Z557,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2404,Z3598⟩,⟨Z770,Z1590,Z2656,Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4035,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1019 u82 82),(R u101 Z1890 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z360 u136 136),(R Z4127 u124 124),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1186,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨Z631,Z1452,(R u46 Z2450 46),Z3645⟩,⟨Z798,Z1620,(R (R Z2697 u114 114) u124 124),Z3938⟩⟩,⟨⟨⟨Z183,Z4055,Z183,Z183⟩,Z1060,(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R Z4150 u124 124),(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,Z1206,(R u46 (R u37 Z2281 37) 46),Z3420⟩,⟨(R (R Z700 u74 74) u110 110),Z1514,(R u57 Z2503 57),Z3746⟩,⟨(R u65 Z849 65),Z1723,(R u62 Z2755 62),(R Z3957 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,Z943,Z1817,Z2811⟩,⟨⟨(R u7 Z303 7),Z4084,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z1123 u82 82) u94 94),Z2031,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z519,(R u57 Z1250 57),(R u62 (R u46 Z2349 46) 62),Z3519⟩,⟨(R u71 Z742 71),Z1571,(R (R Z2641 u113 113) u123 123),Z3901⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,(R u65 Z62 65),(R u65 Z62 65)⟩,Z982,Z1865,Z2847⟩,⟨⟨(R u71 Z331 71),Z4113,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1158 71),(R Z2086 u33 33),(R (R Z3312 u124 124) u126 126)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1393 u89 89) u123 123),Z2411,Z3603⟩,⟨Z776,Z1595,(R u50 Z2660 50),(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z156,Z4040,Z156,Z156⟩,Z1030,(R u101 Z1899 101),Z2903⟩,⟨⟨(R u71 Z368 71),(R Z4133 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1193,(R (R Z2220 u105 105) u123 123),Z3353⟩,⟨Z641,(R Z1472 u157 157),Z2471,Z3665⟩,⟨Z804,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2706 37),Z3943⟩⟩,⟨⟨⟨Z190,Z4060,Z190,Z190⟩,(R Z1075 u69 69),Z1958,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z451,Z4161,Z451,Z451⟩,Z1215,(R u37 Z2291 37),Z3441⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z1521 u26 26),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3756⟩,⟨(R u50 Z871 50),(R u50 Z1728 50),(R u62 (R u50 Z2764 50) 62),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3988,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,Z1828,Z2821⟩,⟨⟨(R u7 Z311 7),Z4094,(R u7 Z311 7),(R u7 Z311 7)⟩,(R (R Z1128 u82 82) u94 94),Z2051,Z3247⟩,⟨Z540,(R Z1256 u26 26),Z2385,Z3525⟩,⟨(R u71 Z749 71),Z1579,(R (R Z2646 u113 113) u123 123),Z3907⟩⟩,⟨⟨⟨Z88,(R Z4008 u106 106),Z88,Z88⟩,(R (R Z994 u28 28) u148 148),Z1870,Z2859⟩,⟨⟨(R u7 Z336 7),Z4117,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1171 71),(R u46 Z2135 46),Z3318⟩,⟨(R u92 Z591 92),(R u92 (R u90 Z1431 90) 92),Z2418,Z3611⟩,⟨Z782,Z1601,Z2664,Z3926⟩⟩,⟨⟨⟨Z160,Z4045,Z160,Z160⟩,(R Z1047 u5 5),(R u46 (R u37 Z1907 37) 46),Z2908⟩,⟨⟨Z387,(R Z4139 u106 106),Z387,Z387⟩,Z1197,Z2256,Z3380⟩,⟨(R Z651 u69 69),(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2484 u110 110),Z3689⟩,⟨(R u1 Z814 1),(R u92 Z1639 92),(R u37 Z2716 37),Z3948⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4066,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1083,(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57)⟩,⟨Z493,Z1221,(R u62 (R u46 Z2332 46) 62),Z3449⟩,⟨(R u7 Z713 7),Z1556,Z2594,Z3823⟩,⟨(R u50 Z883 50),Z1751,(R u62 Z2768 62),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3992,(R u1 Z37 1),(R u1 Z37 1)⟩,Z958,(R (R Z1842 u44 44) u164 164),Z2832⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4103,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1137 7),Z2055,(R (R Z3260 u123 123) u125 125)⟩,⟨Z546,Z1355,Z2394,Z3551⟩,⟨Z764,Z1583,(R u50 Z2650 50),Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4013,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 Z1004 92),(R u37 Z1880 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u7 Z341 7),Z4123,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1177,Z2188,Z3322⟩,⟨(R Z623 u5 5),(R (R u92 Z1445 92) u124 124),Z2435,Z3633⟩,⟨Z794,Z1606,Z2679,Z3932⟩⟩,⟨⟨⟨Z178,Z4050,Z178,Z178⟩,Z1053,(R u46 (R u37 Z1913 37) 46),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z401 1),(R Z4144 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1201,(R (R Z2273 u106 106) u124 124),Z3386⟩,⟨(R u46 Z668 46),Z1503,(R u57 (R u50 Z2490 50) 57),Z3696⟩,⟨(R u1 Z825 1),(R Z1656 u94 94),(R u101 Z2742 101),Z3952⟩⟩,⟨⟨⟨Z288,(R Z4070 u106 106),Z288,Z288⟩,(R Z1098 u150 150),(R u101 (R u71 Z2000 71) 101),(R u62 (R u46 Z3168 46) 62)⟩,⟨Z499,Z1226,(R u46 Z2340 46),Z3475⟩,⟨(R u7 Z720 7),Z1560,Z2613,Z3866⟩,⟨Z921,Z1765,Z2783,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3979,(R u65 Z19 65),(R u65 Z19 65)⟩,Z935,Z1799,Z2807⟩,⟨⟨Z293,(R Z4076 u124 124),Z293,Z293⟩,Z1105,Z2028,Z3226⟩,⟨Z512,Z1233,(R u62 (R u46 Z2346 46) 62),Z3501⟩,⟨(R u71 Z733 71),Z1566,(R (R Z2620 u59 59) u179 179),Z3898⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4000,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,Z1858,Z2839⟩,⟨⟨(R u71 Z327 71),Z4109,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),(R u57 Z2074 57),Z3300⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2406,Z3599⟩,⟨Z772,Z1591,Z2657,Z3919⟩⟩,⟨⟨⟨Z141,Z4037,Z141,Z141⟩,Z1023,(R u101 Z1895 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z362 71),Z4130,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1187,(R (R Z2217 u105 105) u123 123),Z3328⟩,⟨Z632,(R Z1469 u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3651⟩,⟨Z799,(R (R Z1627 u28 28) u160 160),(R (R Z2699 u114 114) u124 124),Z3939⟩⟩,⟨⟨⟨Z185,(R Z4056 u106 106),Z185,Z185⟩,Z1064,(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨Z441,Z4152,Z441,Z441⟩,Z1209,(R u46 (R u37 Z2284 37) 46),Z3424⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R u62 Z1515 62),(R u50 Z2548 50),Z3752⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R u50 Z1724 50),(R u62 (R u50 Z2758 50) 62),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,Z944,Z1818,Z2813⟩,⟨⟨(R u7 Z304 7),(R Z4086 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1124 u82 82) u94 94),Z2033,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z523,(R u57 Z1251 57),(R u46 Z2351 46),Z3521⟩,⟨(R u71 Z745 71),Z1572,(R (R Z2642 u113 113) u123 123),Z3902⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4005,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,Z1866,Z2850⟩,⟨⟨(R u71 Z332 71),(R Z4114 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1163 71),(R u46 Z2122 46),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u92 Z578 92),(R u92 (R u90 Z1421 90) 92),Z2412,Z3604⟩,⟨Z777,Z1597,(R u50 Z2661 50),Z3923⟩⟩,⟨⟨⟨Z157,(R Z4041 u106 106),Z157,Z157⟩,Z1032,(R u101 (R Z1904 u69 69) 101),Z2904⟩,⟨⟨(R u71 Z369 71),(R Z4135 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1194,(R Z2221 u123 123),Z3359⟩,⟨Z644,(R Z1473 u157 157),Z2480,Z3666⟩,⟨Z805,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 Z2710 37),Z3944⟩⟩,⟨⟨⟨Z191,Z4061,Z191,Z191⟩,Z1076,(R u37 (R u7 Z1962 7) 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z453,(R Z4162 u124 124),Z453,Z453⟩,Z1217,(R u101 Z2317 101),Z3443⟩,⟨Z705,Z1553,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3757⟩,⟨Z876,(R u50 Z1729 50),(R u50 Z2765 50),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3989,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,Z1831,Z2824⟩,⟨⟨(R u7 Z314 7),Z4096,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1129,Z2052,Z3257⟩,⟨Z541,Z1341,Z2388,Z3545⟩,⟨(R u71 Z751 71),Z1580,Z2647,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4009,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1873 37),Z2863⟩,⟨⟨(R u7 Z338 7),Z4118,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1172 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3319⟩,⟨(R Z594 u74 74),(R u92 (R u90 Z1432 90) 92),Z2420,Z3612⟩,⟨Z785,Z1602,Z2665,Z3929⟩⟩,⟨⟨⟨Z161,Z4046,Z161,Z161⟩,(R Z1049 u5 5),(R u37 Z1908 37),Z2909⟩,⟨⟨(R u1 Z389 1),Z4140,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1198,Z2258,Z3382⟩,⟨Z652,(R (R Z1497 u94 94) u125 125),(R Z2485 u110 110),Z3690⟩,⟨(R u1 Z817 1),(R u92 Z1649 92),(R u37 Z2719 37),Z3949⟩⟩,⟨⟨⟨Z284,Z4067,Z284,Z284⟩,Z1087,(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57)⟩,⟨Z494,Z1222,(R u62 (R u46 Z2335 46) 62),Z3469⟩,⟨(R u7 Z714 7),Z1557,Z2600,Z3824⟩,⟨(R Z885 u26 26),(R (R Z1759 u106 106) u114 114),(R u62 (R u50 Z2770 50) 62),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3994,(R u1 Z38 1),(R u1 Z38 1)⟩,Z961,(R (R Z1843 u44 44) u164 164),Z2833⟩,⟨⟨(R u71 Z319 71),Z4104,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),Z2056,(R Z3262 u123 123)⟩,⟨Z547,Z1358,Z2395,Z3555⟩,⟨Z765,Z1586,(R u50 Z2651 50),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4014 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 Z1013 92),(R u37 Z1885 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u7 Z342 7),Z4124,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨Z626,Z1447,(R u46 Z2437 46),Z3635⟩,⟨Z795,Z1608,Z2680,(R Z3933 u124 124)⟩⟩,⟨⟨⟨Z179,Z4052,Z179,Z179⟩,Z1054,(R u46 (R u37 Z1914 37) 46),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z402 1),Z4146,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1202,(R (R Z2275 u106 106) u124 124),Z3388⟩,⟨(R u46 Z671 46),(R u62 Z1504 62),(R u57 (R u50 Z2493 50) 57),Z3701⟩,⟨(R u1 Z827 1),(R u101 (R u65 Z1692 65) 101),(R (R Z2748 u113 113) u125 125),Z3953⟩⟩,⟨⟨⟨Z289,Z4071,Z289,Z289⟩,(R Z1099 u150 150),Z2011,(R u62 (R u46 Z3178 46) 62)⟩,⟨Z500,Z1227,(R u62 (R u46 Z2341 46) 62),Z3488⟩,⟨(R u7 Z722 7),Z1562,(R (R Z2615 u59 59) u179 179),Z3868⟩,⟨Z922,Z1773,Z2795,Z3973⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2288038 ok2288038)
