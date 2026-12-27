import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2287748 : Store4 := (node (node (node (node (node (lf 286739) (lf 26940786647049) (lf 50583239688212) (lf 3293455)) (node (lf 2214731785) (lf 62126769446957) (lf 123709890978005) (lf 10200743943)) (node (lf 7969714099905612644488) (lf 140200686117039) (lf 61029808136231) (lf 13892911144)) (node (lf 53330676293657) (lf 1925325) (lf 1974385) (lf 17047347326))) (node (node (lf 1122439) (lf 96218878664867) (lf 118761685827734) (lf 3309861)) (node (lf 3422724115) (lf 97318390276241) (lf 69825364451359) (lf 1105999)) (node (lf 51129237069845) (lf 106115624272032) (lf 8255299691) (lf 126455380754476)) (node (lf 106113677861009) (lf 15906480325) (lf 679987) (lf 106113677861009))) (node (node (lf 110511187435657) (lf 486415151055323148) (lf 1008925627905540248) (lf 3211591)) (node (lf 99516339658901) (lf 101167217803412) (lf 1843297) (lf 94568200896536)) (node (lf 2214846487) (lf 14228750533) (lf 7584194637) (lf 12482895930)) (node (lf 11476983971) (lf 53331750395977) (lf 2089087) (lf 11476983971))) (node (node (lf 647185) (lf 16040468655) (lf 53332555817045) (lf 3277149)) (node (lf 84023517438318590189256710) (lf 105565532782744) (lf 8302034753247350751392) (lf 105563585773596)) (node (lf 8191210140627843104918) (lf 40136872591368) (lf 69826572574767) (lf 139650862661696)) (node (lf 1368103) (lf 132505178546321) (lf 3219847) (lf 1368103)))) (node (node (node (lf 1409359877) (lf 26391030824968) (lf 118761551593620) (lf 3277077)) (node (lf 5436088337) (lf 62125695639569) (lf 123709890928797) (lf 11274616839)) (node (lf 7969822190145161560200) (lf 864796144299262110) (lf 16040911047) (lf 126455112319016)) (node (lf 88521357631641) (lf 5436448837) (lf 62129789599792) (lf 131955623329876))) (node (node (lf 1122313) (lf 129205167038635) (lf 119311441764553) (lf 3195179)) (node (lf 5570224147) (lf 132503030833297) (lf 105785658223678075989245982) (lf 14362001415)) (node (lf 121506840682651) (lf 1613893) (lf 1958123) (lf 12886376512)) (node (lf 7084274890716363292816) (lf 15906480269) (lf 1007707) (lf 7084274890716363292816))) (node (node (lf 900812294652502150) (lf 1062946280693907620) (lf 6241869907) (lf 3195211)) (node (lf 116558702772373) (lf 12148048020) (lf 53332555735073) (lf 109961363914776)) (node (lf 6375596055) (lf 12027736546106405347334) (lf 7315497005) (lf 123157785346106)) (node (lf 2751766563) (lf 62128917192777) (lf 8523825246) (lf 2751766563))) (node (node (lf 647215) (lf 16040583343) (lf 51133398294557) (lf 3293535)) (node (lf 18143619768341) (lf 67074169061402) (lf 1013430876934635680) (lf 116558702215196)) (node (lf 53328528793629) (lf 114912455598217) (lf 110621361578709332567638062) (lf 123158724870216)) (node (lf 3154452519) (lf 6107603027) (lf 3285391) (lf 3154452519)))) (node (node (node (lf 2483200005) (lf 8560081976655523119240) (lf 52232641372183) (lf 3244315)) (node (lf 14026940557) (lf 91882494649641645491191824) (lf 1826911) (lf 1474567)) (node (lf 102815008792731) (lf 532512) (lf 128108608430249) (lf 102266124582956)) (node (lf 123705863954585) (lf 6241755205) (lf 1085498367919587536) (lf 131955757547606))) (node (node (lf 40134925950981) (lf 1053937981860438178) (lf 119311441666201) (lf 3178801)) (node (lf 46730922074131) (lf 132504104607889) (lf 123710025162911) (lf 15435874311)) (node (lf 121506572181645) (lf 5704851525) (lf 7584194667) (lf 14228553812)) (node (lf 1335331) (lf 647239) (lf 8523833403) (lf 1335331))) (node (node (lf 112711552966797) (lf 1433647) (lf 8255168603) (lf 3342667)) (node (lf 1677910035) (lf 3355754518) (lf 53332488618016) (lf 123155503644696)) (node (lf 12819112095) (lf 1035941177416278150) (lf 130307833036972) (lf 109964048269376)) (node (lf 2751766533) (lf 101553901283135817486237712) (lf 17114710238) (lf 2751766533))) (node (node (lf 1433745) (lf 35737416622125) (lf 53332555767837) (lf 3244399)) (node (lf 13745371906056) (lf 104466155389082) (lf 15705358498) (lf 131951865233436)) (node (lf 18143888220177) (lf 7969930299079227113608) (lf 140203907735783) (lf 14227767375)) (node (lf 6912598055) (lf 12470404365078758055954) (lf 3211529) (lf 6912598055)))) (node (node (node (lf 73735) (lf 1400875) (lf 51682885550102) (lf 3211553)) (node (lf 14027202705) (lf 106114751783081) (lf 69825498701911) (lf 12885426183)) (node (lf 119857371906203) (lf 106115691389089) (lf 128108541313192) (lf 13892943916)) (node (lf 123705863938201) (lf 14832771277) (lf 1085498367650955440) (lf 139653010145376))) (node (node (lf 40134926082057) (lf 59926403964965) (lf 123709622395033) (lf 3350935)) (node (lf 46730922074117) (lf 417811) (lf 140202699579551) (lf 17046683655)) (node (lf 990878240020267148) (lf 5704818693) (lf 7315742765) (lf 16107602032)) (node (lf 3422904355) (lf 1695943) (lf 999532) (lf 3422904355))) (node (node (lf 112161730035853) (lf 3154468903) (lf 14832853147) (lf 3342673)) (node (lf 5838675991) (lf 101716973658265) (lf 123710025179297) (lf 92369446043676)) (node (lf 14966579355) (lf 40136939708425) (lf 69826572574827) (lf 117660629778496)) (node (lf 99517145063587) (lf 123709085556881) (lf 140203706269886) (lf 99517145063587))) (node (node (lf 1695903) (lf 35737416605737) (lf 6241820749) (lf 3342703)) (node (lf 119309428007063) (lf 12550750362) (lf 7248314404) (lf 102265856147496)) (node (lf 53328528777233) (lf 745549) (lf 140203773485231) (lf 15435874383)) (node (lf 783718705347707014) (lf 51132995510293) (lf 3162383) (lf 783718705347707014))))) (node (node (node (node (lf 1161947396767268868) (lf 26391030841380) (lf 120960776315076) (lf 3326223)) (node (lf 3288473609) (lf 62125695672337) (lf 123709890977949) (lf 10201653272)) (node (lf 7969822190145161576596) (lf 140200686117023) (lf 7382818886) (lf 116559507521576)) (node (lf 53330676293649) (lf 1925339) (lf 62129856946225) (lf 117661971955796))) (node (node (lf 1237127) (lf 102816082665643) (lf 999917878962077846) (lf 3326245)) (node (lf 5570207763) (lf 132503030833321) (lf 69825364418591) (lf 1695879)) (node (lf 51129505521685) (lf 106115624206496) (lf 7449960491) (lf 131952938975276)) (node (lf 123705863905425) (lf 13758931085) (lf 8187953202) (lf 123705863905425))) (node (node (lf 110512261177481) (lf 97318390292621) (lf 1008925627771322520) (lf 3227975)) (node (lf 117108525703317) (lf 12349513892) (lf 53332690051153) (lf 12080840728)) (node (lf 6375612447) (lf 1630279) (lf 7584194605) (lf 13893058618)) (node (lf 1400995) (lf 62127843418185) (lf 69827243663455) (lf 1400995))) (node (node (lf 253959) (lf 11745452199) (lf 6510321755) (lf 3211615)) (node (lf 86871620378758) (lf 1531963) (lf 1013431976714764448) (lf 109961632350236)) (node (lf 1318945) (lf 43985364631560) (lf 69826438324327) (lf 13422420040)) (node (lf 25841275035683) (lf 132506252353681) (lf 3227907) (lf 25841275035683)))) (node (node (node (lf 2483101701) (lf 128105521160357) (lf 120960574849172) (lf 3211543)) (node (lf 5436219409) (lf 62126769446929) (lf 123709890863261) (lf 11275395112)) (node (lf 1269787) (lf 1144019321196232862) (lf 1071984270166769830) (lf 131952670539816)) (node (lf 106113677910173) (lf 6241787981) (lf 62129655382064) (lf 139652204838996))) (node (node (lf 22541129293829) (lf 102816082649251) (lf 119311441764505) (lf 3244331)) (node (lf 3025491222364862709779) (lf 106114751733905) (lf 123710025195735) (lf 14362402902)) (node (lf 86322065875085) (lf 46734412161093) (lf 16040943787) (lf 13423247432)) (node (lf 8264866511433774596240) (lf 8707854109071898083468) (lf 1007675) (lf 8264866511433774596240))) (node (node (lf 1155085) (lf 1062946280693907596) (lf 8255152219) (lf 3244363)) (node (lf 116560313385109) (lf 3422871575) (lf 53332622934096) (lf 10201194520)) (node (lf 423355959239458838) (lf 12027736550504854511622) (lf 132507057873069) (lf 126456320278586)) (node (lf 3020202019) (lf 53331750363153) (lf 8523726942) (lf 3020202019))) (node (node (lf 9961593105864873607174) (lf 8781505959783715651750) (lf 6241869853) (lf 3318163)) (node (lf 18143619768329) (lf 549471593488007194) (lf 1925351) (lf 117658213859356)) (node (lf 35736342749209) (lf 128106595131529) (lf 110621361574202983892762670) (lf 126457259802696)) (node (lf 56628003282983) (lf 5704933395) (lf 3293443) (lf 56628003282983)))) (node (node (node (lf 4630683653) (lf 8560118005452542083208) (lf 51682885648454) (lf 3277083)) (node (lf 14026940553) (lf 97318524526761) (lf 53332690034775) (lf 1474695)) (node (lf 120407194837147) (lf 4362469408) (lf 132506789159081) (lf 105564659515436)) (node (lf 123708011454623) (lf 7315497029) (lf 1085498367919587504) (lf 139652339056726))) (node (node (lf 22541666230281) (lf 1053944579064422562) (lf 123709622493385) (lf 3211569)) (node (lf 46731190509587) (lf 8855234388183685070992) (lf 140202833862815) (lf 15436144742)) (node (lf 720662262378037388) (lf 46734143692805) (lf 7584194667) (lf 14362771542)) (node (lf 2617548835) (lf 778319) (lf 8255266875) (lf 2617548835))) (node (node (lf 94568470151309) (lf 3288719403) (lf 6376087579) (lf 3178833)) (node (lf 47830433718291) (lf 311318) (lf 123710025212121) (lf 126454038577176)) (node (lf 14966595743) (lf 1035945575865442438) (lf 131957301805228) (lf 12885549120)) (node (lf 3020201989) (lf 101553901350691461298487312) (lf 17114710206) (lf 3020201989))) (node (node (lf 1302663) (lf 35737416622121) (lf 6510321741) (lf 3260783)) (node (lf 17593863946248) (lf 12752216234) (lf 7315431461) (lf 139648446742556)) (node (lf 35736342732825) (lf 8560262138234951729288) (lf 132507192058031) (lf 14228774996)) (node (lf 88859811084653856798556166) (lf 1744981) (lf 3227913) (lf 88859811084653856798556166)))) (node (node (node (lf 188423) (lf 32438747488291) (lf 122060287959238) (lf 3277089)) (node (lf 7674638256168252833928) (lf 132503030849705) (lf 53332690001951) (lf 12886007872)) (node (lf 119859250970779) (lf 106115288670369) (lf 1925227) (lf 116559775957036)) (node (lf 106113677893777) (lf 15906513101) (lf 1085497268139327664) (lf 131956831289446))) (node (node (lf 79791760533807327459983364) (lf 59926672416805) (lf 1008925627905638600) (lf 3178821)) (node (lf 46731190509573) (lf 3959840803) (lf 8265145767599913156766) (lf 17046757502)) (node (lf 990879889489035404) (lf 11953868503918762827780) (lf 925805) (lf 17047126142)) (node (lf 225203073663139875) (lf 1827023) (lf 999516) (lf 225203073663139875))) (node (node (lf 139271) (lf 7449468971) (lf 14967070875) (lf 3227987)) (node (lf 2080563219) (lf 106115288604825) (lf 123710025113761) (lf 94568469331996)) (node (lf 12819095703) (lf 44535120453641) (lf 62129856929839) (lf 123158187999296)) (node (lf 99517413499043) (lf 132505178579089) (lf 3162371) (lf 99517413499043))) (node (node (lf 927837191354318982) (lf 26941055115281) (lf 6241820701) (lf 3252619)) (node (lf 119309428007061) (lf 106115691405487) (lf 557092) (lf 105564391079976)) (node (lf 53330676293661) (lf 876621) (lf 140203773452463) (lf 16107044943)) (node (lf 1035923583015338118) (lf 50583239802948) (lf 3211535) (lf 1035923583015338118))))) (node (node (node (node (lf 1335431) (lf 22542538801160) (lf 990910679573102740) (lf 3178773)) (node (lf 5435957257) (lf 35737416572945) (lf 121510733455517) (lf 10469212167)) (node (lf 7969822186296669536392) (lf 140200551866543) (lf 7382818854) (lf 117659019165736)) (node (lf 87046200935750735069642768) (lf 128657491869900) (lf 62129789829200) (lf 123159530176596))) (node (node (lf 1368199) (lf 102815948431523) (lf 122060220711062) (lf 3211559)) (node (lf 1812127763) (lf 106114751766673) (lf 105784551419033653416149022) (lf 14227767303)) (node (lf 414348759850450956) (lf 869299194036617376) (lf 16040960235) (lf 139649520484396)) (node (lf 123708011454617) (lf 15906611405) (lf 1040507) (lf 123708011454617))) (node (node (lf 110512261243017) (lf 95119232770189) (lf 1794139) (lf 3342663)) (node (lf 117110136316053) (lf 12349513876) (lf 53332690051105) (lf 102264782405656)) (node (lf 2080595991) (lf 56630687899719) (lf 893005) (lf 116560715481146)) (node (lf 1351717) (lf 62128917192781) (lf 69827176546398) (lf 1351717))) (node (node (lf 385055) (lf 12819226795) (lf 53332555816989) (lf 3244383)) (node (lf 117658348609670) (lf 67074169126954) (lf 1013431976714698912) (lf 10469629980)) (node (lf 18144022470681) (lf 43985364615176) (lf 69826438291503) (lf 116561655005256)) (node (lf 2751782947) (lf 8265082710607389065360) (lf 3252619) (lf 2751782947)))) (node (node (node (lf 4630585349) (lf 6789194545579406164104) (lf 1761367) (lf 3277079)) (node (lf 2951695242168969035784) (lf 91880723694654925561987088) (lf 121510330736797) (lf 11543085063)) (node (lf 10404368998033204142098) (lf 1581121) (lf 132506789404873) (lf 139649252048936)) (node (lf 123705863954589) (lf 7315529805) (lf 132507191877809) (lf 123159664394326))) (node (node (lf 22541666164741) (lf 129205167055019) (lf 123709622509769) (lf 3260715)) (node (lf 1220629) (lf 132504104607913) (lf 140202833862875) (lf 15033171975)) (node (lf 121506572230805) (lf 5167980613) (lf 1925291) (lf 1474639)) (node (lf 8265006124671624773776) (lf 1695823) (lf 8523833451) (lf 8265006124671624773776))) (node (node (lf 9887797121270329483268) (lf 1062944631225090188) (lf 6241869851) (lf 3260747)) (node (lf 1237015) (lf 409638) (lf 53332622934048) (lf 116558433779736)) (node (lf 10805829787) (lf 127008023060679) (lf 132507057627309) (lf 131953878499386)) (node (lf 24741763391493) (lf 62128917192721) (lf 69827176546398) (lf 24741763391493))) (node (node (lf 1187975) (lf 1450033) (lf 53332555767885) (lf 3342687)) (node (lf 18143619751945) (lf 549471593488007194) (lf 1892515) (lf 123155772080156)) (node (lf 53328528793625) (lf 128107668971721) (lf 140203907735787) (lf 131954818023496)) (node (lf 6912548903) (lf 6107619411) (lf 3326211) (lf 6912548903)))) (node (node (node (lf 4630814725) (lf 8560118009301034123400) (lf 51682885648406) (lf 3326235)) (node (lf 11879587985) (lf 106114751783085) (lf 69825498701915) (lf 12482723847)) (node (lf 120409073885339) (lf 4362469408) (lf 131957033582792) (lf 109962706092076)) (node (lf 88521223381137) (lf 7315628109) (lf 8892402629997261095088) (lf 126458870415456))) (node (node (lf 40133852274697) (lf 1417261) (lf 123709622493337) (lf 3309873)) (node (lf 15944596496389) (lf 483379) (lf 140202699612375) (lf 16107044871)) (node (lf 990879889489084564) (lf 4899512325) (lf 893035) (lf 15033860192)) (node (lf 3422855203) (lf 909391) (lf 8255283293) (lf 3422855203))) (node (node (lf 112160656195725) (lf 3288719399) (lf 4501428942933745877018) (lf 3244369)) (node (lf 2080579607) (lf 106115288703145) (lf 123710025212113) (lf 131951596797976)) (node (lf 10671579287) (lf 1646665) (lf 1957999) (lf 13893107776)) (node (lf 10773096719422698307588) (lf 123709085556937) (lf 17114579134) (lf 10773096719422698307588))) (node (node (lf 1433735) (lf 62125695688745) (lf 53332555702301) (lf 3285391)) (node (lf 17593863929864) (lf 12752216218) (lf 884804) (lf 94569274638376)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 140203907735727) (lf 14362001487)) (node (lf 127004935774371) (lf 51132995625029) (lf 3326217) (lf 127004935774371)))) (node (node (node (lf 319495) (lf 10994736874783114616866) (lf 999917878962077846) (lf 3326241)) (node (lf 1543675923) (lf 132504104607919) (lf 69825498701855) (lf 13422362631)) (node (lf 1286173) (lf 869299194036617376) (lf 7449976939) (lf 117659287601196)) (node (lf 123705863938193) (lf 14027432077) (lf 1007699) (lf 139653412798566))) (node (node (lf 79791760605864921497911300) (lf 486415151055323172) (lf 1008925627905638552) (lf 3195205)) (node (lf 10182728842672787832836) (lf 3959840787) (lf 9371954918371161129118) (lf 85772107743256)) (node (lf 1302559) (lf 117111747322053) (lf 7584194637) (lf 105565599039546)) (node (lf 11476967587) (lf 1958095) (lf 8188166236) (lf 11476967587))) (node (node (lf 253969) (lf 7449468967) (lf 122060556427418) (lf 3277139)) (node (lf 5838659603) (lf 105565532881064) (lf 123709622460577) (lf 12080873500)) (node (lf 14966579351) (lf 44535120437257) (lf 69826572574823) (lf 126456722931776)) (node (lf 99517413531813) (lf 132506252353737) (lf 3187075) (lf 99517413531813))) (node (node (lf 1187857) (lf 62125695672361) (lf 6241755165) (lf 3187075)) (node (lf 119309428072601) (lf 106115691405471) (lf 7248314404) (lf 109962437656616)) (node (lf 35736342700049) (lf 1486246157188972620) (lf 8855513644349823500462) (lf 16107823216)) (node (lf 1384489) (lf 50583239802900) (lf 3244303) (lf 1384489))))) (node (node (node (node (lf 1327238) (lf 26391030841352) (lf 120960776315028) (lf 3227925)) (node (lf 3288604689) (lf 62126769446953) (lf 123709890928845) (lf 10470088732)) (node (lf 7969822190145161576584) (lf 140200551866527) (lf 6912786470) (lf 123156577386536)) (node (lf 87046201075363972919820304) (lf 1679437) (lf 62129789829168) (lf 126458065109076))) (node (node (lf 1630343) (lf 129204227498147) (lf 123709622509781) (lf 3227943)) (node (lf 3422740499) (lf 132504104607917) (lf 105785658228184424664121374) (lf 14228185172)) (node (lf 88521223397517) (lf 106115221553312) (lf 15906726059) (lf 12483723322)) (node (lf 123708011454609) (lf 14832738445) (lf 1007723) (lf 123708011454609))) (node (node (lf 900812294115631238) (lf 792728653582860428) (lf 6376104027) (lf 3162443)) (node (lf 117110136348821) (lf 101167217803412) (lf 53332689952801) (lf 105563317338136)) (node (lf 6375596059) (lf 12027664488512367419398) (lf 892973) (lf 117660227125306)) (node (lf 24741763391523) (lf 53331750395921) (lf 8523825262) (lf 24741763391523))) (node (node (lf 647199) (lf 16040452267) (lf 6241869909) (lf 3277151)) (node (lf 1253401) (lf 67074169126938) (lf 1013431976446263456) (lf 13892812828)) (node (lf 35736342749213) (lf 128107132035271) (lf 110620845065368920025317422) (lf 117661166649416)) (node (lf 56627600613411) (lf 5839167571) (lf 3260675) (lf 56627600613411)))) (node (node (node (lf 1409392645) (lf 8560118009301034123428) (lf 52232641470535) (lf 3195163)) (node (lf 10805715085) (lf 91882494582086001678942224) (lf 1008927827197329612) (lf 11543830572)) (node (lf 10404369013426501156891) (lf 532528) (lf 132506789404841) (lf 12081004588)) (node (lf 106113677910169) (lf 5436448781) (lf 132506789224625) (lf 126458199326806))) (node (node (lf 40133852209157) (lf 129205167022243) (lf 123709622509721) (lf 3309867)) (node (lf 15944596496403) (lf 132503030800529) (lf 140202833862871) (lf 15033491552)) (node (lf 121506572230797) (lf 42336097181701) (lf 1941613) (lf 1695924)) (node (lf 8265006124671624741008) (lf 663631) (lf 8523833435) (lf 8265006124671624741008))) (node (node (lf 95118293082253) (lf 1062946280693858444) (lf 6376087635) (lf 3293515)) (node (lf 17044108140563) (lf 409622) (lf 53332622835744) (lf 117657945423896)) (node (lf 10805829783) (lf 963883583378350214) (lf 131957302050988) (lf 139650460008506)) (node (lf 3020234789) (lf 101553310987325458780586000) (lf 140203773386943) (lf 3020234789))) (node (node (lf 1302673) (lf 26941189365801) (lf 6510321749) (lf 3211631)) (node (lf 17593863946260) (lf 105015911211163) (lf 1925283) (lf 126454307012636)) (node (lf 53330676293663) (lf 8560262142083443769540) (lf 132507192090799) (lf 139651399532616)) (node (lf 6912532515) (lf 5839151123) (lf 3350935) (lf 6912532515)))) (node (node (node (lf 1105927) (lf 8560118009301034107016) (lf 47834259308566) (lf 3178785)) (node (lf 14027071633) (lf 132503030849709) (lf 53332690034719) (lf 12483354682)) (node (lf 102265185861787) (lf 106115691389105) (lf 131957033582760) (lf 11543371820)) (node (lf 106113677893785) (lf 14027432133) (lf 1085498367919390896) (lf 131956428636256))) (node (node (lf 40134926016521) (lf 59926672416811) (lf 119311307448473) (lf 3326257)) (node (lf 46731190542357) (lf 417827) (lf 140202699612319) (lf 16107233392)) (node (lf 990879889489084556) (lf 5704884293) (lf 7315742765) (lf 15436513382)) (node (lf 2886000675) (lf 1712335) (lf 8188166236) (lf 2886000675))) (node (node (lf 112161729937549) (lf 7449485359) (lf 14967087323) (lf 3293521)) (node (lf 47830836387863) (lf 106115288703129) (lf 123710025212065) (lf 139648178307096)) (node (lf 12819095707) (lf 44535120453701) (lf 62129856929895) (lf 116561118134336)) (node (lf 95119098552483) (lf 132506252353741) (lf 140203706269886) (lf 95119098552483))) (node (node (lf 1433759) (lf 62126769446959) (lf 6510321693) (lf 3309935)) (node (lf 88520954929301) (lf 104466155389082) (lf 884772) (lf 12080971816)) (node (lf 35736342732817) (lf 8560262142083443753096) (lf 140203773485287) (lf 15033172047)) (node (lf 127005338427555) (lf 46734814781461) (lf 3178765) (lf 127005338427555)))) (node (node (node (lf 581639) (lf 10994736881380318601250) (lf 122060287959190) (lf 3227941)) (node (lf 1812111379) (lf 106114751766697) (lf 69825364451415) (lf 13422878792)) (node (lf 51129505521691) (lf 106115624272048) (lf 7315742763) (lf 123156845821996)) (node (lf 123708011454621) (lf 14832738501) (lf 1007667) (lf 139654083887216))) (node (node (lf 92919001391241) (lf 3984712917445207425036) (lf 977398781112287384) (lf 3227973)) (node (lf 10182981046450943836164) (lf 101716973625493) (lf 9371950412022486253726) (lf 92369177608216)) (node (lf 2214846491) (lf 13691846853) (lf 7584194605) (lf 109963645616186)) (node (lf 1351843) (lf 1712209) (lf 884828) (lf 1351843))) (node (node (lf 385041) (lf 12819243183) (lf 1810525) (lf 3244381)) (node (lf 5838725143) (lf 101716906541208) (lf 1013431976714764496) (lf 102265050841116)) (node (lf 14966841503) (lf 43985364631620) (lf 62129856897071) (lf 131954281152576)) (node (lf 94569275629730) (lf 123709085524113) (lf 3195139) (lf 94569275629730))) (node (node (lf 2214731789) (lf 35737416605713) (lf 105180088500219139439820828) (lf 3219847)) (node (lf 6789122479188201341064) (lf 140200686117051) (lf 1892455) (lf 11274936360)) (node (lf 53328528744465) (lf 1794253) (lf 9372022478413690945710) (lf 17046683727)) (node (lf 22542605918217) (lf 46734747664404) (lf 3260687) (lf 22542605918217))))))
set_option maxRecDepth 524288 in
private def p2287748 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11a131c3b707c9039601180e481c7008c07141c184c607022bec3bd0af907e601281f8897b0eec25e44bf877612fa25dc3bb097515fe1de857e80930084024488984ce23da096c12d111121d61dd88748fdf008c3f7497591ae16ea4b9c3e712e3036420a45ff8bfe01aa4b7c46f0b7525b606c82d092d715044a945df8bbe000a4b4c33106c1259e2c2858b0ab20a243fd4227844e09224b2c5550a0920ae23785bc812b02544154963895e25861ee842d09bd163625984e50b1a175a14bc2a9052e01ea4afc69b037e001a308c46f1061178e08680030bc61842324c37d0ace192433f866e92bb23fc3924231870208c24adc49108350e9e1d283a7049523ee3a188fa92b3011408449578b56221a4aac56d0ba5254e2d285bc92a314942e9494f85620f8c2cb494d85be0c9a4a5c2470a5e25260e284f6928f0bfc17949458946127c3fd49438a5e234a4a0c3f707f524fe2b88592927b15542c246178c2e01aa49dc6ab0922107230bc5f90cfa185a49cc2ff10b524de038806f061524d61fe859d125d24ce2bb85d2926307841664423869a108a497c53b0b6d17fe33a85fe88231044283492d83c21554285492b88b20bd2494c04f0265249e2a68596924b0bfc19147e98fd21b7a491c50d0ae21662490c1630645247e26b81a70fae21242ba85d6923b14ec2df43f787ee13ea48dc45f11fd24663598006922f0cc4482405980b2242248ac5990b360e942928384922715542e3491188ae106a487c39f07320dba486c025004e142a485c2ff05ea0c8c088887e85330aac14c4909807e026a483c3bd076e1662482c5bb0b3a0fea481c3e7082d24061e4858a91ff16942dd48fd8046009c21248fb8d2e01ea47cc0cd0922107a47bc52b046123d60eb8225048d23ce1f68493082523c62d285c88bb719f42ed80028c7f19ec31f48ef84aa0b32476c0d901e123ae022821491d3034407845f38cf617ca473c5ab11cb11dc2dd48e385aa0b02328c65106f92386292859891bf10a420348dd87960d8a46dc0ad01e9236623783fc91af16741fe48d581aa03443e148d3866213d2468c03907920d92467c4910849233606c82ce85e3044417848cb868a141a3d9c2a5052a01ea146c28d0f6601aa464c17509a1231e06386f28bf717ec03548c5868a140a461c2790629230606382c4917f056408d48bd82f60c522f0c0f501de00cc2f048bb87ce0ff245cc3c909a1192e325837c916f05cc18848b587ce0fea459c4c501dd13f619884fc916311c445448af8a7e13da456c287062922ae198882291530cc420048a782ea229601c80f49147014409d48a18a26166a330c1cd0411193633085e986fa17a4326489f819a20e244ec051049d178615a80d101aa000c2ef85e10bf601ac44dc1e9059922660f68506912f00e4078489587920d8a449c1ed059922462a187ba8fb70c7c19383030fb5223e00d801d05a122360f68202911707b4102488988b20462443c53b0b7122160b1831091070a6c03d488189da001a43fc2b1053a01ea323c3010ba517762ee864706f921f61e6858a90f716942dc48798aba1eaa43bc51d09e921d60ac845b097921ce1f3841490e30d84042835e90df16c4172486d8b3e1722435c5750536166242bc43910ad21a611282f290cf167c2dd4865869a1092431c53b09f92186324837c90bf0b64162485d860a0c1c03d485b895e175242cc22505f1215e0cc8100905b0bec4164855893217223f0c7e105e521060a682f505f205444204853852601ea428c0c10589213e18282f2909b151c2df484b88de1002424c301060601ea423c46f09a121161128248908713bc1c2484184ca01ea41fc1db059120f60ed82c2842f07741518216907715c42e94839869a108241bc5a5106b151c2dc483388f620c62d585ba905f077416143a9848e09241d48054905b0bf403d482b84be054403d4299853201ea414c1d90585209e17f82f4904b0bfc2ea482387ce0ffa307c67f0c1d208635b8006903f1a6c3d6481d88be101a40dc29f03ba0b54106481990320a7c151875e90331c4c1568722902f1a4c00348158016003427d48138d1e001a408c471080118a633f8628901f0b6416d8728901b1a9c3b9807a90171a6c00348098d2e001a316c6130cea18b2403c2d705b21bea402c4af0ba1200e15685989003056408c47ff873e0cfa3fec55f0aae1fee035837d0bf619fc32447f9865210223fbc489080d1fd606282c48fe711c40bd84cc8fe3042c17347ef82aa038a3f6c11508b91fae0b983148fd3122c24183848fcf11ec2dd4059874e01623f2c11105e91f8e06382c88fc3089400347df88be16fa3eec04f049d180e32285ef80d617bc30141fb88ee13320e0c1c103f51f6e0cd807a8fb30a9c19147d78326069c03d47d5815a0b123e9c54709ed1f46127824b037a08ca3e7c481090e0e123e6c18106211f2e1f184e48f9305ec18847c785aa0c7a3e2c1cf09ed1f0e001806b0bbe19fc2fd45e58006178e2f285e2861301bc03883088f8302b416447bf80060df42f1867b0c951ef616c82c68f7716ac2dc45ed800617bc2f647b981be0b3a3dbc0870f6b01ac14787b38bf219f431847b1833a063403d47af8aea174a3d6c1d9000d1eae0f685048f53036420b47a783e2157c28247a581be126c3d1c4150b420b3a3d0c281061d) (ReplayFast.packedGroup 6 0x27ac2d585b90b761a943b8806b0c5e0e542d585350a8e1fec224844d13f60182033c013002213ea030c21d05d1016e50787bb0a7620cc03085ab0f76016c2dd406384ba095c101405b815a151429a85ab08de119c02d86e5026a042c516405b817202c4186863d0c9618644ea85e500b6018c0c38a0a80c31eec2a285350a8e16ac03083fd080229bc1f4833105760ec41da806700d2291c2e2850314e90aee1fe83e914de272c32582bb14522902030c7bb0a8e151429a85ab08de119c4cd80610759266e53189cb0c96266c1d685e5006623a24cdc001039213ec1fa89fc827f04fc173461d84ae19221d6ca6313960c341d685c50c390eb65148a7714821c5c1d686a10eee1dec372877f0fb20c04424899b0f9529de15a8069147129d652087170eee1dec3bf87630ef20a9c1ee892294e71f2c424455b84ea156a507c5ab141e16ea538c56d0ba129be019840101ea13cc0438208857729bc05880b90bca086e15d81c9043529be1fe840114c616841f584f30bca086e0f1821b0375283e2d58a0e94db1a143fd4a6b941213ea507ca0f07ea13ec0e28a6985c20b0a4e9c9d30ff5299e4f687fa942f285c2f64a6582d6033a531c33903a213ea530c46f11fd297e15a82ec94bb0ad44494a5b8a6a16e252cc6350521295e1f483fa8c3b18f433186510c3a279c0c380ef01ea172401684a507ce034c4fe4a558d721fea529c6b50ff5294635687fa949f05b406a80f2949b00e41b049f584ea27d2326c64d08fd292e23c8a498a8216da523c3af0766132a522c3af076a1612521c949059129064e587fa8e2f1c5c34687fa947f155c2814a3d94761794330c02d0cc11636191858d10fd28ee0e381e5040528e61668993059d28de3218a35868e141a4e3c039138d266e25984ad00f6013c4cd4a33805a07441044a3182ca03540774a2f841206cc1034a2d856a0b9a515c30d05c1156e2ad8586945303542b540cf8162033c0774a2781620ffa512c4910b911dce3b9838494470f5c2724a21806605c407a4a1f87ba139250ec0330411286e13683229433072427b4a17836220224dec58b137a0f342fd4a15850e0c3a509c2030016081a508c5df0bca17ec2ad864a941f0ad42d14a0d80720812505c01b003203ca503ca070e4928260e282c8940f20fc33d4a05892e1332501c3d109a128061d783b50b1127fe1c58389080127e60c089f893fb19442f689fb8576168a4fcc3af0766133a4fbc393080127d60f4820693e700b400a820893e30f1423684ca93df0ff41c883fe93c3278425249ed82d60c424f5c273061d27a633184a493cf16c44ed89dd01dd279614289e382fa0c4a4f0c3e9088e0ff24efc2bd13a1275e22989d693bb16c40a485c893b7050c2e449d98c2e061a4ebc0a50bc517161da83b30b89275615d81c907ee168a4dec58b0b0e0f144de49d38ac2171a4e8c3eb0b451c0638083848a7b14f432549cf86620ffa2fbc53109ed11861f4846107f917762ee85f6939b1d541c249cb8036006407849c987a21774329472f8e5e0e124e3c33106c927160c081730dd9270e2d88854938309842be49bf88c211b432849bd8ab218f22aec55d0b8d26ee2f58643069126e625c85d4936f0cc427d49b5892a12743fd49b3806605fc07a49b1807208224d7c0f501de00cc42049ad805a08124d5c3eb01a202aa4d4c3eb07f9269e4b987468c5b0434316821c934b01ac33b8566934720f441049a1907a1a9a04fc09f01a203ba1e1c3c306c9267e1e287fa933b000c317821c9337046c09b4999838a0b0a3e0c1c50f81265e13c830e932b0ad42b589930599225601c8894932707a40f2884093230ccc200498f83ca071c10246038762180c1a5498d839e22ba4c5c2810b15262629784f6930f06c433a489b856a226a4c2c6ff0f8503960aa80e4930709dc29987fa930316944788311061e16ec0a18447094a021c336c5ef0cd919a633487c292ff01041f0809a92fb0e8c205497b874a0e8420542f1852a0a941784979892a12642f485fd0b4525de29d870a85e320b4178807a922b16fc2dc846b08fa169c3254907844a1a1a31cc223044a18e403d48f78bca151432548618496152c1c2407980e601e2353c6af000d1a8e34180068d0f1a9c003467f8d56001a33ec687000d19ee35d80068ceb1a2c00346738d3e001a335c6a3070919a635080068cbb005c00343b9804e001a0e0c02503810d4e1dc8352869f0ee41a7435187720d4231cc6a3000d0d2e1d8834a86930ec41a4434787620d1a31bc6390c6d188e31c86228c3b18e430e46158c7218522fac6390be90df6335837c80d719ac03540038cd6000a32bc66b0cad196e33586688bcf19d42f3464f8cea19ca1f8c67b07e1189e33d86268c3f19ec30f46078cf6181a321c67b0c8518f633f88608bbf19fc2ef46018cfe18f22fcc67d0bf10fc632d83f08bfb19741f8437d8c9e0df2035c60100d517e62fc806a8bd717f403540038bd6000a2f3c5e70005235648389149083006c46a4649876a192203cc07910811fa63a187e88ad70ad416741f3803a07ca2b4c3b50ad10f461d783d08acf0ed42b344a9876a15aa253c3b3095112961d984a487cb0ecc253403d803200f201dc01900750d2e00f834a8693007c1a44347803e0d1a1e7c3af079d0f4e1d783d281c3006c07040478042)) (q (ReplayFast.packedGroup 6 0x2d5e19e848d08052d561da85fb00d6177c33b8a13050e15a209cc1350272023c02b49a9822a21621d6c0b113510bee17d82f6873716641cd8592825704ac1d64b538ada175a5a8c2d705892d3e01980f2969b01ac33b4b4785f62d1a5a5c32706420ac44244b4988be16ea5a3c22d05e52d1608a82f495a7149c1794aab818e102a323c54508e616fa30bc5a514b621ec2dd854508c61fea0fcc50b09da191c0fc41858c2e061254dc86d112529163e084fa8aa700cc570454f8a9e0e042a94979876625e2500c49915350a2e1458aaa93a717144e94967948a259a3feca010ff928461da8a10954f0064569499f876a2a9a1d7c3af133d2ad61d98ab48f8700743e1494587662512334c65d0cd126d61d989b494ff0ecc53f4a558efe2952529c77b14a529b63728a6c930b1a244c24603803e180a03cc06f00f12d0e0638686968303043514b3f8e320e123a1c74307090d4e013835286a3009c1a8412f821604bc176821904952b4e019802d15a52cf611482f8951b03645464b3b83b619ea59cc59d0b712cde3c08384966b20a433d4a7f8932125453f4b338046009c210434f804e0d3a598c1d912312cbe1e584ce965b296c55c4b2b87960d92594c32d066a1efa593c49910aa16742094b25864e0c7c1808aec8fff1ffc2044b2388ee16fa590c1c5058d2c7e2b285c6963b16942ae4b1b815a0b1a58cc81f05852c5e41486a6962b22242ec4b1385862c460ec8812961f076433d4b0d83b22082585c1d90d4d18de31b865096130c043d74b078a7613da582c47b11752c0e2d288e48dcf1b9c1c24b018a220d3428543b9800e19fc1dc80230849089e2a5822695bb2b741684aff91ae16da52dc5a714b51196232849509992bf61e484ca95f72a742014aad955a13ea574c33108f6241255fc46b157d248e574883b10fe248a3fcc7f909f52be62ed863b8c760cea57bc53b10f5191e2bd864695eb07841084af384ae09542824af18ae22012576c19b15d92bbe15682d5041d2bb60c5807a9247248c1f0884895d7047c0774ae98ae217440af85d295cf169c29c85b895cb17a433384a693070a2c2a0898295c7198c1f24ae182fe03ca3e1c1e903ca1f0a56fc45f15592b760ff80f095b707941684ad987ce1ea256bc53b09e92b5623784cc95a729cc2fd4ad18b42105a567c53503921efa566c0b10172177a3fbc0c70fed2b2e53982d095930e243fd4ac788c616fa562c53b158711bc2df4ac188c62afe2d485ba957b11cc55dc5410b7d2ae62dd85b9072a118c3254ab783da222c1ac8506952f0a1454b4ab58936124c3fd4ab3868a105a558c53b0b152abe2a185be955b0ca42054aa98a662aa2555c27713061fec554c5a70b712a9e2b085590ff508ce123852704652a960ba81fa954702b42034aa18a42168a54fc0c5058d2a7619484f481c7108420d815d01c52a6e18985cb10aa05bc0c185610ab216bc3fd89bd133e0e542654a99818a101a54ac5ad152914f61f384128a6314c429e4a9783060c5254ac5af0ff5267e1e6899e8aff036446685a1082909862cd859104c215fa549c3c90b112a461558326951f1e9c4204a8d82ea03ba545c34511312a2629485d28fff1ffc2034a87886e1022542c16f06212a0e2ef8641068d220e157888295030ca41b84a7f868e29f6321864a829f053c0714a7b867e100a53cc02d016a03d253bc59f0b8d14de29b87c494eb0fb41f787be94e70adc15c85de94df0cec30085f0924f036416943db85520f6c4934a65818a0b22528c5790ba528b60f68206942f076c3434a0f854e0c9a4fec5470f8926ae0ed86a6934f0b94173851f021a185432847eb850e1faa423c3cd02fe211a3fec58b0b0e0f341e287fc9337076c405494d83b62082404c47b11fd16363bb8a5080d31e643b7879307ba10b4274405b80b61c9c02d86c50b1a01a23eec0b70c3311ec4ba458d8e8a18643a086950b1a16742d385a90b6a24141fe8545002620222c6c7450b7611bc3a488870e9a16343a785c90922287c272873f077e271a34bc2a50fb918663a085b910f616fc2cf85a70b521d3c23784790e920df42c686190cee1d3427283bf0b0a162c13a8893095101a602d86950e8a1b1434b859d00d216d41fe890500261d042d485a70726202632880b1142d01a602d86970b52169c3a2873d0e8216fc23d84790ca201a44cb87108d2f016c2dc86970d97151c388469780b61d142dd847b08f2119c2dc87410a6a01a4328458d8e861a5c30c8a730b19186624884af134d0aee027813a821f0ae42d140698c2a016c39e86c50e8a1a5440481db059202b403481b114c617b2034c2b914ca043c4d5405b80b61b0c02d806912ae1ce417482bb0e1d0ba62d5883485770a9c4a6413f86420c9c152884880d31cc42d585bb0b721a44396872908ce11e44f289eb13da14d43fd405b80b61b2c36685ab106616ec2dc846708f20ad415d86510c2a0b9c16780a5028a0432030c13f0621016e02d80610b5616ec15a8069015a16ac173810b024204d437440698f760ba42d585bb056a0c343b885ab072a0aec0348a210c9a11341734069913628a43b886a500d21fec23589d885d326cc3dd85ab056a28a444d82e90b750eb615f824e85d31dc4352839508c61fec15dc5ab0a3e0b92034c2b50ee203d40168a3880c3016c3ab89ed13ca) (q (ReplayFast.packedGroup 6 0xadc15c81490aca0384305860d17ce177a07cc2dd01f213fc5d987530df61d5c4cd843b0eb20d5429e83490c82190c33889f097bf021c5ef49f18932215443685cb0b5a16bc166863d03d227c42b3499b81f610c43a8875717e61c4c4cd82c8976703e427f8bb30e062fac2068a7d06aa10ea5f5cbb30e0a10c437e82dd01f62faa5d9cbb3081a10ec5fd80f897fb0b3416780dd0f85252e4a583fc97f713fc1aa8a7d0ee21a9424c85c90b3e167450082cd0826172c3c481e106861554286850a94fb14f442a83b1069216b42d78a7d0c8211b431e4bb381f22ecc16e4bf9850e26925fbc83f0cfd26962e4886d0b9616b444783b513492ece07d80e7176610ec3c1835505921aa43ba81c517ea09e438e81db0cfd2fd61898203041205bc0c181e90bd617cc531803a976703ec2188bb297e7073c4db4bb385922fcc50b8bb297e70b245d981db0ce607144db4bcd86621c524a5ca4710da133416682cf02de060c4a540f981f2103424c843b06aa2f3435887790e121d743c385c914fa2fc6500859f0b5a16bc23685cb059a2fb60f48648979b03e443a84990e0617242cf82cd0a7a14042e5487589322a6a07cc0f901fa03ec5f6878f0f0e10c41a8876b06622f341fd845f10ea04d25f6cbed17de1d44218875897df039c5f7843117d21c125f7cbe90df92fb616e80fb17da1eb43ab4bed85ba039c5f48beb8f5a1c0a5f4c1ed1126238c3d582b910da006c1da8565093a0384305860d14e62f9e2ff828514251eb61988a6a820b04140228be2820b031408282c700461eb240ec81d11fd2f96010810497c703143ff4be18e42025604a891897bf022c2674bdd877e13425edc66f0ad12f661f7809d082d2f5e188830f010e09c40c24bd5868a0d825e9c03f032a03fa5e6c59d1799170e2e1850497a316c42e44bcf898a0c425e6c8cf0b912f2e1878311050a06125e4c25f0cfd2f1e1a286e296f30ec41898b79178a09cc1a28648978b0c4c5bc84cf050a2722020c021008128061438a0090eb21d4212445988b2055c0994bc3957e2b9c461865102ce05dc2f74bc1862205ec53086e8977f1f2433e4bbd8b56168a597c179165d2eee5db874897731c7c5dbc0cb0d4d14f624c853c93770ec44dd4bb58036007c48186a894fb126442a8b27116a132c2d685af06920e2453e494181961a1a302c331128222a22edc0bd13aa176c3024bb389da077a5d8c71d019619fa5d7c4eb07092eb625a85d8975706840c7807a97530efc1b24ba7896a174204cc5910132164a020c04100f52e9628e861c97471d74276880a96f72dec3ca4ba1896a0e125cfc39106bd2e7619e838496af10a45ab4b9b914a1dba5ccc42d09cd2e5e0e28204972b0f442654b938ada0e120fcc34d0ae214340fc4b9195e20d425c7c4af08490ef625783bc971b1cf45c2cb850e252e2e2688447094d2e260658674876f19ec065c3b7019502561db809485330edc14c4b25876e2c925a5c3b716951f3e1db87ce84bf0edc12f4aed876e2bb2491c3b7124504fe1db813e91070edc44147b3876e1eca178c3b705e10e161db838490bb0edc42e4849876e212248fc3b7123d242e1db890a852f0edc14b487f876e21fa3ebc3b70fad1f6e1db87da905b0edc416407b876e01ea3d8c3b70f612e1e1db80cb000d2e161db80cb10152e0e5bb834a84ef09dc1874459826604ec22c811a97030edc37980cb0cf52dfe276868696fb120c3f6437386520dca5bdc4ed0d4d2de6266838b099d2dde2f686448c4301143ff43bb8a7620aa1dbc3bb076d000e001862103a92c8659084f696eb0d1420943b7910e0eda5b9c54116e311f42df4b6f8f860b425b6c5430b712dae16b87f496bf047408c477d81820b0238cc4470b750ef6213841a876f1c645af877d076e0ef42cb826d061d2da60c185ee96b711bc48b48e383da0b4a3aac1dd11c51c663aa8b5f0efa0edc1de8597054e1c642a38b5a96cf10ac20d4b5f8a5e2d6e2dc83bb8b4a0eea58ec27f0ff526a6297887a90c318f4138827f0bf5216615c80d105a1214e15a82cc90870b54414478183860be21ddc3bd077617443c040cb89da0256002822516b602541788858812b210c002822516b621a443080950196075c429824d02222c72065c00510d22d6c42180cb10c2025411281bf049a0e9409d8b670ded21861128b5e81972184065886890c326a4421822516b6092c123854d03b61ce2065c9a9108600141128b5b012a032c430824d074a153409d8b5d81821ce2430c9a903b6218439c40cb800a02544d4884304be08945ad8b5d049a076c06587390266044414b4b5d84da15343af879b0daa07b45ae49a983fa26a40ed82c916cf0b0c06082e096cb12444b949a9942a1ca2421c9a910852d7618982d301d6081a5aac1d10672218a58ec3a5026d23e647c85c8929702743e1425f89da097c4344853800a23d4150885290b3252c125425f96b608945af8b55000a08945ac81b104da097c178885902ae218403d807d16392d565ad800511ea0a8412f8b5d10b12c7639c8b1d061e1bea58ec6910e521cdc58e831311261eac3d381ed0572155c169814116a9218611282f305f2055c5ad800513520a5c4304b638e0e0a1c3cb4b618b4a21525afc1bf048d2d6e4d48b5a96bb055c03d4b5b80a2210a430c24b0a9a21825acc1db0fc5) (ReplayFast.packedGroup 6 0x268401886d10d5a1ddc2d285c713da23fc2dc830f0622119c4c1808704ae1ed24d0c997061a17040188a6103fa1cd438f82e113412c662a58384962f070c12440c987e60322589c1db0ce92bf64178b12933702e44cd4ac981961a8a54ac1690db929f65ee859694d714fc4a44a0783d22a9a4f8c9f10db128065398a3893ff147432449bf85c20b1232cc5ef136a19645ca45f58a82267a1aec40109a203d404289ff06ba0f4401e85f50cb126965738b1c933700b407a498b8c7e0cea4adc3e907d604324a5cbb70dd923e6434867c8b5f16bc24a85c890c32a1443048ad96760b0a422c28510892186430830e876f0edc39248a9950a2b9c58e830e908b09cc52a403180621cec422887585b22cd2422c0310e1a00c43b08799108a1f24379484580621d8439d80c1132e281a305c9030c820d22108c1d703ea0842018c60b00621cd416c8b168c1700c442288750c161ca244fc42b0ffd041616c810490eb031442f484594c2182c3ab48118a7e0f244c5480f836607ca29ec2b90b420adc1fe83fb067214f2189c1830626022c268461d85b21836414868685bb203c58c8728847713d411d830e81bf0ed41d985ca806300c406f875b05ba1cd4383899701ce1ddc356870701c2169450a85c70c1a2afc2dc830f11fe296c1ca861c8c1b23c4248871f01ce1ddc35680e10f2a1bb4306878d09462ecc5dd460d818a204216ec0df0f0a1d6c383803105ba1e343bb87850e6a202437680c111e2128c35680e70c1a07a45e542dd91e2124407387770d5a03843ca82dd0ed20cc420d841f0686033427d836103fe0b4a208c83f0d4d038620880e081bf037c30580310e5220760628409065229aa408c2dd0ffd1e961d18056898f0bcc26382f8878f0ebc2b386490cf20f1c2f747638dee031440e460b8b4a16b647f8bcf0b91131e0ab811888eb076c33e446d8e4605e6065882082d3032c40b40df8062037c37d846d0eae047434c875302d2124424c875908461d7416e84c682d311c42e4886d099a132c2ce85ad0b5e0b340bc816907f607a4564446d81be1bec01887570d32039c478849109321d64211875d05ba22a43a843c384aa095c12fca77059903e60ed884481bf1f245e0825f1712097c07c80c101be1a943b88783093221542e585ad0b5e0b2443a81c5140213dc27d80630726192206fc25f01f2030407380df059212641d9801b038a26dc5fa827917ee1c7206fc01b0b922a6c43685cb0b3a16b42d782cd076a07a4531894b137e11b406f425f84be0f0a211c1ed11c6033420e83430a0d097e12f86a50ee223c44cb849d0e362ddc4a08744865f16c447c856a84bf03e4018825f08e90b761a682dd0845097e1aa801b01ce10345f480c10592071412f83b3065e182a16ec0cd05b9182e0e28bf504f21c842c6c83f1231097e1aa801b081a2fa443685cb059a0ed40f4825f17ea05bc0c18bf888eb006c23a87630182039c16481c517ea09e438a883f0ce511d606087ac81f31bdc39880f90036039c23a872b0e661cb4338849910aa21d45f8447581ce0d5453e860b17d21e3a07cc0f90787298438140f981f2039c2068be90062266c39b832f869a227c16ec2cf12b621b207cc0e7081a2fa45bf878681bf19245b488ac806303e4408842b086e0b74383875b0dda1e343b4841116f200c424f85a510f6171c47f830f072a1474143861c806310443bb87a30b9221b42e580df0b5a16bc1668bfd04ba26942c68031065e0f0a16ec811085610dc07c82dd0ea61a6437d86e10eb21d4424c8b2f0f46215443685cb15fa037c166825d08ea2a5216ec811085610dc07c87c90db21a1437286eb0dc612645458a010f4a2c9c42a886d0b9616b42d782dd05992f1641e80069023204407c86ed10121e125bcc28502ee0c4a408c0f916f21bec3ab86e108e21d4c26384310eb212641f388b5099a21b41fe801302f205a45fe44c78eae1b84238875110222bf426383310c0a0fec1b285a103fe0b3257ec5c9153621b42e584cb15fa16b42d782cd07822fb2408c7570ea220442388753099a134424e83cb066222c41fd80b31789204605d833310212f162d087c305992da60b78b6896f303e45e0425f915a17242d685af1789006e00d801d05a503e6073811d01f210ac5bc87770d5a1c1c3ad878d11e2265c251871f04be1d245d9c89b1795097e12f86a696f303e42158b7916c21d625bcc0f908562de45c4cb610e092de65b0842b0eea1aa44cb871d16f22f243a34b798b4a172424e8b7791362a5c30b42dd83d226940c18b7881f303e416e88510e6927c65c486f485bb03e442886f701f2214439482dd13e21cc42188a7c96c72ddc1a44a7d86aa13fc53e873293e31cc408e80e713371a4439588a988de19c6198860511520fec0e481d107d614f62f3860901790b7616e8355086214f430588750f0d182e43a8a7c8a7b2fbc3c742dd887610340738be90e6d03e607380fb01f21e1416e853d08621e3430587070eb61ab42d2860d0b8e15541f386710686240c16585a28ce310443ca86ad0a160784306c2c9038a0b3443682cd0406167c27b84fb050a09cc2e3851d066e2512305c7070eb610443ca86ad0eee04742868b630f2e0c4c2d2853b0b8e276c2c5856101120612208c1ed15361044471453d8ed21eb43c240e183da224c54d88e30f56)))) (q (q (ReplayFast.packedGroup 6 0x1cb44c2873882af130406f815707b21cca0abc6dd081a12bc18881630f62055c2578b7d17262012336c45f10cd11b64fe846c8c5b0adc3df43d986220c3c31b816b02fa0f620abc28102ad13c624887cb0906288a13bc27701be0c44187863702d605f40c083d9881a2ed406c8ad112e60b4c1d883e504aa19b213bc27705030ad42d58a29059e0b3417382e5061e18dc2dc80d104aa06dc28f82370c5909de0ab867f04ee14bc14089e313f21f34357885d06220c3c31b85bf0b7201f40b584790b3e169c47787fa850314bc188830f0c6e16fc2dc816302d605f422f84790b3e169c16782cd01d209545368981148212bc35085d109ca2df442e852507b20e120abc30d0e8e1a543a087cd0e920c44187816302d626143a688050502216c1348157061223ea140c4af0ba21b7c2b687b10fd211743a1427780360c44187816b04da09dc37586e5138a18dc61186db0502260c378428181f212bc2e88af10ada13c213bc30f062206040b5801b04ee27e46118bb884ef0c3c188816b003609dc3ba8c23176109de31b830f04da0c440be816b02c612bc2e88b7d14460a04236886d04ee2aa414386ff0e2e077444e8c2d04910a0631b828118562b9c1388a52944717442b683850f63122c51146a98f621f2c2418c35172519fe33f86eb0622216c4e2467f85ea2d1408582f30d5221a433f8311030230a24c2c86d0c6e0a2a354c31103022614188816b187e1aa43ba8c23061d30fe42d85d50ba6278c4fc84910a560e141c3845513420c3a4b8c49112e116ce2d985a2981f0b2460782c4987b02b407742678a56099c2be4c3b8a5e286261cc3e907f930de0e289b0985b14ac1c249e38d5a0604505416982d21c9a4c0c77518591bfe4c086ff13c530d63d8848b0f95278e31b8aa910da1fec14589e29797220c5e54c33816e2c124fcc9f90eed30c617a8c2f8baa200622d880091f323e436d4c2d8d521fea615c479184930a642d86a69113174c17981c31111309e2a38ac2984b15242df4c238c6e308c48285bf07262682611c479134130860e28b06983f18dc52d8b1d0ff511562d4846708a9307631b886703761efa60cc5450b7d2e2631b85bb0b7e24142d383930bd12c7623c8abb866e24124c2c71f10b61c724c1c28b10db11e455d46378b522c72147c5b50b45037e1888163061e021c43680df17120fcc07385a511fe21ec2e3845f08ce11e412b851d00b620dc31b828e90db21b4188816b02e60c3c06f88ff08ce11e454a8691134121b6188816b02e6058c187808704da037c4c18b890b4a23fc43d85c708be119c23c852f04ae14745208a6d015a02c405c83f9026a04444368c190e2e09e44c24c1981f219d432e89e890db20dc0fe826d0f6a1c5c589801710da09225f0c8b70de12f2e021809a89df2cfc2778812959f2c4c16449e994ae13ec56784f490db088c5f086388ee32f2c3668c1d179627a460c86a50ee213044364c1997961b3460c8c1d8e621874381421785b2144c10b4c1997961a943b88c1898370e2427a4c1996f216942dc8a5b062227ac55f854502ce1fea3bdc2d90ef5305e39c82d918272c341614bcb93d2202426085a50036037c47885c718260c3a52bc46714ad21b64f5831110da2f2a60ac5130b31304e12b818493d31704186803113061b3210bc045042d17162e2863d13d21722608c2cd059e07c40f78840981f07741704c0d8a020b4a605c4f300c53026242845c980f12642bf4c05837e2462601c86711993006205897b067d2ffe15a88cc97f710943f7845c974b21ec47f8395088e2e925fcc4270fed2fde2318bf58a9214e43284bf1934a102a1e9c5f90ca60f4a568c0d915a223325f7c44707da104a5f6c33506c124b606c8a77125a0b4a5f5c47d0c912fa638d89410dd12b2656486c4934f0e544d3401d803e007428349878a8a13d24c2c16b130e26125f3c1dd059129de53b88cc97c31ec415d4bdd80820dc25e7cb1305812f265e486dc96d30b645b4486d8282276c2b0c59f059d097e2b081e904bd051e0a3814510da0b3a22ac3e908a92f2616c8afc971316040704b69905219f2523c72109da204a0c2c311061e021c0c24659948e19621e3c3b5078d2cee0fe8b3a80b707f402d49bb803e26ea597c0c1102d27fe16b877c934b0e8c19f4981803200743448287040d1ede53982ce8ef710e44ff40e1965e1dec35a80e103fa16942e3898309821edc187825713011ede47f846708f2169447885c7061e0c442518257134a1eda597c5a516d2171a428c2d9165d20be16c8851105e1b6a5b4cb890b7127fe0228b6881c303842d28bc90e1623fc4f5887b08f2119c4ff85c6979328542d289770b712f065d9874a94cf2a5439348db91b60b224f8c9f10df1038607085a515ee1c2c35a877b163e299a5ddc4790a8a16da533c5a50b7223fc4f28a5b0a8a119c53340e195ee1c2c35a877b01c111d616184750db52ece5f086ee830b050c0c24b9582f21bc25c4c583061d07ce0db81f2952b2a543874b7f8072081a04ac0950ddd2dde58982c2929b25343914b69833203040844b3b838a2c4c4578b0c965f07743be4b2787ce2dd258ec4670b752c4e5898b1183ba2c42589cb130de9268613889a49307260c53085c1061a00c436886ad0eee23fc23c8467061e0c44138816b1349260e53085c1061a) (q (ReplayFast.packedGroup 6 0xb5438482d70da61de43588a2901aa1d2c032878f17f2247c49c878714961e744ed88f10b8e0b3c067899b094215643164065823e0b5c369823f015a019415c88cc847f035407781430f45019608f82d50e120b5c3698a2900ba019409084c10d622f04164854304fa28f451d81c50b1618ac32a89b1079e0dec1c7823e8243047c16a87090b020b5c36987790d6204841a9878f01b230cc3c38963015a02bc05a8ad31552059407982c9005200e40e2876b0866145c1b9886295a705c45a74aa9823e0b5c36980d905aa1c243bc86b10f860b442d08a73082e17ec16487e104ea30da4b1c0d9144228c444b80f1005a1f8420b85a107de2dba3f0c349137619040f48aca824304844b1874b15522abc3f087209553258c3a589390f3a247c08f82d50e120b5c36986b108be11f423d846b0f0e109c20380ad144228c455489d292c7247c08f82d50e120b5c36987790d6228a444d883315522dcc55f85bb0f0e1fec22f842715462882090c91f023e0b5438482d70da61de435889630e960ad4514889b05ce2aa45b98abf0b76048451087fa92c7047c18c891f05ae24e43ce88f10922258c3c3847b125d258e21384e308be121c2408aaf070a107c39087ef16791f8635987e0923f169455c885b0f3909de13b891f12c52b2612a8602957316ac2d2874b05fe1e72534c29d063d08fe10f823e940b0ce42f24a038b72150c39049a783ba151c39048ef8a8e13d20bbc1770e11222606f87708ea727f438446318c621c22338cb31058d18c632b8630823f301416140618b560ad416782e700c20c442dc85bb014a113408f89a68cb3031c060878701be1b4a119c7b300f6013c11986968caf076c48c4653907a2462314c2b50b4a214c0f2856b14520bb42e380d10a4608744ce862f0c5228cc035866f0512159a17dc2fb026d18d62dd8bf70b7105de0bb863193fa1c820bbc31102ee059c31a86310f0d18d63bc86b113d6307a318c73703fa0c342c680c51232076c53443d183b21f8a140c4f709ea00541408c1083c722243ab846f0b7e078c2a3871283c722243ab8b5b03c5094e237811d01ce19c20f1c53b0a6a094c2a281e284a72224531875683c7078c4058729018220fa0f1c6590b8208d444487570d321d4c363846f075a27a42798a9d03c6094c14882090c620f444e4865308c217e40768a048c6313440b688ee84a718c431a85f90cae05b450141e388de0eb40f1825304aa3072477c4cb09a203b423088bb15c9078e54e83ad040608240f187bf0bca118432a80ed14051966444875708de130434c87530ec2169401886c7075a298c5dd88050a7623bc4f484f3153a196403185c68cb311bc32c89b502da2b5254ec17f00661344045820891df2eec19889e891131ca444488ef0e2513e627c8adf12a522260fe888894a707b430148bf88b622fa1d1c3a30681288e23b8aae93f30c9c18f81a110591b960d0832686d70dac20443ed87de0fb453a8b29130d053e5b986e481ef03dc0a7480f88662e74204411982320bda0ffc1ff101d278e2d885c6938b0d145684991806a2b824c2c2b514522dba4c1c0b9132126065c286e08e2f217438b85d512f7056417a48ef96b2202a444c9fd0df5217e14482750ff520162d385350b6d1f3e17982670ba51ef61f085988b07169447885c7061e21ec2c18ba48f631b0456486bc8ee7031c09d47198fc61af2372cabf061e0c440b3828a8d9720b456942fb95da088c17d46af85ca096c2e3455186fe0e0c2a8441387ce104c24f864b0f7e190c06e8349082d104e1f38873082603745b146a981de03cc00480bf014602842d141df83be031c3de86a883bf077c063885f03be1aa60fe815b0d4519fe0fe815a8afb008c5f24509839e1bea1f2c433080d0f66063897a876716ec2df85ab0d9508de2d582e500c20c3c2dc8253046e1ed21bcc0c5086a04220bec39109e905ae1da8b4d0ad1056e0ad867f02b613c41888181138a2c2c3f1415b89e2056c1bc870f09821704188816b02fa1ccc06c82710d220f641d883b308310de6278815b06f20c440b986db16261f8a1bcc31102e605ac0be84c10b8214241bc43d98bfe17bc33383d90b7616e45fa83ed088e10521ecc59d0b520f9420a437986f209c6138830e86f31a14573857d06f2152459c83d88afb1bac53680d90b520fb438c841487b31bac37280d90bfe0f6420a45098fc60c260e287d282b71aa41868427095e107c59983bd0a12216c2e8830902b609a403d4509895e216c2e883050a5214242be46a9895e0ef453887cf12c62e42278c0df0e361f343d080df0f0a039c3c484f10e8a0ad44668783095e2bc453888b706221ba40b187b104ee1dcc1a884830d5d13c606f87890f0a1aa43c180d90622058c0b986e90f0a1e0c4448305060e1e8c278880c8d53037c257885b100a0c14183880d00da1aa4450c8b70dd11fa654e84088f5f192c2d48ab88eff1f44027807a8eeb10943554741919e2b52140c2b90005055e22f8afe81bf055c06f88b70de61dfc35c828106221d3c0b5830f18460eda396c34912051c5e03d885d0f5d1bfe1f088a082af22dc0ab43b9800a0ee2357c4b517f50cae1b0836306560f4a0b4c70f0dba16ac0b4427787ba12bc5cc415784ee055a1ecc66707c9055e33f8157062205ac1ec467f8f9a1cd21ecc30f0036) (ReplayFast.packedGroup 6 0x23c4248891b0fd90236046800f012a047c032879505aa1acc358851b168e2bb41918ab905fe20b43ce807d11e2171c24a849d0aaa044c3cd85930b2e0f8428c41138bea274c2398952811b00cc007811f062e2d141798385045e2462007c033023e0b5c36980650f2a0b5438487790d661ac43a585ab1452226c046879b16da1c84007879d02260584191826d0f66061c28d826113721e3a130c0d90aa617bc33c84a9152616244dd88f3075d061e1c289c1096e175a0b0c1130d621de408f82d70da60b5438480650f2a1d2c046879b001e1e7451480330d66058c57681610f1e03641b9416194a22e842ea41138d621de408f82d70da60b5438480650f2a1d2c046879b001e1e742d58b6d0e42025435988490cae1a5a007c00f08e625aa046c74b0b560ad40198095023e01943ca808d0f3a15ac4e188f10b8e03343c784910aaa058418b89370b26044c2cb41618b561acc0c3831b10fe1fc40b041878646164c2cb819b0227098c1b3836d0839023608f82d50e120b5c36980650f2a1d2c44d8a290b560254359808d0706061c090887f022612dc604896f0f0d04861918aed0aea164c2cb81210bad061e3a585ab0ef21acc358831710920c0c180807d0efe17bc31a8720811b047c16a870905ae1b4c3a5889b14520ad401980950ef21acc1c2856d011a0c5c42488cd059e0b342cb807d03ca0efc1f0860310821dac0168362811b00cc4aa8384806700cc3cd808d030e1c82090c49104ed023608f82d50ea500ce0198581011a1d2c09085ab1405048609080330b0202341c08095023e0144130831706021f42130c095070204842c08051056600cc13085d68567099c4e0824a84c3098408f82d50e120b5c36980650f2a04840198581011a1d2c44d8a29012a1acc358849109721ecc191889d02c6071426684cf08c617dc1d74261823e0b5c369806506fe04840198581011a1d2c514838105aa1e3c06c837302c60c8c4e085d7092212ec4b9807700de1e1c15980c7091a228a046c2ff0f9d00ce090811d070e047c16b86d300ca1e5416a87090ef21ac43ce85a504c21e6c007874b00660cac3c340338d621de408f82d70da60b5438480650f2a0e1c3ce82610f3604843f181c50b4a23c42e3849d092a15644cf885f1439003e2d28a29113615ac42988f10b8e03440f284950ab2267c3df83c710be05fc4d98033001e02321bdc97d0ee50cae3cd80650f2a20ac2a18bb284c31e7413088f084ef0efc2c78921099d09863ce812107020254032879509321e3c13b826107320e5c47f846f15561e1a13bc12100ca1e5408f82d511fe11bc3c38b570a31061e0908095054e195c44e4121823e0b5c36980650f2a1bbc4738aa50e960484581879c8243124441240958a5e02542df80650f2a11bc23b878707b21bba04ac52f00ca1e5404a851b0a4e1494090847308c6061c43d879c830f047c16b86d305aa1c243bc86b30d62251c3a58a2911361fec03e88490ba5048629785b712a62ae44a8879c812b0e140328795012a11bc23b87870dde1544063858c819f045441340958a5e16dc4a985ab15721e743a582f508b61752032c11f05aa1c2416b86d30ef21acc35880950f1e036406781210ad61d2c03286ef12c630cc0568787059207140c381630fae03cc01c876b07ca24ac5a3880e830f0c8c13689b10ed623fc22f83e480cb047c16b86d3012a1e3c06c856b0e960b54032879b019e1acc0cf83230fca21fa090c79d00ca1e6c58481210e961e7408f82d505ae1b4c032879b012a1e3c06786b30fae0c8c15887168243047c16b86d3012a2ffc3c740cf89821c2406c830d0ef21acc3588ad1119a0b4c3d182b9056a07a43a582ff105a1e7403e84a3137617fc3e18aa7112e186c07980b5030d0256032879b023e1acc48f809512721e7447885c7092215540678319105a1f2c13b894e819f047c04a89390f3a247c2e3855511e21244032879b05aa1c2416b86d3019e058c18d819f0dde04841ee89610b2e09de22f852f12a5048648f83510ed600e407987e7019a1e1c213841c819f047c16a80650f36025449c879d11e2124438482d70da61de435987d90646033c390826d10fe1dac3308a3b136200e40e2820703d20b24056889701ea0334420816102e2044437740cf885a0f7419184e7096221fa04ac74b056a1034032879b023e130416a870905ae1b4c3bc86b30d6202543ce827706a21dac1de80390f0e28a444d82cd10b6212403e8a53065502563a5891f081a019408f84c105aa1c2416b86d30d6228a444d885311e2171c0f280950dde067c5fc878700b6117c4a9851d0ace19bc33b8acd0cb6278204ac2b510a607a443785c7157e16ec2918bea80cb0484377811f05ae1b4c06780d90f1e2fe43c382d50e1213040cf8065123e292c04a899b06f60a2401982090f8203d21bdc7790d6228e450082b50bf61d2c12f89390f39025608f82d70da6034416a8709061a1de435880e901d602544fa89d8812b1e1c08f82d50e120b5c36987790d620a240448a2f0b16150c2998721012a016c22f8401187227cc3df4373823e0b5438482d70da61ac407780f3015a00e401980090fc22f6455440cf80ca048408f82d50e120b5c06786d2847f021c4ec40cf89820c343bc86b1059e0b4c0f48aa701e6276414480891561019609086ef023e))) (q (ReplayFast.packedGroup 6 0x10e4075867d029e11ec35b890507ba2a02075c683004200140118b4110ad019e1f3840d07e600c400280670cfa067c0d786a301b225cc20b849101d6138c272843f06da0d544b984910d3e287c35b80d909ca0efc29d85850aaa2434606800e81d7019c002867d035e1a8c22f8c0280cf30cc3418031034a008401182d701fe02b458240318d26001435380310d0e08542388067025203ac05688bb0d5610c4458869e81d703ac5a8806681d71a841b9800500621a1c353821508e2202c03387f309220acc1fe801302f613441c481290d2602b4039811d00da06b4010802301fe0b6434588fd0d56124c059843b06aa039c16481c501d6201432542b3804e008c1f38774842b001435380310d0e11bc03380e7042a0b3c1b982b3002625d21b9c0050d4e00c4343836788de2412159c46f12ea039c350809d017a2e243044215802e14f20efc59f105506be0cb8021000a008c3498b2f05ae03fa041c20301060812075c0170be617940f28203040a020c01d40318d26019c039806d0042001401180c501d6202c01881af05b203fc16081ad03ba077a0d7c0eb000a1a9c4058067018a04a421586ab086e1a7c03a807300da1a2c54586b309d6085447d82c501fa2efc34581af027604d408a866b00a2265c3474215800a202c3508060835f1214246866a81d72dac033c0050d4e01d4039806d004e008c35182b30d5603ac2d082b50d2623ec1b3867b00ce23644068425092212d4552867d0fc606bc4a383730a5a058c10a866a835f01cc036807501d61a4c00286a70d46168403388d9101a202c0c081ae80cf03ac00282b30d5604a4353806708521a1c2cf896e80cf03ac00282b30d560ae415b86a302521a9c01380170046110c1f984250922019c2f38609154a02fa1b3c0eb0b3e1724159837a81d7001435383670d0e03ac15986ab004e008c3a0437b89220ee21b3c37b0d2506be039806d035e0acc35581290852001435186a7004e008c1b3842509222a9433e80c717e204ea1bdc2b30d5603ac00286a306e600143538027004610942488aa50fc619f21b9c373000a1a9c35182b30d56009c01181c5084a1244552867d018e2ab21b9c0050d4e0acc3558367804e008c22f88cf09990cae01c888a842700e44d8888b15920812075c0050d4604a4353816302ea19f416780eb0d26084c22180c7065612145f887728657058c00286a30d4e060434d81750cfa04a4221821506561a2c33587e3038a222c27586b2842b031c246837a84271a4c00286a3059e03a435381810d3605b40bf82b30d5604a435084290d0e084c3458a631471084e012802105aa084c10682150a262cea109c021004a206c34782d508c209b415686b706ce29ac1094367802e1444007853f0ff90cae00283f316860b1e16a82c48567001435386a301b20acc20a82c701e6131460142c7800a1a9c35180d902521034220843d05661054249849b0f52301c33d83f3002e2334169859f056e0ae418d868b058e205433485e702fe021430484d108ee1aa2163c355004e009412e81f10d660d2428886410c86142c30082c686371a8450342c78ae21adc1aa86a10a62205427a858507120cea159c5a1119909e627b801509e904a60948b330d5504a600281290d46300c00286a702521a8c59986ab04f202b422f840708de1a1a13cc45f00ea01cc0368005151a09dc33e880d080e2d0c349427792e60364459425381aa05b407741298d26001409486870d4e0084011825305ae041c2be8163032e02b433e8471004e008c45d893b0999094e00281290d0e1a9c01380210046202c1298101015a2cbc33e87f308e2124445d841d0d55094e00286a702521a1c039806d02c606b40028b2f0afa0b6434580270042005c011846f04a61334268869f09220efc1b8841d065222d4355412980ea01cc0368021000a008c34980c504ee15f4080868b05ae058c40581ad080e1234242812904f219ac275800f14ba2cf447d427991861a3a13bc0c505b215f2130c80105e908be0408362830f0f34144858a82ef28a44d9889b0c0622520b0c46f126904e629d8b228243267c2e5411f864e0c84152882c801f003c39b41138226066c576882d14d1044e1908327056220b204ac42b080d0236153812080cb045409c400f812a1bbc007875d0cb20b2404687870226025437780650f2a0714318877b10a21dac390854709f9023608980950dde01943ca808d0c621f8a089c0950dde003c3ae86590da6037c3c388c1181e0b8433f85830f390256007875d012a05da067c27117850256007875d012a1e1c06f847b0da60b644ba85bf015a269c1634095801e1d740328795011a22dc369408d886a0412032c00f0eba01943e686d280cb01940468787012a1c84007875d05b2265c384408d80ca003c3ae87790d62037c237896f0da6169c2d4890505b21c245428a970b7e0e4c046830e812b003c3ae8095181e1f2432c86ee812b195c5324065801e1d743bc86b100ca194c39082790e121f3436980950f0e03143384095950a308a046c2730ff5019603286530e41019603286ef1182151c561878680cb003c45e875c8067159c33c8495093a0f1c324847309a205fc2f7400f823e0b5c032800f0f2a1b4c37788e70e962a942488033104a1e72019c79516061bba007c033001e02341c280cf0f3a) (q (ReplayFast.packedGroup 6 0x26ac3be41f580961e5c3c2815b0e0e1ddc35686d10b56292c171853b16aa28642db845f00b6058c2f080b107f227a20ebc77700c1012e02586ed0f0a056c38387770d5a07d43a485ab0b7618dc23c89df14b6298c3df81c913f60fd427d41a1802e10044028331078e18f4026c1e70c8228d2025c78508f6012c47f879880971e1439a804b0da211ec026835502b61c1c06787770d5a25d448285bf0c6e16ec05d80b30726169c31e87bf09e617c4092875b16f200ec0f28204824b0a9c16b81a0809b245c3b4404b88f6033c05b80df0eb623fc15387990aee01340e2804b00da008c3a485ab0b7a14bc0eb824e809701340e2847b016e033c06f875b054e0494025824f0a5e2bfa026c47b016e22ec3c688ff0f32037c3ad815b0e0e033c11a877709f60cdc19c83310ed207e409284f71442005c29a85dd0099075e47f8799019e0a9c0258125035a01b42cb809103ad049647f8799019e0a9c0ad8707024a058c13e83228aef037c3ad88ff0f32033c153815b0e0e1ddc35688bb0f1a15dc0368351174e0e6c58c457788022bfc1c9852f0a6a0f1c2c981e712c90a4e150829300f50e7614f87c683af0e74131415b8e6a033c0ad875b0d4e0b5441e415b8e6a075c3cb815b0da2033c0ee8a6510a21e14376857388f624720ebc15b0da2033c39a81dd14ca214410b87850dda2ba43b4415b819e075c06f878502b61f8c39a41f5976e033a0adc8b70dd9033e38f80cf106e1e62067c0cf0da207d43ad871f0a8e13dc0e7815b0e0d156623d8afe85f72c2417d8c3083eb15642b941d983b207d410a8aee8ae7001c39a88430e3e1f14383426789ea13dc2df8b73122a005423d898a84c30bfc130894704ce1762067c71f0a8e1cd406780c50f0a0304376857188f616fa067c71f0a8e033a2b3c2b51779033e39a80cf05b22c820d0c493063e0684218427d85fe224c15a8748847b2c2424d40cf8e6a08f437680cf16a21d6a067c7070e3e1ddc35680cf08fa309211ec707047a1d6c4cb871e847b1cd42b3871f05ae065c4ff8493038a1e5c2a1827d0b7216ac3a4823d0432251a2b3c7990b4a20d438f42fb88e20f92178c2db11d501961bf848500c9090e17884410486044417d45598a8e1c7a0c7c18f07b106fe0df80068aa3115c29ec06d0ba114ce06c8ad114ee0b4c1a1855503c21404039c21500e50d36214834c8a630c6c071452d807e041a292c0f501e205c442041d783ae1a9a28cc1670621145e24883788a2b0f3417a4511863a0bd40888298887b10f4179450f81a603c2286c0c50129142e01a88dc89ff0d0c18d8ad90f2112e600284b9031e110208fc11f09fd131e11280cb098d13fe4d4879e89fb1c8c0e1c869000d047e3af874d0386251a002c005023d044e0028112811b00140464233800a08ca17dc00505f513b60028bc489d7001436544b9800a27e225bc005179512860028b86871f00141c7449b800a2eaa14cc005053112660028b24892700145a54471800a2bb21a9c00506a504fe002813e88c300144414441800a1eca21ec0050c710bc600282f08877001442e4431800a21221f2c00512150a5e002829687b3001443f43cf800a1f6a1e6c005105901ee002807a8387070c41043c794c6005c1d687be877b14ec3c443b9893a276c26643af89221732003c005000d0e962ba83010bad099e27f8266801f2ebc00743a1925a003a108c211001d0e3e440800e86f724cc00741f983f2003a1bcc865001d0dce580800e86db20ec00743539246003a1a8c93f001d0d3641c800e83ef07dc00741f583ea003a18dc34d001d0ace2b9800e848b15ec007423f8aee003a118c4ed001d0856287800e838313fc28c41ad8a1a003a03ac4ff038101ce285800e80db15c4007406789d6003a02bc4ff06a500c627f8514804f13fc1a8402587420e94201402385fe174a002c0050d2500861918321053e0b7a00bc46718710016018807500e601b40108023004e203400b80050d0610d40628885020100160138017000a009445b867c804b039c186806d00ea01cc40680051686230460782e10d1e07f40ad88370d75005e03386ab000a0084018806d00ea01cc013880d0d3608c43518bff006201b403a8073004e2034012869b0982001401082310d46019c35580d9035a0474350801711f61f8c4608057038a0b544a3868b0d76128c4668a7705a6018c18d80f3047e0822012c69b00ce1aac0028021006201b403a8073004e203411886a3004a167c4664025800a19f4039806d00ea019c3558005004200c4013880d04621a8c06c80250d42005c55f85bb0b7211f42a3881310361a2c52d8215015e02d43df82b715b5085606c86a1002e238c4b141af912e00e4091c12301e506b6002803100da01d40398027101a06b43fb8489033e2d0c3b9843317e106b60d681af00ce1aac15a8005004200c4036807500e6009c40682150463069416b8378842b233435141af80ea01cc03688fb05fe30bc41341ad91e21aea02bc07500da0014244819f0fc61dcc122823100ad019e036807500e6009c4068031084e2cca013c0050062019c3558027004606b45c7867a835b019c355802700461094094c49111e103ae29d88d280cf0014033880b01be04a433e8b41006203ac3d6869e825300c40758ae90d3d03ae06f8683004e00843508017000a) (ReplayFast.packedGroup 6 0x16c4443402b812e0ef403a8745005601843ab402b814a00ac03a8745073a297438140a5854e285c01580750e8a0ad404b852f025a283c16a88930e0500ae03a8745056a1a9404b80610eae0b3416785ab0a5e08d417282e7028a02940db82590a3e267410e862b0c5e189c03581f3005609943c482a703ba07440d682090eca022c19a836484cb15042dd844d06f907762c983510aaa171c3c541ab8326069c2208431063d05ee218889307c601b42cb412d849e0924047815104c9025e03a87bb0e8901d603a817b0a5e2504374812d0eae077403a878b054e169404b847705de10f40c98322812f2504374812d0eae0a1c36681dd00ea1e2c2d28097054e0bbc2e381750aaa29f204bc12d0eae0774153894100ea1e2c14385a5064601e41538323087a06ac04b89130e9110f6376843c85df0bf41e685c707c615543a441dd877a0772143c2d70971077603a817b90f61e2a096c0750f161dc44a088a080eb1cd42ea82870e6a14f4183843b05fe0a5c3ab89410dd20bbc38181dd0622058c0b9817b0d9a0f8c16c803f09ca0b04106812d00ea0be2177c31102c605ec1f188930cda1392143c735046a1e242ea843b05fe1d5c3a586e90196013c188830f02c609b4143874105de2c4c123474b8f121cd42ea86a505fe053c3ab47358e6a241c17c4749852e165a3a0cb4312511cde0c981a700f51cd64a0880086eb0f741ba432b895e106a13dc3e3009509be0f6803906562dfc4c781cd04de09ec3184721833e0c8a132c26500f515ee289857a8e3f12bc2ea471785260c1c4bd85d88e13001418f81a707990aee0cd82ba8e0f0acc2ca44e9818a0b5c08144bd80ce2cda1a0c45b09790c6e1ee81ad085a0c6c274836f09ba243c1a044e9834e064c27446ef890e120459b46ed834e0ac419146d3867618fc325403d94de00f2368c0c5107d1b2e478830f0622111c0a182850cb50206040866884fb09f43d741a184fa0682133c27d04cd149613e8524806709f4019414f84fa053a140c27d0501018613e80608c5309f431443ed84fa0fb2209c27d08251aee13e885e8d6f09f44c246b384fa272211bc27d046d1ac613e89e88d5f09f45fa46ad84fa1efa355c27d183d0f4e13e83d2830b09f40c246a984fa2682353c27d0f691a8613e88608d3f09f4454469b84fa2f5a349c27d17f90a3613e828c8c2f09f430b468f84fa2cb2345c27d16510a2e13e828a8d0709f43e1467984fa29d2338c27d151d19ae13e89bc8cd309f44ec466184fa28e232dc27d0ff5193613e864c8cb309f4520437d84fa0df22f4c27d0bd118f613e863c8ca309f432845ef84fa17ba2ffc27d0bfd17ee13e85fa80d709f403545f984fa17e232bc27d1325192e13e864a8bd709f42f5465584fa26ba329c27d132918e613e88f68c6b09f448a463184fa2102316c3d709b90b2e16585068beb09f434683ff09ea0fac1ca89e8878f09f423788d7100a2eec1e345f18182179c2f885f50c59055e1f9815700b518b637d880b01961cf430dca5d046117d62f880c10bce17d4297853b1016076c40c8b168c030ad41f38bbc8beb03042f885e71016032c39e85ab03fa06c434c84f709ea277c00a80028be303042f385f10a5e030406f86a301961eec36245f18182037c35180cb0d8a17c42fa82a312ae1b522fac0c101be1a8c06f80cb0d8a0ad435f8893046117c606080df0d46076c58b45e78d82037c38945e1832601ea2eec3df034e012a1b7c31b085a0dba115c31b00ce24445ce414d87ba031416b81a5020613740ae848107b2235208bc48109c6001c203858908ba0314063814d022e06a403d822b128d173624083848b1f0f5c24384de8b1b121c240800e8b13138c04b84de8afb12bc538457b87ba166a13ec27d071d15de26f84dd02a6069c274c07b07b20acc2cc44e78872069426e42678a76099a260c5b10d5d0bee17f82fa896f01bc25b42f18a260bc2221c4c1088506ae26081aa891f130424742638982098a25ec4c1097912ee26084ba8097139c02544e189c2012a272c4e50095138e271804a89bf137c02544dd89d2012a0d1c1a30095069e0d3804a831b063402541918322012a0c9c193009512ae255804a8907120c02544818902012a0d2c1a50095136626c804a884f109c025442f885e012a216c42d009510e621c804a89b7137402543e387c6012a26bc4db00950f7e1ef804a87bb0f7402544d589ae012a269c4d5009512c6258804a896712cc02544ad895a012a257c4af00950f5e1eb804a890f121c025448b8916012a1eac3d500951226244804a83330664025419d833a012a21ac4d3009510ce21a804a833f067c02544118866012a1f2c3e507832c2423843b5855a0c8a1d8c3cd05e50bc615682f084fb0ec41da850283f32e0439241f5878211cc268415b907e001a025c04b16f5033e55b84fa80971cd402581f5019e1da40ad870703f22a2c44f878c83f31b44067876902b61c1c01c81f51412222a0fac0cf0ed2056c383804b0eee02b439a80c7018a1a9c37686d1036200e419581ed03a22dfc5798524819f033c0258735018a07d4214804b0e6a03140ad870711320d0c07140cf8e6a104406741f58da2056c383878d03af0364471404b8f0a075c3a480cf009611ec4a5404b809624743cb41d78e6a1e1406781d70eb620cc37681f505ae))))) (q (q (q (ReplayFast.packedGroup 6 0x117c5b2878c80b3036c1a882ad05b60c9421883e300b210e4070435185e21c7407b85e715fe117c23d88230db617845e642f181ee12bc17885e7085e2bfc22f847b09c6066436d42f1814a038638a80f711a5036e06d872301ee2bfc22f846f08f61b6c07085e111a61c520abc0f710f5038607b86f515fe11ec36d846f08be036c39183f30bce067c02d83e50f7d036e37a80f715fe11bc23d86db01b61b042f3819f02ae03dc57f846f10f61c9417f85d50e3e12444b9871c81b703dc37a8aff08f61b6c237847908be005c346819911a62d5456b8a190e2a0fd421c8a5b0c961ab41de80db01bb1eec38840db86fa19dc32586430db61c3c06087150b021a3409a810b022202ac06680db01ba040c08086bb068e0b5c020858711321c4c12880e1095103de29d853501ed09de15c89d081ef1c8c07b86c107e61a3413b85a50f821dc438982f10dea298c1a881a506e61c545e689cf07d61ac21b9c3dd08722894025435194c6005c346846f11b20fac0dc42f184ee0fcc07b80170f821dc4389868d0c960ef439186c106a224c4178435184ee0fcc07b87710e261b0416d8819179a212c0d2832684ef09dc23787250e461a3400b87c11096236445d864b06620ce42d083eb0e3a1c542f282cd03c207940f786f500da0dca13bc2770b6a235a13bc68d0e4a005c3e0864b077a194407b86c104ee1c4438787e70db60b3c06682cd06a210ec03e83c70dea298c0f481e50d5a036c2f743c781820b645e943518e3e0d421dec5a1056e0ae450283fe84ef03dc36083bd04ee1c3a1dec2b50e46018438980a506a3168c1f3871c84ef2f3427d840100c2071423d871313fe1b6a07bc535002e039c2f380df0a5e09dc37a853b0e46206407b857b179a1004387847b05aa1b6c0cf832681ef298407b42778a761a343e0864b0c861c8c1a88277115603640eb872c86a3298c1e389b3056e198213bc71d14c6039c2f3827708be11ec36d819f0bea2f341ee842d09b909de07385e70e3a0fcc346840103420c6c5e640f781ee1f0429d80e70bce1c94391837d0cee1a3413b87111452226c30085690cb61c743d5807d136612bc03683bc84ef039c17d85e681ef1c9407b853b0e4503de37a87c10c96039c2f3852f055a03dc10a835081ef039c2f386f5055a09dc2898715179a009c4e289b710961c3c38e81c505aa03da13bc0e70bce1bd4156861f0c86164c2cd8555077e141428181ef04ee0cc44db83650016075213bc715068e0f7413b88ba8f8311e44fb47bf90f61c9231dc321063e064c1ec45f98bf218ea045c08b05191ed621384028f6722dc2e5c1bf0db5170e1ee84de83d715940f58b1f0b86172a0dfc1bf0fc51b2e2088406837b23fc4f586ca80cb23040638065082210dc0de86c105fe1c4c33f82e0837b0bd41798111037a12ec58a47af856a1c423d6c84310250fc60cf8489080629ec1cb84dc81af0d145f7841716ea18f406b8ae2815302a406c83f0896f0f8425b441b884e106a22ec15508b90dd628983748263151432d4059834600fc04d810900b204c426e47a98c7a2b8a1bac04508720dd23d2c3e30135016602c84dc8f3b06942198108820f011421c81068657109c19541918346064403d479b82f211ec378479987be01ea3cbc1a30f2b0f7c025478f895e138c2c485d102a215e403d478d89ca138c1ee843e8f0310443b9c3dd09b9057e1bf83d709ca057c25f42658c4e12240cf87730f4a122455541138f02044c244819f04ca0f640888135018e030c16f4265822612240cf826506460f341f184e509ba12fc219811505be031c09a47818912067c15683b504ca0f341f184e5097e04543c080068a6f104c35e80d915a229dc1698501071d104e36e84130db20b6441480068827104c37086dd0a6e056c4cb86da8a6f039c062877088271b745b082d7034a0c9c136878d058a02b4062867d0dd220f41f382c30db627bc0e2888d0a6e104a3c6c6d90f0f210c33e478588722562209c685015a208c33e81b111560ce4209477f87ba1642121c6f10e46090c3a6477d87de037420a41e383c61b823bdc7190d991de636c88c10e051dde03c86d88eeb201c36382d50d7d1dae022843702110f461e880068ed30694192475d8866101a3adc28514590206077808101e11d4e06c80d5146e17aa3a5c1e50a4a195c05780f302ca1a0a3a0ca730f6e0b3406881e50bbd06e6402866d0a8a192c35681bb03721cd60f282cc837717940e482b703ca06ea336c805143213d453183370d5918ae0e889ac8c4f2d64003461d915a1c922f0c3dd033210e426e451f88221bbc26e44f189e2147c3c585e10de62c3c3f145e190ea1b5c45b87608a83109c203451f90ea1b5c06f876109e30b5459a43778a260f741bb44b18a8e234a226c63d17b510f60158730877b10c42eb42fd833a01ea177c47308c61a7a052c42d01490b9e22f84e4850f12b429e426583160bf41914259832612c402540a587ba12bc2ee83a50bc2012a015c2590e0600ac052875680570a1c13286cd005613c2143c78b005620dc38d42658c3a1c0c12cc02b13fa1c6a0f9c51310d5077628982ad11a903de19382c101c603dc26c8424836f0cd427d414587da2ad45ba407985aa0c7c1908079053104b618184310532069c19340a585aa183204bc2d5063e0c840c9829880eb) (q (ReplayFast.packedGroup 6 0x14c38a806507921c3c1b986c1012a1b6c61087e2812b11dc464406580a61c5438780590e260534032845f0b7623fc2d587250e220bfc09883d480cb1c3c0298715029a025436080650e4a04c406e871d084e1e3a098c37b0e3e0d42032c06515ee1c8a032c0530e2a1c3c02c8713029601941f183d70e1e014c38a80590e260fcc28d8131012a1b040af87250b4a23fc2dc8395035e0f344788711088e0ad42b5864b0152168a0d7c715012a1b040d7871d084e29ea0d7c0590e26103406c856b0e22044c03c86db035e1bd20afc0590e261c542be84310e3a27141b6413180ca0f8c02c871308be134c47f872508622d4a032c70f00a61c5402c871302620534032804b09be1cdc22f83a512b9053602c871302970ef40af406580a61c5438780650d82109c38e80d90262052c22f88ff0e4a0bc40a6414b80b21c4c27281a703261cdc2b583d90ade1c44275859682631c3c02980650d821c540988427086a1c7406c871d092201643898419068a019c0af41318e1e014c03286c10e2a04c426e845f11fe1c940a5871d138a053606e836c82631c5402c871309aa057c1c08a7a80cb10cc5f140538e1e016438980530e46019409883dd04b21b0416b80c5034a1e74025836b02990966029872302620f7402c871300ca096438e80d9067a117c24081dd0dea23fc39280dd11c60db219ec7230e3a03643c08163187a101a12cc0530e4604c41ee80590e2601940a582590e4a0f641d987810806137c39b833d09562cfc2b789a90b2d0ece029872300ca04c41ee814b12361c92098c70f00ca0d5402c87130d1a04c438e8b6b0d820ecc36d83f905aa1bd4298817514f2125644c83470e8219021fcc0590e262dac3608175058a0b0c4098b13015a14c40e281b103da080c3d5825707e329e432a41318e1e0164389813107ab2dac36041318e1e014c5b0872500ca1c8c06c80dd07661b6c23b813087671c3c1f983f90fc5019620884290e3a2d8439284370d82036402987230e1e0fcc02c871301ba04c423b80650db504c602c87130b76219c1d9813105a201e40f686f480a7014c57b872486e701645b5871281bb016438982ff0f5e2332029c0590e26014c17f87110b560374130c70f022f23942e540dd80b21c4c02982ff0e2216ac1808411169206fa029c70f0b02016438980530852174c2ea8529096a2cfc5ce8b570806102422f80c50a6209841d9405381ba1c3c1b98a890822014c256811680a7104402c8713167e2e7424383d5037e10141d58071018e014a0acc45b02b212ea06ec0590e26175429d888701ba16ac22d88270e210dce2c0854e81bb016438984bb02b2209c06e41bf8e6e138c26e84b30f3104c602c87130b560fc41b6405980b21c6c09881bf0e1d052e257857d0b1e0dcc26f4131888a1b6c0a5871502621a340a7872308ee117c24a413182961c54346814f061e0c4445b8163010e059c360813104e61bd4277870e826304c4353414b8f921a34387830f0f660c44360816708660254082845f0dea09cc098414781aa051c24e814a86770cec009800d01e913be06282d90ed512a61ee804a892b0c440b1878082632de42df8a5b157e04c21fcc71b0e1e031c0e287f880cb1c6c387841108521c745b0872507f21c4403287e287f31c6c1fc86c108522ffc38e444580b21c6a1fcc3f90186101c242848d09dd0fe60cb8437086610ac38a809508be12142468b3f088a1c745b0872510621c441fc82ff0a21111616d83f98e3a1bd41faca8b00cd0fc617f8710868305641a043e78b0a095c14642c796c226d424a85c70c9609742b2864310b20b341a582b70bca1a2c017836083df20142db85450ca1076616a8afc82bf057c3d686f482bf057c04a86c1007206fc36d817508ee229c05a80f309a202b41e582c90cae2e5a0afc0950d821c3c1f3871d01b2076407987b30e26057c03e817104ca1b6a0afc1ef0a761c8c04a86c10e1e14d41f3871d01b2076407980f1015a1ecc38981630a8a1a3416386f507e21c4416481c5141a26c40f4826d05220c8c31982ff02be18f42228b3e87e303cc07882b51452226c1688669016a1d2a0ecc3e70e3a07bc29d87230a8a14d438780950d8200e437a81d9058e14cc33f8724858f0b1c38941d980721bd401780d90d1a02b406380ef0db6204c0b981b10e2619e455981d887cf1c3c04a86c106aa109c3da8007080e29ec1cb81b1015a031c36d83e7116e1c4a1f3c4dd02c61cdc07780f504a200bc01a863083df025436085b90b3e13d419487b5119a1c720a2c42707e1025638780c5012a1c7434683e7148e232c1a281f103de140c205832909f613d41b0887110ee1514005814487cf03143ae43c788621c7a04ac095018a1c3a1dec48706e7120459f4351938a1c72178c42708661c744e286c080b3016438741578b4e16a432540e187d6036e4c386b080130024008820480b3036c37a80590d1a03841fc80f788f213d453185b504ee1ac2070c0db0dea0164346863710ce241400981b9013a0b3a06dc05901b6179c16c81fd015a2f3a06dc2d50faa016607b805908de2bfa045c5870116161202cc0f701b60164391863703fa204c0d88a5b10da2b5c32584f70672187c0ea405980b2055c392405985e21c741f3835100b21cdc0d283a512e21b0202cc2f10e3a0fcc02c86c11176) (ReplayFast.packedGroup 6 0x130402941c38386014a28bc71700a506ae0d580528a232f9c02944ff8e92014a277c70900a50aee15d805289db1b4402944c7898e014a149c29300a504960928052873b0e7402942118422014a010c02100a500160028052846708cc029408d811a014a25cc4ed00a5085e10b80528197032c029446d8eaa014a095c12b00a5113e5ac8052825f04bc029444190d2014a113c22700a50f1e3ec8052827f04fc02943b98d2e014a1d4c44100a50e9e1d38052870323d40294297852e014a1b7c83f00a50cce1d48052809f013c02942218442014a154c2a900a50a5614a8052845308a40294225844a014a14fc29f00a50a963e88052849b0934029424b8496014a028c05100a509261248052849f093c02942a38a96014a150c54d00a5076e0ed805284fb0a84029426f8546014a11cc2a500a507362a38b2280cb1e2403281cd04de1d7a10fc2390f76087a137c20f0e161ad44fe805300c21d343cd8b950373298c30c80b30c6e06e20e6c6d5038f083c38589fd02f100ee01d875f0daa11bc2df854702f305e4029403b841e1c2c35a846f100a2aec5ad85bf120a2a5c31b827d0d6613cc19c863d0be613440c1803b04e608220bcc2d71345021e2aa87aa80cb1e24107870b0d6a019404380e986e60cc407b40878d6a083c38580b903da21643d5889305a60adc28380d901aa0d1c234864104ae177c06f899b1426021c03540b983da1eac05c80e90106018c3a988e281d307b442c81cd038e177c32082d30a0e03641a340b984de238a032c78901be1d7c107870b01ce13bc3788065033e02e422f805b02f2014c10789fd0e1502e6032820f0e161e2407386b501721db41a484ff0f2210b407140b9841e1c2c199878880cb01943c480b906de1db205cc79f08de02e41fe85a108d902e65b0879108de0eb42d2820f0e160ee405c8381019a03a428b8ad48703154c1bd436f841e1c2c1c0878886671ad41b940658f1201943c889730922037c3af84b9119901963c4820f0e1613bc37880650eda00e406f875f089e067c25783c70666260c1b2845f06dd141605888e8878f037c3af84af0972083c385866100fa0f1a25cc2b50971113e107870b0f1213bc37880650eda0e0635a838080cb037c3af820f0e161ad41aa83490f22113c032846d88de0eb4107870b0d6a298c55d833d0d6213cc54e8660889f083c38582b508da1d321a4c0d9119a240c15b82b90692113c32088ed005a177a277c7dd0f1112e6412874c841f083c60b86d4844712e402940f981f2014a107c20f04462f82107c75f041e1ce2275c3390d59088e39c8c1304460b5439c43d1884e12bc271426188620c8a111c75f0e72088c36a80df07a21e22111c22305b21ce2111cb5d0e722c34160420f90862082106c22300a5017e106820f008a00c202ec05f00ba129c33286670c86193c1a385690a05091e123805282b703140ad425981b2128426882590cca198c239846f01520982274cac708e629b2049c2b505a203340fe84e90eae1b840cc809289d310f40d28433012613a436e40938866122406184dd080a04041b48093008d139e21384af083d134e2eb84af0966110439084cb8d7a036437544c185ae04fa25dc1a5096b0b5c255ca0f00a5124e0c8862c847b08f424944a19716133a035c06b14b1125e21380e28013190432285df0bde00244d9446996fe284c54141858b8e16bc2608648825b06143634097825a025a11bc2b506220c3c043823687b70f6c02941bd981e014a0c2c5a50b5a16943408469037a06142e444698b4a2c7c2c141bd8d0220dc43d85a5029e160c1878311163e059c04386a70a6a15140de42c392be0b0a228c58b04ae161221ac3dd0869113e06c8acd0c1511262508052888b0f7427342e785ce16f21fcc6cf01be1e0a177c1c50ef509fe2a18586846b0b6c3b44143846a1a4439482ef07f209c43d08739132e0c4437b8141045e19fc299873a8283050c0a087a2845f0c3c13f8ae70d3617bc55f86af16e21942044c089045d0d8e21c841106c50bbe39486910e6609c4222884d05de213422f842d0a8e21ec39d84af0b861e8439c44458e561ca457387330d22151c2dc85bf0b52117c27a8329065a0cc435087b50e6110d60c8804a882f2b0c2a4853915821a821fccac104e21a7c2398c2487ab11cc52443bd856a21ba1d9cb8312d10e06237837286f71a0c16943738662298c1b940e194c603821b9c0e107f50dbe1df84e486d714ec48043638e62037c36142a7854e014a1abc0670e5d0d462db85a90cd90cf623783ad158e19b2197ca9d0d650bf61ee81ad06dd00d601a8363011203ca178c4f10e750a0e36684270d9d0986550863c847709c400e823b03060c54542827f0bf5096613084d08477007411d832d04b2140c1ab8283066a29cc2d182f115ce18f2141c2830b4e18f2178c44f0892132a141c4510896132a130c447099d060e0b781830bf50966408823b065a151c41b8ac714b61132053c0a7082d08ee11d84fa835f0fec1f583e90d59057e00e85070a0609744da856902d619bc24b863c829b109c197414b87d211a41fd4147831a0bf2098c28310f9045e3e286f681bb12442724065885a12bc38f85dd0861014e029844480b305b40a3405380a61c442d5826100c9014e029872300ca1c3c08b80590e26169417d872480a7))) (q (ReplayFast.packedGroup 6 0xe2c5cf402d805a14f2034c1a50981018e0e2886280770f8c06e88f0800b00141c7401384de15ea002c00500262b0a002c6dd0026001437080df0d7a1a1401d86eb00ae104c03185bf0b7218dc23c859f0b4e1ee43d48873019a224c36c82d906ea041c378816305160c52031c0050dc20fcc44480130dc62f1c59389030b7e16e431b814908f2169c3d4403b807600143708013004e037c35e842f00c6107406685610b7100ee01d86dc80c71244257805f91e21bca01dc0050dc2004c06f86bd081a1eec36f8355085e0fcc44485bf0b721bcc22f847902ae12bc2e186430de20d1c3d085070a0607840f685550db22c4c28b82d900bd004e36e803b000a1b8406f86bd0a8e16ec482859f0b52169c4ba83930bd2004c304853b017a1bc404e82d1122e07b437182170db100ee2a380050dc2037c35e868500762f2436c403b87e622243d5847908ce147431e866f0a7603dc6058568800b1a1436e800500760b5416b86d90d7a14dc07483328077001443d803b0a761bc201dc6dd00760324162403b8a5e1b742a382a70cfa076c1248221093612aa002c6f300c601a435e803b000a150c11e86f0800b018c379800508de1b743ea8afe807701a435e86f3000a11bc36e8125123a00ea034c6f3000a309c03486d903b21b72034c6f3000a1a1405c80090de214ec19e40638de6001423786dd0d0a0b5416b86d90d7a29743d580b90dbe155400482ff104e251c378810b0452211c2ab855f00c62eb42ec86e709220e1c266845502da196a031c4cb11c5001636e800505aa1b6452e87ab0dbe155401140058dba001404b86d8800b018c35e868514ba02e436f81ab0009018e03186f1034a04fc2a187bb0dbe0bfc190406380c601a417f84310dbe069c2d58835095501a631d80638dba1a1416a82d70db21af452e80b90dbe0a9c4a38925041a1cda016c4ad0dcd00260fe805d01ce0a9c004806d0046018c034849905be0db4181843106020c64027802d057e1162034c35300da008c186858100d210c42eb8491154a1b8c36f8685136228a444d8bdf00d501a62c0807d00d21b8c36f8685136228a444d806a80c701b401180e7038a0db41818431060201f4016806903a2018a034c5cb1549018e32986de805b01b41ed8023054e07f40cd83b9079e08cc15182df089e0e142a8805a80330a841c24009854e0c342c087ab003e00b40048018805b15540f681fd0b020d5401c8b7f0382293c12b806b0b320e6c03e82628013007c3d585810011007e00f889880130c3444981ed10b20adc283802d149e081c12b800900d60d1c06c8552805b07b428382b710b208040eb8468803307b403182050106080c00c802d05221d4c565863280bb0684034805d02da05fc0ba86f30e761ae405a85a9158e151c1db874f017e1e2c00b8a5701da27542798205159a082412a85fa817f05d405f40b58e7627f435c83b70e9e16ac28d878b08de298c1d68bbb100a07bc2f6821b14a901a639d805d05e21c3419787610d7201a422f80b50f16298c1b9876f03f61bcc6198793092a0c6a05ac06900ba0bc4386832f0ec21bbc4fe82a70cf6076c113406980ba0bc4386816302261bcc034878b0f021dbc01c822b0f260bf40b8816501b203c405a837a80d30174178870d02c61ae423d8c3306e601a2089c05d05e21c34197876102c61ae4089878b066e0cc41b9803908f2298c28286b082271e040a281130be60992197c0df02e61e2c379873b13fa146a17ec0af0a1d08ae21387b509ba0ca45d441fb89e20cdc38641b789e21c34341820683430bc4386405d836e01740d0847309a20e3460d41b78e7606dc3c581a10a6a13d4402832908be11dc463840a836f0684237880480bb160439d81a109e21c3435c836f00ba266c23784d1075a1ab4237837303920cba02ec58103420bf41b781b701b201720dbc73b0f1613c4386855301e600e43598095017f1bcc227867a80bb1cec278870d0f1616040d0836f0bd2199c3258607076602b402e803901e6027411581fb017e00440db422b8292129a02ec7930b021dbc21488df0812117c11584d1099a017435943b38bd2199c4d988a501de1acc2508149099d0dbe56081a0866712540f6862a85fb151c17e40d381a602bc07742fd8e7613c43e2870c83431cec278870d13fa19ec39d84f10e1a06843a7889b05fa1bcc0d8836f015a0fc20d0c3b3054e1cec278870d05fa068433d836f044a03e40ed80ad06660a8c0d383e30a3e2e6a1d9c73b09e2039c1a4c2e109710bf639d84f10e1a068424480c70a821e4c06c80f300721b2c3b741a18e7613c4386878b1336068437982fd066e00e4079850501b20d2415b8734869313c438680390d720eca19bc0df0ec2067c17e86b9069201a4245848309790bf635c80b9076e29743a741a18e7613c438686b9016e11ec58288a508021e4c3b7832905fa0cdc0d045f5884e120453d45f38562066c49b83228be3009c07145e78d1e191c0ab45e194b62a143238845061d177e15087008b97124429e45ad8d92037c3b24471838a093a130c471009e09822bec0a30bf915be107870a87fb0cc435843eb87d602cc1fe454f86de2d44405454d86de001a2a5c0c50d45152624383848a730afc3ff4533844a001a294c83302b717c4370405382b6014a28dc62700a5134e26980528983) (q (ReplayFast.packedGroup 6 0x2362978977011a0a9c18c830104c204ca092c8e7000a16ac34480ad018e1c0c33a846f1776005c20081b1075a2014275412194561bec08986f911ce001415a85ab024a1c0c415852f024225dc153812a824b28ac37d81130df2239c00280c7056a16ac09085b708be102c15d8329086204942b78a0910c504961e083c6824316ac2978977011a0a9c218812f0575044e4a382250ce9041e090800502261c0c23786110df20f942b7854315fe02b408341219446239c2b782fb0df1044e06381130ade041e08382c882270bec17486f8817f151c2de845f08fa1e040b180d3017d043e36984f48217121c3804107838a22bc58940f786da0172078c271062222dc0b3822e81db0a1c02e40e98422001a06ec1990009032e5c680048193117c23b84050187030c00240b981960012040c4890009017639d84f10e1a01743b089fd01021e2c1a480a515821782052c43310390206278870d00ba1d84030874f13fa020423d81f881031ae4278870d00ba1d84030874f13fa06e40fc405d89e21c34040876f014a1e2c1988bf3017214ec3cf805d0dae0d9c25d40b981021dbc469878a814b13c438680a501721e7c36b8ad7017213c438680810ede00e43cf853b14320ca419a80c9015a031c44b88a5000a035406881710a4a09d40db40c98a761f7c20540b989e21c3402e86d7014b27f405c4081810213c438689fd0ec2029406480b90f1613c438686b90dae01743cf853b067a03741db800508f6038e1f5806881bb1e2c278870d0e9e016c41980cf833e0012064c0a50cf60fcc278870d06aa113c27680050dae01743cf853b0192104457d40c98a7611dc04a817515ae2b1c40283c514f21b4a052c45f06aa029400280c904ce1e7a052c3b70e9e16ac05280c980ba1b5c05cc2d70c390296497879e81030294040878b09e21c3435c80610e9e0edc002847b037102d62248004814b13c44cb870c810313c438680810dae01743cf898d01021b5c02e879f09e21c343f580938a360012040c0c50a9a13c44fe870c80d314ec23d8350805b1be416a872680470c3416d88070ded001600286e9016a008c37886dd014a1bcc29d802d0db202e44c6806908ea032436f85ab14ba16dc22f8081019e024c18c83d10995033e2eb8555048a161c39b8a1a810300b436c80b500461b7405286f301721a143788005131a032436f889b00d21af4514853b0dd20c3425784b309960ea40408093064602b426c87e88193251c17f85d5041a12cc39b83a9064502e601186f10a7603240c380b88193074458340b9816a008c378898d014a1bcc06480b90dbd032605a86dd0d0a008c3788005131a11d416b86bd0192195c0f4853b158e16ac15a8a290d6e16dc27485ff0bee16cc56e83ef0af9032605a86dd0d0a008c378898d08ea0b5c35e853b1432216431585e50bcd029600286e90dba02d406484750a6e1bac05286d900461bc443c82d70d7a1a1429d895308be033c3da84270652038c2988343149a1b8a067c25f158e0164239866b12ce0a24261812080bf1cdc1e3402380461b64016c0a50db9008e01186f3005a1b7c05a80050dd214dc37580e901ba0f3418c805f00fa1244076849d019e008c37985a50b8e1a1435e85e70c2e095c12e825b146621640dd40ed884e09ea074c0c908ea1b7206ec38f000a1ba401186f30a6e1bac44c834301ba03a43f7842508420d0421340e9805a0bd436f40dd816a033e16b86dc81931b7405289fd0db102963c380b4805b008c379802d0b62001447f85b914b60e54326844717a100b601186f30dba16c42c08a5b0c8e20dc0168b110db2297415a8184805b008c37985b1016a16e441b852f054e092410c83bc80471b74011806d0aaa02d401686df0f560bfc3bb4023816a00b401186de805b00b417485c1016a1b7409284750d7a0b5400486d8812702d417f856b0dbd00b605a80050dd200b436c809305fe0c0421886df0e6e0ad416780cd014a139c26540a588660b6c2964093816a00b436c82ad000a1ba411a8093092212b425786eb099610640528bc706d9029620883dd03e607740df4093816a001437483a50bae1cdc2aa806d0a0602943758bc7082212a2016c0b5005a27f4153402d812600b436f4093816a0bfc19189fd0e6e08344a3402d816a0c3400282b513fa00b41b687ab03da155404984d305a100b64fe80b502f6224c15082a30059029619580a5004d017e05a82ff00bd02e617f88f8816b02d442680b90192037422f80b5071e0014374868509ee13d413c81cb06520e4406787b50c9a11fc375865f118a179429083ef021d037605a838f0dc2001411d84f709ea074c067c39115ce1b4a064c547016902fe27b84f503a6072c57c40b9889620d405ac0b9016a14ec378852f0dba11d4370806105c21b7c13780bd81f2001a05ac6dd08ea0e3c34284f70f76071436f80bd0d7a001c0d880b50de61104170843b03fa01f414040b5800a1ba427a8329016a16942db845f0f6a14dc37540b98dba0014374838f018a02f45b481c50db213ec0678329150e1b8a05ac6dd000a1ba405a845f01721af406280bd038a2ab205ec6dd000a299437440b98f9a1b8205ac5bf0dc21b7400286e90a5e02d406280070d7a06042dd83150b5609b407c86de816b1b741c788670a22224c36c409d8722193204bcbef0c9a) (ReplayFast.packedGroup 6 0x2e4393444f8182112e5048b0684ef06841e0807a82031bec4fe86fb01ba1ca41c5843d08961d7c080843907ba1374025836704760d4c27f41018ea2234c3a883310df61a6407083fb0b6a13ec0e8827701b503962718101033e0392225c0dd0e52030429d85b90b7e16ac22f873d089304ec1dec1a107820ef2134c269088b08b403d4263845e098a21dc36709bd0ee6009804506ce04ce0998376874b08ec0fc423587720a620cac2ad042a0e920c4c5550f5608d208ac19503120452007c17b001d0e9e0cd818b022b068403d4005809e04ec0028115091e14cc1d34111832e0c741d481110a660bda21ac32708630c84214c22b0751109645f84e08737020421980c30735108610d841f84860c8c11d83a8883b06dc1c2441b87b21b92122c24509b9105e16b819706420c9c11583d8878713941b38596840f1a0c1b08206842701645b0887b0a5e084c1e180ad114e031a1e1c0590816117c16481c5153a26c41b0c3c300d5084e01c8329134a2cac1b0824f038a084a043c59b0b2e021c0d644138646135c2cb43ef847e0d4e2aa8352853b033c3768323053a0fba1c5c0c7060202042058411071510360d083c1075201ec0cd83228813095c028813a880b0fa42b343ef8a2a044403d43a580da16641f183a487db066c03d4295863e0c8414a873687cb069c54843d1855609521e7c41701e10f1603d8297027d0f06116811105e90ef6027807a877308ec12143b780aa092a1b1c6c301b210620f7c25504360f8c39384e509ba0ad40cf84330e66233436140a791e2124427184e5084e10cc1f187330d860f345ff87268113029c34883b70e560d145b081dd0b92158c2b2849102fa21c404483310e6210cc1888729034a246c27140a790aa1a442ae873903ba17242b185650922127c0be81ef0e560d14465887103ce0cd434583ed014e168a0f7c1dd0ac615544fe869107ba07bc39482a70b2e14bc1b38a1909ee13d44a9844509ca07441c886c302c6033c069c0d30d5907be1b1891b16f2279427080dd0d8505f6251849f128a17bc2a2817d03dd0ede20680570dee21541ba855d041d0ece1f08596874b095407b420581820b0206ac03901a2035406c820504262fb434142fb85f6091a1cdc38b05fd0e261c486d2872b1f240634393916e0c0205ec52f01790c060638300871b0204205838b934a04ea122c3670096165c22b824504050e1e1b38592870308ec02e437b833e106a1bcc19f00b90dce10d824286df02dc2ac436d8f561dd21b3c52f0fbd0d4e3d5806c86a3033c19342558456087c03d40718a260f74401406f80e201bc12a86ec82bb057422e4341855a0cde16d8197064d046e08d800484bb097443b8648865f06b43de42d38b620bb44eb85c883c31d6406c8751069e00e437d807395a20b4c1a281e100da01ca195c8cd0b3e221a18dc427033e107a17cc2f908b613940488381000d0c560278136861712440668378860f013c09d4181831a06740c04305835a1dfa181c62d0f020cfa180c081080d0bfe061808108090bee293824e804b009453d42f18aaa08f215dc04307be0ac6027809a81af0d1451f80d6855f138c2c48291831a01ea143c19d04be13920a8c22d02a21cf402582b5085a23343ac428188c23052132c2a309fd098e108823e8353084403d413387ba1e0428984df02a606dc23088e11739047608e81a880ab047402a40058266001209bc137000904d609a8004831b0634002419d833a0012130c48b0009097e241800483130624002418b83160012027c04f0009066e0cd8004832b06540024197832e0012060c0c100090146028800484af12340024115822a0012088c1110009049e093800484ab170418542458b8212fa02ec5d100b9090e2ea805c847f174c02e423d8bae017211dc4b300b908d611f805c846715e402e422f860a0172116c30700b908ae181805c843f0c0402e421d848a017210dc2ff00b908462ba805c841315b402e406d80da0172101c5cf00b9080610f821c83f7006c3db41f9887210d201ec00d007907ce153824283bb16942e341d788721e5a0dfc2af0dfd06ee03086f8806f00dc3ad4147828e00120c2ca5b150a06120dbc4ad00b906163238ac10309000e0fe81b109ee09e400141a1834201720d5c43d08de16ec5608ac3120a167c2d3839306220c3c31e888f059a09540c141a1841a213a0cfc4af00b9066652e838e829316941f181a7144a13942e3845f0aaa254c2978148828b10cc0a2413b827600120c2c30f04e6196a0c0c2970e0e01ea0bdc485000905c6240854882cf083439b802082cb255c393415785ae0c820a4c3e30562165a08cc2a7078e017c390822d032604620a2c481080d04fe2cd859703820aca097c889087904ae2198492824b1bec06f87028243019439c411383c61bea031c40b05920ca40314107910e15ba063c0c70009023615a84a50cc6183c31e810d0a460bb2042c6bf011a017408382e10b4a1a240908175154a025423b846512a6201429d854502261acc04288da824301642d280050fc61c0c237882b075a14bc2a38977054e092410c89f10b4a0ad417685af021a18540f74107820e2c4a089c3cb058d041e15f81c500ba16942a3882b09f21c0a046ca2b0df6041c08986f902421afc51586fb11ce00142d58125011a20ac381844f0ce9)))) (q (q (ReplayFast.packedGroup 6 0xfc23d805116220b6458d897480a300fc23d891d041e09bc48b85bf0e5614bc2bd403f905e0144107803f00c209dc393403f84de0374027803f0f49014629d87bb0e4e234c39580dd07820684149807b009e0f7c484404382a2041404786c700a201040ae875f01d601cc208851307ba04dc3c084df047604740218133037d04de2438481026d05762a38ad70b7e0ca422f87b506561d62039c75901b21d441a7807282a3041402087290297031c40f82c8820b014404786c7087a151c1b78104821b2c742a383ad09ea13dc40285b70672072c2d486ac820b014404786c7087a12c43a88547020a04343ac413786ce27341048590821b151c3dd89730e7a1244121822f045a233403d859f033a0f7c1734105833e10b408280b30f761cf2082c19d0f29035621981050e5102ce0cf837904d2090a047c2dd0081014605980410e522c4402880d50d8e000c3af80eb021a1d4420883dd00260d9c04784de821b0d543ac8511015a078447640038a761a6440580030572034416740d5808207f405dc807153d02ce02087291622014406382c8813314ec1b740518e5210f4028847b008202643af80b30ea20f74009821706ce0a8c15086c7139a02dc0db88bb09be10b43ac40b388f60cc434c88d307f610040a583eb0a6a168405d83f70c7206cc1664099887a15cc028c04100a21d7c40c872901661d4428983dd002616641b38098816710f40fe8b11014a1b1c19888d314ae14bc29a85450bd2092412786130432013c13b873d0b560ad451482eb12b6289c08640a58182201c160409985460a8410889cd036e0a1c14884e480a314ec3dd80ca8083029404c854700821bec02886f7016622dc35f40b3818a290a052c0990a8e01442b8843c8133010404c83490ded026602086fb00a2026421e8433103a1bda04cc47b0d12053c48b856f0dfa10e41ee8077026e0a5c2df852f01aa165c0cf81b70412084402b870103222f741cf8098808301440598041014a05164fe8348820308ec02540a5916e1b0a020c041014a0402095c47d18310406059804100a2285439c8a5b16f201843488727061e09cc07687ab0a3205aa076c0ed00ce098c3978487025501060598051087a010423d80df0d0206e2020c43d00a211ec2b98121020210e41ee8077026e16fc2978547052e13fc2aa82110322140c020807b06860dc41d1897e826f01b4182852f0b7d040623d89170d3a06e206ac3dd00ee07e410884fe811f1e041ee8153023a06dc04780d504120e145ce82a1075503ae0cf831b084e163c0758385090205742718589023903ae104837881ab09940d7401985460062059c0b3016b1ca417082c281671ca405980c50866101c39480b3016a031424385cd08961d7c10480d507ba01dc4fe826481ab1d641fa8750816b03140a2850d090e02d41c240b380a210f423d869901d603543ac88bb016622d419889fd0ea201a421c875f07ba026403b84df0562064206ac19f085e138c0c880d504220de2075c051087a11ec34c80eb0eb222ec05988b506520cc44fe8751087201a43af836707ba01dc27f821100da015c5ee407780ee0e92075c19f087a03541a9837881ab01443af8b0701d620cc28487510e7a075c0d08445048502d60c48378813310e43b9405180a2026435f86f7024a031c4df405193fa026402880b5087a040409b8885016a1b0c3488581087a02043c0872b0072035454a872713ca1eec4f589ed0a8a13cc1e9836481ab02043c0872b0d8626c4142838d0d8602b406a8896826f020406384070716104426d818d033a30040d484fe8203026402880b5087a024c22a8738816b0fcc0808885016a016a080c0df02021b541f9845f04be09841c2820906f20fe445a83310b5a0f741c082648203037c29d80e18f761ec2028c099051e1ca4028843d0102031c203830102020e2a028c6c702a206ec0e280e10ea20f74028818d033a01ec10881a10e7a0de45ff875880a3139411d81b7052e202c05c8227117e0e14028813681c30cc40dd81c50d320b2405680e107fd06ee4db875107ba06ec0c6819d00f608444c484fe837705441f981ba82a31b1c22f825f04c20d9c1c2820906f21d6445a83310ea20f7427f823b02a208f2180c0810f020f74208818d033a137c03d82b1836e084413284ff05422732147c0990ebe1ca4147843d0102018e0638062851f1ca429d83f30b7e117c58381c5037606340ce807b03421cf429482c88377260402d410189b606340ce8c010789026604c89fd0dee030450487d28133026421e80a188660bfc180832901422b5c39c40a188660bfc04080dd0605026606e8099014210e40dd8977020106ee1ee804b09ba08ec0db826106ce0e1410484fe82031bdc22c84f68143026408086fd0142234c297845b0375028619883f315ae048204cc10101ba113c04c843907ba1374025836704760a5c27f821100820ac403d4099813207440e4828f0a5e13cc22d835306f2115c2a28535176a0282147c3530f760a3c469873e851f0a3c13b81c107c60aa42cc409989ee14bc04c445b851e09dc0e083e30552166a04cc353013226dc22bc0610e7d0266147827703820262147c06d00ce09dc07681af87b60e12050c0e10d6206bc4e780a1051d113e1f98121089e115a22cc1c501820b2222bc3f30242115640b853b0f76) (q (ReplayFast.packedGroup 6 0x33c02187368033004c15680210e6e084400c402180260b5416d80208087084411e86c30d2212440cf873301b221cc1b18415087a0d142ce80bf0e550056016802b0026012c00a805d0086015c12181a502c614ec0cf8887123a13dc2d485ab0b4e11f40e581d30d2a1b14069874680af00b40158013064a09b414c823b047a155413f4043873a059200ac04b0a7601e400a8235064a069439b81a70d860944059891d04ce221c095873308d6167c2ce85a70c7a035c27b809d12da18940ff401580f2012c29d82db00861b0c557888715ae1f4c31a86910b3e167400a81cb0bca02bc0688aeb0155012e11a80a0805b00b40098255043600ac02583e4805b015c0098255034e00ac1158299043601b41f184e506ce166c255836703fa00b410585ab0492086415a82e480db004c12a821b0056083c1f2805d85aa0592025c2d50095015e009825500560f94009819f040609540d3802b04560a6410d81fd05aa0b6c01685ab110e083c1f180710b2e091421f836703dd012e2a387bb0e4d010e0b382f28057017401580430026012c2a387bb06e61be2025c547092208ec0cf8705009615bc1ec806d00ae1be42d589730b7a1c0c22f84f506520c8c26c840280af12440cf8705009615bc03681b70476015c5af82f480db067c382821b17fe1be2025c0d90b0210542ce8106808727f4015c05d002600ac021856f054e01fc025823d0422023a025c0130436095437c81a707c60ad4272804b07860d9c036859b03822334216870480ff004c021856f054e01fc19181b704761cdc26b821109fe09942ef407f836e08ec12a820307c60f6c13287008087004c048853b01ca01fc0214091802614ec10d80438f761be2015c05d0056004c021824304760ea4191873704a2136426a8163014203ec5058a790122101c0568a2101de28c400380d10bd606c42f24091887a019405b8353082630ec1f8407f8646068439b4043802609540d3807d04560ea410d830d00fe006c04880430e9902461a983e3078501fe00d80eb00870ad4514889b00d628cc330402b8a760174009802b0086026421e853b14321eec03f823d0aaa161c3d5826d043a023a03fc07f0476067c1d487470646249c0b184d509b207a455183f08087004c07280a080570174009821b02ca004c11583a904aa086c29d80e700861eec07580990056024421384110e8e1cfc01c809d123902460d383270096138c2ee83990122120429c82fb0e8503ae248819f0afe1d1a021c53b002609540d3821b00861f7c02d40a1819e0c8a02ec01301421afc0d286f700ba0b5c37c8321064e16ac11583d9020d02864fe8013014201fc07686c50b561afc44386d506a60a9c0758737043e006611e8413036e0062075c2a7064608ac075825481db069416b843481431bdc050801301da03c407dc3ef0e7103c611582550752069c07840ed8a761eec393821b052a0b7c0d2843314360c8c2c583a9077e0402050c0a1002603ec076829505be069421040fb8026086c07640f18e720d4c1f183db04ca0f0c0db872e81db10f441987268143004c18680cf00860284076877508620d42076c07f019e03b414a832305ae0a9c362895700c903b603f80cf045609541d4835105ae1b142d5888700ca0d4c075c3e307b6099420e83c28143004c02186f7019e02840758323054e1ce2075c0cf043608ac12a821f07520c9c16f80eb04be0984090835307c609941c240eb809e04ec18a80fb117e0aba050c0cf0a76028419180e584da0ea42c3823b05e1028629d80cf043608ac12a821f075201f419382df0e6216fc050845f033e10bc15740a196aa1c9c39982b50f721a4a04ec0d9024623b2047c737064501fe10d81a10e6e107a02ec21b02ad015e10d829c8087004c067838b00860b7c0108429064d010e0408013019e10cc061839b05fe137409a836901c9010610d840c8027010c020801300ae01740b98a0b01e10176009804300ae0fcc2a385b90b522134573809d11dd015e45b80e700a201ca020c0570026010c020814300ba1a04078405d87e6151c17784f68083010c02b8681002601040fe86c316221c640a7820f046e09bc36281c3034208b4188800700f6058c11284c709020be202bc057002610cc02082d9018a1884203810902e2064426a823300b9015e0a1804300ae004c02081fd0d22053c107823700fe1c9c39580ed0256009c1bd87331196296c55f88c503e2113203fc4330771015e050801280a3031c0de4013808610f4020801300a212c42d68057033e10b42a387a1041e0f743ef84de80af010c028843d00260fe406f85470d022c741388a5b0c6e0c441be81410c5e1aa4355807f0fa609040e5820080a3004c21e804100ae10bc0cf80430962023c10780510166115c01f829b03f1023e02184b10082050c16c8547020a03ac04741058d3a13dc0a781c5040903ae23d8aae811f0374060878480af010c02087a1041e050c16c805709621a741e780c100ef0c24160405787ba01dc1ba828100ae01b2009c0410026010a039c06114cd01460d1827a807f0f7421d857a802700fc21e80df0d02014423d814f122e16fc10785ad0a5e004a028c0df0d021b0c58881fd00a2083c11b826f0d8a09dc0ce804f096e093c4a185ac80a3037c29d806111a61b142d68277033a09f415d403f887a) (ReplayFast.packedGroup 6 0x11dc02080210d0220c4362821b0882014c36a853b00fe13dc36681c50a960b22029c21b061a0a9c07b823f063e15541b6402185ae008402982d713322c1a020c00d002a000c1868775097100c60098015000600c429d8041123a117c23780630d99010616b8949040900c600680150062000c029841700820664362405382f21b52018c013001a0054001830d0eea00c42b7853b158600a601486bf0d9a013e063846c80532c4c02940158006004c00a8477005220c4552872709220dca00ac01300520034001801500ad006629d85ab0b6e0f540c38ac714320cf458381d1009e006413a855b0b0e1ab412d82bd013e0bb2027c17f0992114400c4015809e1a4429d8ac7143201742d58a5d056a226c514801507aa240446883c9112a0a2435d83350b0a180c2d98a11081e1df202ec1fd01ce0b7c0308726802b1cac348853b067a1cc456385ab14ba0ad444d8a2907aa0054583855305a2074456e865b0d06028c2d940578026000c0068029009e0c34533853b0d2216ac15a8a290b6e015c02e8901079211442c2825913220a3202ec6910a7628a42d583bb0e620f5415a8ac70e56017400a82ce80bb1e9c13c84f50116155c369405782fe1324034404f8e720a9c02b87270b560ad44b78ac10bce168c05482ce808f049c17b4029801a000c009805d00521b0c03c81fd00ee065c22f846f00e61cc402780c304aa04d418e83a902aa040c07f8437008d01de018807d0e710186030807680630a9c01840298d86004c00680030052239c393821b0882205a03fc47701c500a60098003001a065c01487390a7601f422f846f00e61cc402780c304aa04d427a8329019210dc215872b02b20f2449e823c80fb14ec0b485b68053000c0cb800d00260a9c191821b04aa1c9c02785ab00e616dc014852f08e101ce22f846f0276030c39840298006065c00682a706460954027897f0e5613dc302852f0e62030c00680030436095410f83170052013c1c182a480bb017403986c30026000c00680798446239c393405d801a000c039805c80ef086c1d3831c80e71b0c011800280c308e413b405d80ba00c414f86be80bb00c40cb8430807b0a7c19b4029801a000c10d822b04aa013c08d4015819a03641a68732801b0e3c4fe80130006005401481cd007a1a2435f8085001a1de201ec2d500620aac14c825503160c82018c31f064e066c12a4029802a000c00986910d86151c3e981cd05d207140e781cb03a61c9c37b805d0ade04c42b784f50026000c3d38671158a018409e816d149e0a6401e802906aa0d64018806d95ea141a030c1fb0bf500f601680f308e600f202ec2ad00af086c13183230486054c1f6401593fa0052029c30d0149005600980570ade14fc00a81cd00a5015e00180150026073420b402180ba0c7c0c78320802b0054001801300ae14fc3958901112226340e6826d0e4e008c0cb802080af27f42b786f7039a0d02010c21b0639005600a853f0f8a004c0e68021002a14fc029c003061a014a00ac021002a015a02ec22b0836095202bc003082e071a010c02100ae14fc08b405780ae000c39c8353039e13dc297823f045609541ec83b280af1bdc010c00300260734010405392920292025c0c30ed500860cb82db06420f4419b4015839a004a001c013002a073400140198bf213d200ac0030026006400a85470286014c1aa804b07e6151c010405380a6031c029884d15be23ba029c43d096216b2010c7d30b7216fc0e98020802b0054001814301820b6403b4019802a000c00987290296151c025400d88de0432001c00d00061f34009400d80060054009800d003206aa010c47308c6169c08740198f9200643618b110e3100663e4882f004214bc107826f00c21c9c00c825702f61cbc114805c8043008459180e080432c8c41787bb0b7e117c00cc0c300421c9a006c00300260054006801907e61b0c58881390ef5003629d804b001a04e441780570e55003629d8139105e030c3488061158e0dac393805302de0032025cac30879003655e828a80070054009804b001a000c3948b1110320fcc073805108ee05d44738aa5012a201439e82c9101602b411880f901ea14bc03684f7001600b2036c1f507960d6c0af400380260054001804a80d30f9c2c5400d802600540fe843d158a01a40ba80b708de03d41ae800d109501a621e87291622056c164404b83fa1b1c025843d0e522c4405d405d877a092a02bc0c3086e1fa2029c8b908be0082025c46f158a083c3948217122e1d42010c11508910056009801501ce008437d81250dee02141ca82c48043008402587c90025012e00a802101be10f44fe809313fa01ca016cac709a220141c484f48043005407380b4802b005401086bf005a031416481c50fa6010e0628ace80571a24015845f123a08dc4f8402d8dee00860108145004200544fe805280570314203843708161fd407e8409067d0086010801300560184393402b8f9227f405c827700fa19740c24021802a1b1c37d872913fa03142a74015802a06ac0094015802600543944019958a10f200ac43d0d32044c37d847b106627f439e8b1d03420fac53183fd00d21d440328353047e0d4c116829700f60f841978597112614bc0ef4013805a00ac0098015041e0ab418f8013005600541078195005a0b5416d8019076a))) (q (ReplayFast.packedGroup 6 0x1ab2021c0030b62079c4fd89d501060fa44f3865880830f740d68180807f0ff405888a48077000c012812f007201d439e4039807200d401281210006009c0678061054e00ec1f181dd11e2155424883c2807301840128027019e00d401c8041000616940118bbb007e1ce4153885314ba278c5e8855509220f0c1ee872b0662295c12e404185ae12ac032403f8e4e12d43a64039806a000c2d280231776009c067806103fa009402d845f02420d9c40282a703ba15541c38597077e0f740e080391136101432440398d8a271c39f402d8ad627741694023800600b4012812f0e52000c2d28027019e018401680350ade0a9c19386f700461b0c58e81dd11e21554248807107861cac1f183310076295c01c8726805b000c016802700c2009409786fb105e04b401a8b1d0b4a206458880410b6e14bc1248219008600fc39e404397a200e42298a5e808300b4012802700c2000c09786fb105e04b458e85a508ce00e4065403f81f2202a016c02700c2000c06780350ade0a9c0168b1d03ba23c42aa849107860efc1ee83e30dfa00ec19886f914ae0d7c429850104b900e65ff8a290ad62f444f180d10119005e45d80170d5a18f4026402780060094404843c804b00941f9800310f623fc52d85450c9a111c47840258006009401f8433025a22dc0138003004a00fc219812d0d32109c3ac84110ea200e417e8ba30072000c46288cb17aa158c0f383350d160cb433c849f16e900fe0018027004a00fc48d800315321ca443d812b0a6a27ac5bc8abf0d22146432d403f8006246c0128003025a22dc0138025000604b40208407015a001c01a86990ebe00fc39e8a5b02562afc11880431442279c32d40438aca077201fc061080e12e415f8007007e0894201832909ea14bc07c824d05520152020c8b70e5100ee1e683c6804b000c01a802516d61ce448d8061004a2dac0d2803b000500fe1bf84c6804b00d40208025008a009c001806100860124153803f07ba01bc22f8481090e0d9c2cb83b7106214ac3a140499042186c3a6404380860b8c1868821023e089407c82390761011601380350082000c36181fd0e72018415385a505be13bc3938abf17fe28a40958a5b0b89010603080030102033c020873900770a9c0538322804b00d4030803b0daa1b0c15380250b1a00ec3618003006a1b5403082a7004a08c42a5840b065201143628abf10a6278c095825c808b018420589a5054e009c0fe8c0100920cfc1258397041a1cdc02f809b07990096364802703fa0fcc52e8a8b0f56070436282830aaa0e1c012403b8006246c022803b015a102c1948a448077014c2138027006a0c3451089cb1462015c0288bff01b2225c01d873e80a301443b3405780a21db2029c045004e00d4186805308be120441887ff00c202b451089cb1462015c26380510e7d015e028867280a7000c0308407015a28844e58a3106c228cc01280510ca61cfa028c00300c20d845198039112e0344103402580c2001c0ed8225004901160138003006a07f4030873905be0a9c27780570e4d00960308403004a26941264043854e00fc1ee8367010d0106067838a804f009c01acaf70005009e03080350086009c37b4035806a104401386bf00821bec1c986f6808315bc01a83dd004e018415386f7007e0d9c2cb855503ba000a01fc041054e1e040038737034e076c110824704920a8402a40358006009c01a84330ec500d601380350dee01841a44035804e15bc35f86fd0d1200fc3828bff0df200d4033803b0902042a01dc061054e13bc0018045063200ec1e6404580c2017c376820d076100d606c80030b4a0d1446588c5006a10640f8856302f900fe013856f000601840298149029a120424386f90e020f3408c40278ade018413780510866009c289804506ea0ddc1a1832901d213ec0e2806c804f0144219803f17c6009c02e80030b4a02243994027804e01762c18002804f000c013812916cd00fe01f80d500a301842b7826f00a20d541ee8513071e0fcc00185a50b9207742aa85630b2a14bc2db84f504f2111c1c886d280a300fc030856f04de01a41c78003025a0fcc030807300a2017405e887a80e701cc399406980d20e3a02ec8b700ba1cf2039c0030b4a1ca43958345118a158c45b80970b7500fe2b7803f0006018425d81a505b609bc19285a50b76117c053403f8ade018413780030b4a01cc2088071007e15541d740738ade01840ec86c300c207643958073004e125c4e2873280e7000c10a80730e660d3c1d04073842a109c03985f506ad01de18383cc80e7121c1eb857680d3109c2f8406394c2000a025c2db0095018641b800280bb2ffc0a6875880af05345ff87328097065c0254053884e009453d862d07ae064c39b83d9027d010606780810f0100b616a82ad06a1008600e83328033030406386cc802b2f44185856a8027226c4f185af0c9100365818002801321ec001c013000600340108041002a11dc0ba8a79001214ec04c88b90059002623b883100121d3410d84fc802b00840098041001a0054029844b015a031c12989cb02c21a1c05c874514ba006401c88ed02ed014e01080130082000c00680150012019406382c9002601040068003004200244a68014808300840738003001a00540098b7700630b5404240218006003400a80130062) (q (ReplayFast.packedGroup 5 0x151429a838f0b4a005c0308005000e20bc34885af163e18f40c18310801314d429d838f0006169400b8061003a001c58f800900b20c3c18986a6800f0004011843d002e01840898729018e1442002c023000210f403086fb00561bda000c01300c2001c0008689009e1a42000c0050002296c0138009802e11cc231800316c2169401185e90c9618fc32180090022168c15b82b90bca002c19a802f001e13ea005c003002e2d84011834706760b2c27d800b01e50006002800700010046054857d01dd002600b8003098a23c2000c017004e118c239800316c2169401180090a6a172432584c50c7e190c1a580010676142c16340018ca2188c00185a50b92000427d800b001f004407a40018006005c2d2802300c213ec0ea8001036a25e2003c003000a005c5b0800703da1eac010801f0c5621645068563004e072423184730d59001e002803500c2003c00380c714cd003e001801700b201844f188530ad62f4444d85af0036079406880330c5214d42f181d109ed001e1868005006a000c00b8b6100c2001c3a687270d2a1d1c153802708be237c109873e800f0014073803503fa01840038257001d001e18681f3002a062c0cd802500f60f3408f82b3041a09ac0fb8006802b00e42a682de8027001400b80e70046004c381873100621832009c023000a039c00b800300b22d843c186a5061a018401a801303da0ccc3d58b7f06aa15940358bdf088612442114013802e008c352803500062d843c1802708c611cc00c8745056a278c00a8853002609743b281e50a460cd401640258316066c1d483cd00f60834023824a8033008c0308be8800b01840118005003200a43614019800a0e3c0308a5d0f6100161c78005000601840118017003200a45b0803c80330e3c002838f018601841868a5d0a9e0092002c0610046005c00186cd032e00ec43c8a5d0f121cc43a282a700320b5c0888005079900f606186f70e66012c44f403b8046018401e8702807301dc18e402791fe000a012c06114cd008e0318017804a10f4001887b0072000c012812f002e009c01f40178072000c012812f0e7a1ca429a85a500462eec01d80e70d32009c020804308be098412f89cd00ce26dc53189df0bb6005a021c00300720094097803b004e030429d812101ba04d44db875108720f74212404183a213cc4ef80da807f01844c0403b804e018401d80030072009409789808077000c01180250076246c02d403b8072000c012812f0e7a01843948529148600e40018025025e008c34c812d14c62c740b1803f0ea2009c0a382510076048439e85b100c214bc29a804113be1ac427980430c6e) (ReplayFast.packedGroup 1 0x800d002d0006001887b071e000400b85350a8a00140f1801d000607ac00b8899153626d401b8a7e800b000c0008009025a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287748 : (runProg 6 (evenMask 217) (s2287748,get4 s2287748 0) p2287748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h27 h28 h30 h31 h33 h44 h50 h52 h58 h59 h60 h62 h64 h66 h73 h94 h113 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2287748 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z982,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3388⟩,⟨(R u7 Z339 7),Z1197,Z2356,Z3895⟩,⟨Z594,Z1588,Z2613,Z3989⟩,⟨Z777,(R u101 Z1892 101),Z2859,Z4131⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1050,(R (R Z2220 u105 105) u123 123),Z3495⟩,⟨(R u1 Z395 1),Z1220,Z2398,Z3919⟩,⟨Z659,(R (R Z1655 u94 94) u128 128),(R u37 Z2714 37),Z4012⟩,⟨Z801,(R u101 Z1937 101),(R u57 Z2928 57),Z801⟩⟩,⟨⟨Z185,(R (R Z1100 u30 30) u150 150),(R Z2274 u124 124),Z3644⟩,⟨Z478,(R (R Z1335 u89 89) u94 94),Z2435,Z3941⟩,⟨(R u7 Z710 7),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u62 Z2767 62),Z4054⟩,⟨(R u65 Z849 65),Z2022,Z3211,(R u65 Z849 65)⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1165 71),Z2330,Z3746⟩,⟨Z515,(R (R Z1445 u91 91) u124 124),Z2483,Z3965⟩,⟨Z754,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2815,Z4078⟩,⟨Z917,Z2056,Z3320,Z917⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z996 u28 28) u52 52) u148 148),(R (R Z2167 u105 105) u122 122),Z3417⟩,⟨(R u7 Z343 7),Z1201,Z2368,Z3899⟩,⟨Z598,(R Z1600 u91 91),(R u113 Z2632 113),Z3994⟩,⟨Z785,(R u37 Z1906 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4136⟩⟩,⟨⟨Z141,Z1058,Z2251,Z3519⟩,⟨(R u1 Z402 1),Z1224,Z2408,Z3923⟩,⟨Z682,Z1712,(R u113 (R u101 Z2738 101) 113),(R Z4019 u26 26)⟩,⟨Z805,(R u101 Z1941 101),(R u62 (R u57 Z3111 57) 62),Z805⟩⟩,⟨⟨(R Z191 u66 66),(R Z1124 u94 94),(R u37 Z2281 37),Z3663⟩,⟨(R (R Z488 u66 66) u73 73),(R (R (R Z1339 u89 89) u94 94) u122 122),Z2450,Z3948⟩,⟨(R u7 Z723 7),(R Z1788 u33 33),(R u62 Z2773 62),Z4058⟩,⟨(R u50 Z868 50),Z2028,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),(R u50 Z868 50)⟩⟩,⟨⟨(R u7 Z316 7),(R u71 Z1175 71),Z2336,Z3755⟩,⟨Z547,(R (R (R Z1471 u30 30) u31 31) u157 157),(R Z2487 u128 128),Z3971⟩,⟨Z762,Z1857,Z2830,Z4107⟩,⟨(R u27 Z922 27),(R u57 Z2070 57),Z3324,(R u27 Z922 27)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1019,Z2188,Z3445⟩,⟨(R u71 Z364 71),Z1206,Z2382,(R Z3903 u26 26)⟩,⟨Z628,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2683,Z4001⟩,⟨Z791,(R u37 Z1910 37),(R Z2906 u128 128),Z4143⟩⟩,⟨⟨Z157,(R Z1072 u69 69),Z2258,Z3545⟩,⟨Z444,Z1228,Z2415,Z3929⟩,⟨Z696,(R u50 Z1726 50),(R u50 Z2754 50),(R Z4025 u26 26)⟩,⟨Z811,(R u37 (R u7 Z1971 7) 37),(R u57 Z3118 57),Z811⟩⟩,⟨⟨Z293,Z1129,(R u37 Z2290 37),Z3670⟩,⟨(R u27 Z496 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3953⟩,⟨(R u71 Z739 71),(R Z1814 u97 97),(R (R Z2804 u114 114) u126 126),Z4067⟩,⟨(R u50 Z880 50),Z2034,(R (R (R Z3258 u123 123) u125 125) u128 128),(R u50 Z880 50)⟩⟩,⟨⟨(R u71 Z321 71),Z1184,Z2342,Z3821⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1494 u89 89) u94 94),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3976⟩,⟨Z769,Z1866,Z2837,Z4114⟩,⟨(R u27 Z935 27),(R Z2086 u33 33),Z3352,(R u27 Z935 27)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1023,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3470⟩,⟨(R u71 Z370 71),Z1213,Z2388,Z3909⟩,⟨(R (R Z647 u69 69) u73 73),Z1638,(R (R Z2697 u114 114) u124 124),Z4007⟩,⟨Z797,(R u101 Z1933 101),(R Z2910 u128 128),Z4152⟩⟩,⟨⟨Z161,Z1083,Z2267,Z3613⟩,⟨Z455,(R u57 (R u27 Z1251 27) 57),Z2427,Z3937⟩,⟨(R Z703 u94 94),(R u50 Z1732 50),(R u62 Z2762 62),(R Z4030 u26 26)⟩,⟨(R u1 Z828 1),(R u101 (R u71 Z1997 71) 101),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),(R u1 Z828 1)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u7 Z1141 7),(R u101 Z2311 101),Z3696⟩,⟨(R u27 Z503 27),Z1434,Z2468,Z3960⟩,⟨(R u71 Z746 71),Z1822,Z2808,Z4071⟩,⟨Z892,Z2052,(R (R Z3263 u123 123) u125 125),Z892⟩⟩,⟨⟨(R u71 Z331 71),Z1193,(R u62 Z2346 62),Z3825⟩,⟨Z582,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3983⟩,⟨Z773,(R u37 Z1875 37),Z2847,Z4122⟩,⟨(R Z964 u91 91),Z2135,Z3382,(R Z964 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R Z992 u28 28) u52 52) u148 148),(R (R Z2164 u105 105) u122 122),Z3390⟩,⟨(R u7 Z340 7),Z1198,Z2359,Z3896⟩,⟨Z595,Z1589,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3990⟩,⟨Z778,(R u101 Z1901 101),Z2863,Z4132⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1051,(R Z2221 u123 123),Z3496⟩,⟨(R u1 Z396 1),Z1221,Z2401,Z3920⟩,⟨Z665,(R (R Z1656 u94 94) u128 128),(R u37 Z2716 37),Z4013⟩,⟨Z802,(R u101 Z1938 101),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z802⟩⟩,⟨⟨Z186,Z1105,(R Z2275 u124 124),Z3645⟩,⟨Z479,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2437,(R Z3942 u26 26)⟩,⟨(R u7 Z714 7),Z1765,(R u62 Z2768 62),Z4055⟩,⟨(R u113 (R u65 Z856 65) 113),Z2023,Z3225,(R u113 (R u65 Z856 65) 113)⟩⟩,⟨⟨(R u7 Z311 7),(R u71 Z1167 71),(R u62 Z2332 62),Z3752⟩,⟨(R (R Z540 u73 73) u91 91),Z1447,(R Z2484 u128 128),Z3968⟩,⟨Z758,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2817,Z4103⟩,⟨Z918,Z2057,Z3321,Z918⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1011,(R (R Z2168 u105 105) u122 122),Z3424⟩,⟨(R u7 Z344 7),Z1202,Z2370,Z3900⟩,⟨Z599,(R Z1605 u91 91),(R Z2645 u123 123),Z3995⟩,⟨Z787,(R u37 Z1907 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4139⟩⟩,⟨⟨Z153,Z1060,Z2253,Z3521⟩,⟨(R Z410 u137 137),Z1225,Z2409,Z3924⟩,⟨Z683,Z1723,(R u101 Z2742 101),(R Z4022 u26 26)⟩,⟨Z806,Z1957,(R u62 (R u57 Z3112 57) 62),Z806⟩⟩,⟨⟨Z247,(R Z1126 u94 94),(R u37 Z2284 37),Z3665⟩,⟨(R (R Z490 u66 66) u73 73),(R u27 Z1355 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3949⟩,⟨(R (R Z728 u31 31) u143 143),(R Z1791 u33 33),Z2783,Z4060⟩,⟨(R u50 Z871 50),Z2029,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),(R u50 Z871 50)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1177,(R u62 Z2339 62),Z3756⟩,⟨Z551,(R (R Z1472 u30 30) u157 157),(R u121 (R u113 Z2525 113) 121),Z3972⟩,⟨Z764,Z1860,Z2832,Z4109⟩,⟨Z924,(R u57 Z2074 57),Z3325,Z924⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1020,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3446⟩,⟨(R u71 Z367 71),Z1209,Z2383,(R Z3904 u26 26)⟩,⟨Z629,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2692,Z4002⟩,⟨Z794,(R u37 Z1911 37),(R Z2907 u128 128),Z4146⟩⟩,⟨⟨Z158,(R Z1075 u69 69),Z2260,Z3546⟩,⟨Z447,Z1231,Z2418,Z3930⟩,⟨(R Z699 u94 94),Z1727,(R u62 Z2755 62),(R Z4026 u26 26)⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1973 7) 37),(R u57 Z3123 57),(R u1 Z814 1)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u7 Z1132 7),(R u37 Z2291 37),Z3689⟩,⟨Z497,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2462,Z3955⟩,⟨(R u71 Z740 71),(R Z1817 u97 97),(R (R Z2805 u114 114) u126 126),Z4068⟩,⟨(R u50 Z883 50),Z2035,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u50 Z883 50)⟩⟩,⟨⟨(R u71 Z327 71),Z1187,(R u62 Z2343 62),Z3822⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1495 u89 89) u94 94) u125 125),(R u50 Z2560 50),Z3979⟩,⟨Z770,Z1868,Z2839,Z4115⟩,⟨Z940,Z2117,Z3353,Z940⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1034,(R (R Z2217 u105 105) u123 123),Z3472⟩,⟨Z386,Z1215,Z2389,Z3910⟩,⟨(R (R Z651 u69 69) u73 73),Z1649,Z2700,Z4008⟩,⟨Z798,(R u101 Z1934 101),(R Z2911 u128 128),Z4158⟩⟩,⟨⟨Z163,Z1089,(R Z2270 u124 124),Z3632⟩,⟨Z458,(R u57 Z1253 57),Z2430,Z3938⟩,⟨(R Z704 u94 94),(R Z1734 u33 33),(R u62 (R u50 Z2764 50) 62),(R Z4033 u26 26)⟩,⟨(R (R Z833 u49 49) u145 145),(R u101 (R u71 Z1999 71) 101),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),(R (R Z833 u49 49) u145 145)⟩⟩,⟨⟨(R u7 Z303 7),(R u7 Z1145 7),(R u101 Z2317 101),Z3701⟩,⟨(R u27 Z505 27),Z1437,Z2470,Z3961⟩,⟨(R u71 Z748 71),Z1825,Z2810,Z4072⟩,⟨Z895,Z2053,Z3317,Z895⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1194,(R u62 Z2348 62),Z3854⟩,⟨Z588,Z1581,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3984⟩,⟨Z774,(R u37 Z1876 37),Z2850,Z4124⟩,⟨(R Z969 u91 91),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3384,(R Z969 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z994 u28 28) u52 52) u148 148),(R Z2165 u105 105),Z3412⟩,⟨(R u7 Z341 7),Z1199,Z2362,Z3897⟩,⟨Z596,Z1594,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3991⟩,⟨Z780,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4133⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1054,(R (R Z2222 u105 105) u123 123),Z3500⟩,⟨(R u1 Z398 1),Z1222,Z2404,Z3921⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1657 u128 128),(R u101 Z2729 101),Z4016⟩,⟨Z803,(R u101 Z1939 101),(R u62 (R u57 Z3106 57) 62),Z803⟩⟩,⟨⟨Z187,Z1108,Z2276,Z3651⟩,⟨Z482,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2439,Z3944⟩,⟨(R u7 Z716 7),Z1773,(R u62 (R u50 Z2770 50) 62),Z4056⟩,⟨Z864,Z2025,(R (R (R Z3232 u59 59) u64 64) u191 191),Z864⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1169 71),Z2333,Z3753⟩,⟨(R (R Z545 u73 73) u91 91),(R (R (R Z1469 u30 30) u31 31) u157 157),(R Z2485 u128 128),Z3969⟩,⟨Z759,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2824,Z4105⟩,⟨(R u27 Z919 27),Z2059,Z3322,(R u27 Z919 27)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1017,Z2170,Z3427⟩,⟨(R Z360 u136 136),Z1203,Z2373,Z3901⟩,⟨(R Z621 u5 5),Z1606,Z2679,Z3998⟩,⟨Z788,(R u37 Z1908 37),Z2895,Z4140⟩⟩,⟨⟨Z155,Z1064,Z2254,Z3522⟩,⟨Z440,Z1226,Z2411,Z3925⟩,⟨Z685,(R u50 Z1724 50),(R u113 (R u101 Z2745 101) 113),(R Z4023 u26 26)⟩,⟨Z808,Z1958,(R u57 Z3116 57),Z808⟩⟩,⟨⟨(R Z270 u5 5),(R Z1127 u94 94),(R u37 Z2285 37),Z3666⟩,⟨Z493,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3951⟩,⟨(R u71 Z733 71),Z1799,Z2795,Z4061⟩,⟨Z876,Z2031,(R (R (R Z3237 u31 31) u59 59) u191 191),Z876⟩⟩,⟨⟨(R u71 Z319 71),Z1182,Z2340,Z3757⟩,⟨Z557,(R (R Z1473 u31 31) u157 157),(R u121 (R u113 Z2529 113) 121),Z3973⟩,⟨Z765,Z1861,Z2834,Z4110⟩,⟨(R u27 Z926 27),(R u57 Z2076 57),Z3327,(R u27 Z926 27)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1021,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3449⟩,⟨(R u71 Z368 71),Z1210,Z2385,Z3907⟩,⟨Z635,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2694 u114 114) u124 124),Z4005⟩,⟨Z795,(R u37 Z1913 37),Z2908,Z4148⟩⟩,⟨⟨Z159,Z1076,Z2262,Z3550⟩,⟨Z451,(R u57 (R u27 Z1248 27) 57),Z2420,Z3931⟩,⟨(R Z701 u94 94),(R u50 Z1728 50),(R u62 (R u50 Z2758 50) 62),(R Z4027 u26 26)⟩,⟨(R u1 Z819 1),(R u37 (R u7 Z1974 7) 37),(R u62 Z3166 62),(R u1 Z819 1)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u7 Z1135 7),(R Z2299 u173 173),Z3691⟩,⟨(R u27 Z499 27),Z1431,Z2463,Z3956⟩,⟨(R u71 Z742 71),Z1818,Z2806,Z4069⟩,⟨(R Z885 u26 26),Z2048,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z885 u26 26)⟩⟩,⟨⟨(R u71 Z328 71),Z1189,Z2344,Z3823⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3980⟩,⟨Z771,Z1869,Z2841,Z4116⟩,⟨Z947,Z2122,Z3359,Z947⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1046 u5 5),(R Z2218 u105 105),Z3475⟩,⟨(R u1 Z389 1),Z1217,Z2392,Z3915⟩,⟨Z652,(R Z1653 u94 94),(R u37 Z2703 37),Z4009⟩,⟨Z799,(R u101 Z1935 101),(R u57 Z2924 57),Z4161⟩⟩,⟨⟨Z164,(R (R Z1098 u30 30) u150 150),(R Z2272 u124 124),Z3633⟩,⟨(R Z461 u26 26),(R u57 Z1254 57),Z2432,Z3939⟩,⟨Z705,Z1749,(R u50 Z2765 50),Z4050⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z2000 71) 101),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),(R u65 Z843 65)⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1148 7),(R (R Z2325 u105 105) u125 125),Z3703⟩,⟨(R u27 Z509 27),(R (R Z1442 u91 91) u124 124),Z2479,(R Z3962 u26 26)⟩,⟨(R u71 Z749 71),Z1831,Z2811,Z4074⟩,⟨Z901,Z2054,Z3318,Z901⟩⟩,⟨⟨Z334,Z1195,(R u62 Z2349 62),Z3866⟩,⟨Z591,Z1582,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3987⟩,⟨Z775,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2855,Z4125⟩,⟨Z970,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3385,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R Z995 u28 28) u52 52) u148 148),(R (R Z2166 u105 105) u122 122),Z3415⟩,⟨(R u7 Z342 7),Z1200,Z2366,Z3898⟩,⟨Z597,Z1595,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3992⟩,⟨Z782,Z1905,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4135⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1056,Z2250,Z3501⟩,⟨(R u1 Z401 1),Z1223,Z2406,Z3922⟩,⟨Z680,(R (R Z1658 u94 94) u128 128),(R u101 Z2736 101),(R Z4018 u26 26)⟩,⟨Z804,(R u101 Z1940 101),(R u62 (R u57 Z3110 57) 62),Z804⟩⟩,⟨⟨(R Z190 u66 66),(R Z1123 u94 94),(R u37 Z2278 37),Z3661⟩,⟨Z485,(R (R Z1338 u89 89) u122 122),Z2444,Z3945⟩,⟨(R u7 Z720 7),(R Z1787 u33 33),(R u62 (R u50 Z2771 50) 62),Z4057⟩,⟨Z865,Z2026,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),Z865⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1171 71),(R u62 Z2335 62),Z3754⟩,⟨Z546,(R (R (R Z1470 u30 30) u31 31) u157 157),(R Z2486 u128 128),Z3970⟩,⟨Z761,Z1850,Z2829,Z4106⟩,⟨Z921,(R u57 Z2067 57),Z3323,Z921⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1018,Z2181,Z3443⟩,⟨(R u71 Z362 71),Z1205,(R Z2376 u126 126),Z3902⟩,⟨(R Z623 u5 5),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2680,(R Z3999 u26 26)⟩,⟨Z790,(R u37 Z1909 37),Z2904,Z4142⟩⟩,⟨⟨Z156,Z1067,Z2256,Z3524⟩,⟨Z441,Z1227,Z2414,Z3926⟩,⟨Z687,Z1725,Z2753,(R Z4024 u26 26)⟩,⟨Z809,(R u37 (R u7 Z1962 7) 37),(R u57 Z3117 57),Z809⟩⟩,⟨⟨Z287,(R Z1128 u94 94),(R u37 Z2287 37),Z3668⟩,⟨Z494,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3952⟩,⟨(R u71 Z736 71),(R Z1813 u97 97),(R (R Z2801 u114 114) u126 126),Z4064⟩,⟨(R u50 Z877 50),Z2033,Z3257,(R u50 Z877 50)⟩⟩,⟨⟨(R u71 Z320 71),Z1183,(R u62 Z2341 62),Z3820⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1487,(R u121 (R u113 Z2532 113) 121),Z3975⟩,⟨Z768,Z1865,Z2836,Z4113⟩,⟨(R u27 Z932 27),(R u57 Z2080 57),Z3328,(R u27 Z932 27)⟩⟩⟩,⟨⟨⟨Z88,Z1022,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3469⟩,⟨(R u71 Z369 71),Z1212,Z2386,Z3908⟩,⟨(R (R Z646 u69 69) u73 73),Z1637,(R (R Z2695 u114 114) u124 124),Z4006⟩,⟨Z796,(R u101 Z1932 101),(R Z2909 u128 128),Z4149⟩⟩,⟨⟨Z160,Z1080,Z2264,Z3551⟩,⟨Z453,(R u57 (R u27 Z1250 27) 57),Z2424,Z3932⟩,⟨(R Z702 u94 94),(R u50 Z1729 50),(R u50 Z2760 50),(R Z4029 u26 26)⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1988 71) 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u1 Z823 1)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u7 Z1139 7),(R u101 Z2304 101),Z3694⟩,⟨Z500,Z1432,Z2465,Z3959⟩,⟨(R u71 Z745 71),Z1819,Z2807,Z4070⟩,⟨Z891,Z2051,(R (R Z3262 u123 123) u128 128),Z891⟩⟩,⟨⟨(R u71 Z330 71),Z1191,(R u62 Z2345 62),Z3824⟩,⟨Z573,(R (R Z1497 u94 94) u125 125),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R Z3981 u26 26)⟩,⟨Z772,Z1870,Z2843,Z4118⟩,⟨Z956,Z2126,Z3372,Z956⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1049 u5 5),(R (R Z2219 u105 105) u123 123),Z3491⟩,⟨(R u1 Z392 1),Z1219,Z2394,Z3916⟩,⟨Z656,(R (R Z1654 u94 94) u128 128),(R u37 Z2710 37),Z4010⟩,⟨Z800,(R u101 Z1936 101),(R u57 Z2925 57),Z4164⟩⟩,⟨⟨Z184,(R Z1099 u150 150),(R Z2273 u124 124),Z3635⟩,⟨(R Z465 u26 26),Z1328,Z2434,Z3940⟩,⟨(R u7 Z707 7),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u50 Z2766 50),Z4053⟩,⟨(R u113 (R u65 Z847 65) 113),Z2011,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),(R u113 (R u65 Z847 65) 113)⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1163 71),Z2329,Z3745⟩,⟨(R u27 Z512 27),(R (R Z1444 u91 91) u124 124),(R Z2482 u128 128),Z3964⟩,⟨(R u71 Z751 71),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2813,Z4075⟩,⟨(R (R Z913 u66 66) u114 114),Z2055,Z3319,(R (R Z913 u66 66) u114 114)⟩⟩,⟨⟨(R u7 Z336 7),Z1196,Z2351,Z3868⟩,⟨Z593,Z1583,Z2594,Z3988⟩,⟨Z776,(R u101 Z1891 101),Z2858,Z4130⟩,⟨Z973,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3386,Z973⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287748 ok2287748)
