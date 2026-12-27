import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2469819 : Store4 := (node (node (node (node (node (lf 286739) (lf 1417261) (lf 48934106505241) (lf 141304224555201)) (node (lf 1695903) (lf 12685041819) (lf 141302345490649) (lf 3195211)) (node (lf 120407060603027) (lf 178127595208773) (lf 7047258185) (lf 109961632350236)) (node (lf 106113677861009) (lf 1695823) (lf 140203773452463) (lf 15302516836))) (node (node (lf 1237127) (lf 7449485359) (lf 6376104027) (lf 3211529)) (node (lf 11879587985) (lf 139101174472877) (lf 13060772241828668530722) (lf 3277151)) (node (lf 2214846487) (lf 7896134315035445444742) (lf 7315742819) (lf 123156577386536)) (node (lf 335907) (lf 5436416017) (lf 2023651) (lf 126459138850916))) (node (node (lf 110512261111941) (lf 1450033) (lf 68725718491165) (lf 3227927)) (node (lf 1237015) (lf 140200686117023) (lf 129757741859012) (lf 10470088732)) (node (lf 14966841503) (lf 8560262142083443769540) (lf 7315693645) (lf 13087801408)) (node (lf 96218610196643) (lf 14698602707) (lf 13946306041455445885018) (lf 96218610196643))) (node (node (lf 95118293049477) (lf 106114751783085) (lf 140202833862871) (lf 3211569)) (node (lf 5972893719) (lf 141300197695649) (lf 8781695141208057757862) (lf 94568200896536)) (node (lf 53330676293649) (lf 1925315) (lf 1135037413930598604) (lf 15436636262)) (node (lf 1044936280432255142) (lf 396364601467912214) (lf 69827176546398) (lf 1044936280432255142)))) (node (node (node (lf 1335429) (lf 97318390292621) (lf 6510288921) (lf 141304157438144)) (node (lf 2214731785) (lf 104466222563498) (lf 1153045214564909264) (lf 3342667)) (node (lf 981871590655615122) (lf 13490495621) (lf 860201) (lf 123155772080156)) (node (lf 8264866511433774596240) (lf 909391) (lf 7449976913) (lf 16913129596))) (node (node (lf 22541666230281) (lf 7449468967) (lf 8255168603) (lf 3195149)) (node (lf 1204243) (lf 4362592303) (lf 15772475619) (lf 3195245)) (node (lf 4228112407) (lf 44535120453641) (lf 16040960235) (lf 139649252048936)) (node (lf 827433) (lf 123709085556881) (lf 1859763) (lf 139653412798566))) (node (node (lf 110512261243017) (lf 3288719401) (lf 53332690034775) (lf 3178785)) (node (lf 5838659603) (lf 35738356162593) (lf 57731273252903) (lf 1597575)) (node (lf 53328528793629) (lf 647245) (lf 7315497005) (lf 117660629778496)) (node (lf 1035923583015338118) (lf 14497235140) (lf 8389607532) (lf 1035923583015338118))) (node (node (lf 918828891648401540) (lf 106114751766673) (lf 140202699612319) (lf 3244351)) (node (lf 119307817394327) (lf 9445602264933595545760) (lf 1908841) (lf 10201194520)) (node (lf 88521357631641) (lf 6241787981) (lf 1135037413527748780) (lf 13893173320)) (node (lf 1400875) (lf 122609976631495) (lf 141304358953151) (lf 1400875)))) (node (node (node (lf 1335443) (lf 1062952877965025450) (lf 14564384921) (lf 3227907)) (node (lf 5436088337) (lf 104465551409306) (lf 9445746397715736690848) (lf 3277139)) (node (lf 88521223397517) (lf 15369543813) (lf 128108608659625) (lf 139648446742556)) (node (lf 319523) (lf 1958095) (lf 60480388137008) (lf 125358687682646))) (node (node (lf 1188972293469110281) (lf 16040468655) (lf 14698569883) (lf 3260687)) (node (lf 10403111059) (lf 69823350956063) (lf 7315693667) (lf 3285391)) (node (lf 10805829787) (lf 3837319124235667931144) (lf 1071986469458690218) (lf 11543371820)) (node (lf 2751782947) (lf 1008921229322190992) (lf 17114783959) (lf 2751782947))) (node (node (lf 1155085) (lf 4362477613) (lf 69825498701855) (lf 3309861)) (node (lf 118207768879251) (lf 4362469408) (lf 495453140528414790) (lf 14362402902)) (node (lf 35736342732825) (lf 1486246157188972620) (lf 110016824868412175078228012) (lf 138551351017536)) (node (lf 7046766631) (lf 1769668) (lf 17181941996) (lf 7046766631))) (node (node (lf 1216014783430770704) (lf 4228177943) (lf 9371950412022486253726) (lf 3178821)) (node (lf 972878684850667656) (lf 1614019) (lf 57731273498665) (lf 125354526933016)) (node (lf 123705863954585) (lf 7315497029) (lf 8523735143) (lf 126457259802696)) (node (lf 11611234467) (lf 9076770979996205891734) (lf 1153061708850118878) (lf 11611234467)))) (node (node (node (lf 13221568645) (lf 1062952877965025420) (lf 14564270233) (lf 3293443)) (node (lf 10805715085) (lf 12684992669) (lf 7181475939) (lf 3293533)) (node (lf 846764701413228684) (lf 1468220762757857351) (lf 128108541313192) (lf 109962437656616)) (node (lf 12013854883) (lf 6510223437) (lf 1007715) (lf 125359358771296))) (node (node (lf 92918464454789) (lf 12819226791) (lf 68725718605853) (lf 3195157)) (node (lf 204819) (lf 12953575599) (lf 130307766132933) (lf 3187075)) (node (lf 10671579287) (lf 119310502125765) (lf 7315742765) (lf 125355869110316)) (node (lf 3154436131) (lf 1522266157846519826) (lf 8389615723) (lf 3154436131))) (node (node (lf 86321394720901) (lf 3288670225) (lf 105785658228184424664121374) (lf 3309863)) (node (lf 963857191810515078) (lf 141300197744801) (lf 135805726957799) (lf 16912539772)) (node (lf 53330676293661) (lf 1925325) (lf 139104127590605) (lf 1695939)) (node (lf 101716168335497) (lf 47834326425623) (lf 140754468831420) (lf 101716168335497))) (node (node (lf 1695889) (lf 106115288604825) (lf 436900847076180048) (lf 3211591)) (node (lf 87421711769747) (lf 1613893) (lf 7047274569) (lf 92369446043676)) (node (lf 123705863938201) (lf 15906513101) (lf 69826438291503) (lf 14362992726)) (node (lf 129204361715875) (lf 53332287348809) (lf 1148553160883421374) (lf 129204361715875))))) (node (node (node (node (lf 17314365458) (lf 3288702989) (lf 5973401625) (lf 141304291885280)) (node (lf 1695919) (lf 12819259547) (lf 123710025179297) (lf 3244363)) (node (lf 14698127515) (lf 13758963909) (lf 7047258153) (lf 10469629980)) (node (lf 123705863905425) (lf 663631) (lf 1076488969238724782) (lf 15435874383))) (node (node (lf 1368199) (lf 3154468903) (lf 6241869907) (lf 3227913)) (node (lf 14027071633) (lf 139101174472861) (lf 15504023779) (lf 3318163)) (node (lf 4228128799) (lf 8486430125394151096454) (lf 7449960547) (lf 125355600674856)) (node (lf 368675) (lf 6510223377) (lf 2023635) (lf 138553766936676))) (node (node (lf 92919001391241) (lf 35737416622125) (lf 12839366271999406604316) (lf 3277079)) (node (lf 1677910035) (lf 17114325167) (lf 129757943210180) (lf 11275395112)) (node (lf 8191210140627843104918) (lf 7969930299079227113608) (lf 7315693613) (lf 109964048269376)) (node (lf 127004935774371) (lf 14430134419) (lf 2072701) (lf 127004935774371))) (node (node (lf 112710479093893) (lf 106114751783081) (lf 140202833862815) (lf 3244337)) (node (lf 18143619768329) (lf 141300197630113) (lf 9076843046387410583718) (lf 105563317338136)) (node (lf 87045020344130017658339344) (lf 1925339) (lf 1135037413930598572) (lf 16913031292)) (node (lf 1044931881915957384) (lf 423386749323493398) (lf 69827176546366) (lf 1044931881915957384)))) (node (node (node (lf 1597573) (lf 130303739125901) (lf 5973286937) (lf 3162371)) (node (lf 3288473609) (lf 104466222563482) (lf 1013431976446263456) (lf 3244369)) (node (lf 1286173) (lf 125907571875973) (lf 7047028777) (lf 125354795368476)) (node (lf 8265006124671624773776) (lf 1712335) (lf 7449976881) (lf 17046683727))) (node (node (lf 40133852274697) (lf 7449600047) (lf 6376087579) (lf 3162383)) (node (lf 188435) (lf 4362592287) (lf 15504007331) (lf 3244397)) (node (lf 6375596055) (lf 3837319128084159971396) (lf 15906726115) (lf 105564659515436)) (node (lf 827437) (lf 123709085524113) (lf 1728691) (lf 139654889193596))) (node (node (lf 7379382255801213173892) (lf 4362477615) (lf 69825498701915) (lf 3178789)) (node (lf 5838725143) (lf 4362584112) (lf 61029808365639) (lf 13422878792)) (node (lf 35736342749209) (lf 745549) (lf 68726792429645) (lf 123158187999296)) (node (lf 1384489) (lf 1769682) (lf 8389607516) (lf 1384489))) (node (node (lf 918828892453707908) (lf 106114751733905) (lf 140202699579551) (lf 3277119)) (node (lf 828750302635278472) (lf 9445602264933595480224) (lf 7047274597) (lf 13892780056)) (node (lf 106113677910173) (lf 7315529805) (lf 1957999) (lf 117661166649416)) (node (lf 1342097980676988962) (lf 9076798002144061571270) (lf 141304358887647) (lf 1342097980676988962)))) (node (node (node (lf 1597587) (lf 1062946280693907596) (lf 119311441666201) (lf 3252619)) (node (lf 5436219409) (lf 12953559213) (lf 1153045214162190496) (lf 3178845)) (node (lf 846764701413228684) (lf 8412634141899923931268) (lf 128108608430249) (lf 94569274638376)) (node (lf 352291) (lf 1712209) (lf 60480387940400) (lf 126458199326806))) (node (node (lf 1188989885655154697) (lf 11745452199) (lf 122060489244826) (lf 3293455)) (node (lf 12013723795) (lf 8523341871) (lf 7315693637) (lf 3309935)) (node (lf 10805829783) (lf 3837319128084159971336) (lf 1941613) (lf 13892943916)) (node (lf 3154452519) (lf 1728595) (lf 16577781975) (lf 3154452519))) (node (node (lf 24740957921293) (lf 3288702993) (lf 69825364451415) (lf 3326245)) (node (lf 118208171548823) (lf 106115691421857) (lf 495453140528414758) (lf 15033491552)) (node (lf 53328528777241) (lf 1695949) (lf 139104127639781) (lf 139650862661696)) (node (lf 3288670217) (lf 1761367) (lf 140754468831420) (lf 3288670217))) (node (node (lf 1187975) (lf 507942) (lf 1843297) (lf 3195205)) (node (lf 7969822190145161576584) (lf 1630403) (lf 860263) (lf 126454038577176)) (node (lf 123708011454623) (lf 7315628109) (lf 7449927727) (lf 138551887888456)) (node (lf 129204227498147) (lf 9076798002144061472918) (lf 1153061708850118846) (lf 129204227498147)))) (node (node (node (lf 13221601413) (lf 1433647) (lf 123709622395033) (lf 3326211)) (node (lf 10805715081) (lf 16980091053) (lf 6778806307) (lf 3342685)) (node (lf 103364630364300) (lf 1468229558850879559) (lf 128108407095464) (lf 11274936360)) (node (lf 12013887651) (lf 5436448785) (lf 1007699) (lf 126458870415456))) (node (node (lf 110510650499205) (lf 16040452263) (lf 68725987057741) (lf 3227925)) (node (lf 237587) (lf 12953575583) (lf 1062977070778040516) (lf 3219847)) (node (lf 12819095707) (lf 114912455598217) (lf 68726792478821) (lf 126455380754476)) (node (lf 6912532515) (lf 1761491) (lf 8389615707) (lf 6912532515))) (node (node (lf 95117487743109) (lf 4362477585) (lf 105785658223678075989245982) (lf 3326247)) (node (lf 1253401) (lf 106115557171361) (lf 131407277777095) (lf 17046757502)) (node (lf 35736342700049) (lf 1794255) (lf 139104127590573) (lf 14362894422)) (node (lf 128105521160359) (lf 52232641372183) (lf 2089087) (lf 128105521160359))) (node (node (lf 1302663) (lf 12886417576) (lf 436900847076180000) (lf 3227975)) (node (lf 10671595675) (lf 55530505183301) (lf 7047274537) (lf 94568469331996)) (node (lf 106113677893777) (lf 15906480325) (lf 110621361574202983892762670) (lf 15033172047)) (node (lf 15772016811) (lf 6510288983) (lf 141304359002337) (lf 15772016811))))) (node (node (node (node (lf 1106053) (lf 7315267629) (lf 6510288969) (lf 141304291885248)) (node (lf 927837191354318982) (lf 12819194011) (lf 141302345490593) (lf 3260747)) (node (lf 10671579283) (lf 125907840344261) (lf 7047258185) (lf 13892812828)) (node (lf 123708011454617) (lf 647239) (lf 1144045712696787118) (lf 15436734566))) (node (node (lf 1630343) (lf 4228243499) (lf 8255152219) (lf 3326217)) (node (lf 14027202705) (lf 139100905906333) (lf 15772459235) (lf 3342687)) (node (lf 6375612447) (lf 8486466157489704943750) (lf 8255299691) (lf 126455112319016)) (node (lf 827427) (lf 101553310987325458780586000) (lf 2023603) (lf 139653278580836))) (node (node (lf 110511187435657) (lf 3288719405) (lf 12839492372788972978204) (lf 3244315)) (node (lf 2080579607) (lf 17114325151) (lf 1892455) (lf 11543830572)) (node (lf 1318945) (lf 8560226109437932765320) (lf 8389501005) (lf 12885549120)) (node (lf 127005338443943) (lf 14698569875) (lf 68727732019293) (lf 127005338443943))) (node (node (lf 112711552966797) (lf 106114751766697) (lf 140202699612375) (lf 3326257)) (node (lf 2214797321) (lf 7121298999747529801888) (lf 9076870068535266164902) (lf 13087473688)) (node (lf 87046200935750735069642768) (lf 1053962173398220994) (lf 1067481769849749676) (lf 17047249022)) (node (lf 1044936279962468488) (lf 423386199232135190) (lf 69827176415294) (lf 1044936279962468488)))) (node (node (node (lf 1204359) (lf 130304007577741) (lf 15101272279) (lf 3187075)) (node (lf 5435957257) (lf 104466222497946) (lf 1153045214564909216) (lf 3342673)) (node (lf 6241394717) (lf 15369609413) (lf 7047028777) (lf 126454307012636)) (node (lf 8265006124671624741008) (lf 1695943) (lf 7315529777) (lf 17047347326))) (node (node (lf 40134926016521) (lf 11879702695) (lf 14967070931) (lf 3211535)) (node (lf 679955) (lf 8523358271) (lf 15772442787) (lf 3211631)) (node (lf 6375858207) (lf 3246987285079943315464) (lf 15906726059) (lf 13087637548)) (node (lf 1315106069726691362) (lf 1008921229322191048) (lf 135255098540210) (lf 1315106069726691362))) (node (node (lf 7379454313395251101828) (lf 3288703017) (lf 69825498701911) (lf 3195173)) (node (lf 10256777031044749778962) (lf 4362584096) (lf 61029808365607) (lf 1105999)) (node (lf 53328528793625) (lf 745551) (lf 68726792429613) (lf 125357211287616)) (node (lf 3288670247) (lf 14497235140) (lf 8389492828) (lf 3288670247))) (node (node (lf 253969) (lf 1466531) (lf 8265145767599913156766) (lf 3309887)) (node (lf 972865490711134344) (lf 9445602264933327044768) (lf 7047274597) (lf 117657945423896)) (node (lf 123705863954589) (lf 5436448781) (lf 7449960551) (lf 123158724870216)) (node (lf 11745468587) (lf 8191327264458147414166) (lf 141304358756543) (lf 11745468587)))) (node (node (node (lf 1597603) (lf 8707709976289488486540) (lf 15101272265) (lf 3260675)) (node (lf 2951695242168969035784) (lf 12953559197) (lf 1859683) (lf 3195229)) (node (lf 87971467575436) (lf 1630279) (lf 128108474212521) (lf 105564391079976)) (node (lf 811043) (lf 53331750395977) (lf 60480119504944) (lf 138552827412566))) (node (node (lf 1188989886728896521) (lf 12819226795) (lf 68725987057755) (lf 3326223)) (node (lf 12013756563) (lf 8523341855) (lf 486445941139456068) (lf 3342703)) (node (lf 12819112095) (lf 3837319128084159954952) (lf 7315742821) (lf 117659287601196)) (node (lf 56628003282983) (lf 6107619411) (lf 139654554501334) (lf 56628003282983))) (node (node (lf 1207006483456327693) (lf 35737416572945) (lf 69825364418591) (lf 3211559)) (node (lf 711652314142883974) (lf 141300197744825) (lf 468430992672604198) (lf 15301927012)) (node (lf 35736342732817) (lf 1679555) (lf 130307900350637) (lf 13423370312)) (node (lf 468400752277372936) (lf 52232641470535) (lf 17181941948) (lf 468400752277372936))) (node (node (lf 1302673) (lf 507926) (lf 53332690051153) (lf 3227973)) (node (lf 972878685320454280) (lf 1728707) (lf 7047274569) (lf 138548666662936)) (node (lf 88521223381137) (lf 6241755149) (lf 8523735087) (lf 139651399532616)) (node (lf 15772000427) (lf 9076798001593970114710) (lf 1153061708849987774) (lf 15772000427)))) (node (node (node (lf 107761535877253) (lf 3288719399) (lf 1008925627905540248) (lf 3350935)) (node (lf 11879456905) (lf 16980091037) (lf 7181492323) (lf 3211615)) (node (lf 103364831715468) (lf 1468229559387799623) (lf 1925227) (lf 13892911144)) (node (lf 15235113123) (lf 6510223433) (lf 811091) (lf 138553498501216))) (node (node (lf 92919001325701) (lf 16040583343) (lf 53332555702301) (lf 3326229)) (node (lf 237593) (lf 17114341567) (lf 129757943210210) (lf 3309947)) (node (lf 14966579355) (lf 128107668906181) (lf 68726792478765) (lf 138550008840236)) (node (lf 6912598055) (lf 1794259) (lf 8523833451) (lf 6912598055))) (node (node (lf 95118293082253) (lf 91880723694654925561987088) (lf 123710025195735) (lf 3195179)) (node (lf 2214797335) (lf 141300197728441) (lf 9076870068535266394310) (lf 85772107743256)) (node (lf 53328528744465) (lf 1925327) (lf 130307497500845) (lf 15033983072)) (node (lf 128104984289417) (lf 423386749323591750) (lf 69827243663423) (lf 128104984289417))) (node (node (lf 1433735) (lf 12886417560) (lf 436900846807679008) (lf 3342663)) (node (lf 120407194837147) (lf 178125984563269) (lf 57731273269289) (lf 105563585773596)) (node (lf 123705863938193) (lf 13758931085) (lf 140203773485287) (lf 15034081376)) (node (lf 15771984035) (lf 53332287348761) (lf 141304359002305) (lf 15771984035))))) (node (node (node (node (lf 1204357) (lf 486415151055323148) (lf 53332287234073) (lf 141304291655872)) (node (lf 1187857) (lf 12013887643) (lf 141302345441441) (lf 3293515)) (node (lf 14698111123) (lf 15369576645) (lf 860233) (lf 117658213859356)) (node (lf 123708011454609) (lf 778319) (lf 1144045712428351662) (lf 16912449615))) (node (node (lf 1122313) (lf 4228243495) (lf 6376087635) (lf 3178765)) (node (lf 7674638256168252833928) (lf 1564735) (lf 15369789603) (lf 3342691)) (node (lf 2080595991) (lf 1646665) (lf 4501501009324950700074) (lf 138549740404776)) (node (lf 368681) (lf 123709085556937) (lf 1859795) (lf 138553901154406))) (node (node (lf 110512261177481) (lf 35737416622121) (lf 1826911) (lf 3277083)) (node (lf 5838675991) (lf 1581121) (lf 61029942616135) (lf 12886007872)) (node (lf 35736342749213) (lf 8560262138234951729288) (lf 8389500973) (lf 13893107776)) (node (lf 783718705347707014) (lf 14564352197) (lf 68727664902236) (lf 783718705347707014))) (node (node (lf 918820095555379332) (lf 97318390276241) (lf 122610245099679) (lf 3211583)) (node (lf 396334361072549896) (lf 9445602264933595545776) (lf 9076870067985174806694) (lf 109961363914776)) (node (lf 87046201075363972919820304) (lf 5436448837) (lf 1135037413930401964) (lf 13422420040)) (node (lf 1044936280432255112) (lf 122610110881991) (lf 69826371108926) (lf 1044936280432255112)))) (node (node (node (lf 1335431) (lf 846773498580123788) (lf 14564384969) (lf 3195139)) (node (lf 3288604689) (lf 103366039781530) (lf 1153045214564843680) (lf 3227987)) (node (lf 414348759850500108) (lf 13758931077) (lf 128108608659657) (lf 138548935098396)) (node (lf 1335331) (lf 1827023) (lf 60480388137040) (lf 123159664394326))) (node (node (lf 40134926082057) (lf 12819243183) (lf 14967070875) (lf 3244303)) (node (lf 5570224147) (lf 69823350956079) (lf 1876069) (lf 3244399)) (node (lf 3468267126628559306774) (lf 3837283095438648967176) (lf 16040943787) (lf 109962706092076)) (node (lf 1368103) (lf 941365585509941392) (lf 17114783975) (lf 1368103))) (node (node (lf 7379454317793767399558) (lf 35737416605713) (lf 53332690001951) (lf 3227941)) (node (lf 87421443301523) (lf 35738289045536) (lf 61029808136231) (lf 1695879)) (node (lf 53330676293663) (lf 876623) (lf 68726792233005) (lf 126456722931776)) (node (lf 2751782921) (lf 1720516) (lf 141304224653501) (lf 2751782921))) (node (node (lf 385041) (lf 1466515) (lf 9371954918371161129118) (lf 3350935)) (node (lf 972878685320454294) (lf 9445602263833815416992) (lf 57731273498697) (lf 123155503644696)) (node (lf 106113677910169) (lf 6241755205) (lf 8523735147) (lf 125357748158536)) (node (lf 129204361732267) (lf 9076798002144061571222) (lf 140203773386943) (lf 129204361732267)))) (node (node (node (lf 873787397950718084) (lf 1062952877763674252) (lf 15101272217) (lf 3285391)) (node (lf 9731940489) (lf 16980123837) (lf 6913040483) (lf 3277149)) (node (lf 103364831715482) (lf 56630687899719) (lf 128108541542600) (lf 13087604776)) (node (lf 11476983971) (lf 5436448841) (lf 59380607877168) (lf 139652339056726))) (node (node (lf 1188989886728962057) (lf 16040452267) (lf 53332555816989) (lf 3178773)) (node (lf 945853788618670227) (lf 11732696719620923834398) (lf 130307497681093) (lf 3252619)) (node (lf 14966595743) (lf 114912455614661) (lf 8389501035) (lf 123156845821996)) (node (lf 6912548903) (lf 5839151123) (lf 8523849851) (lf 6912548903))) (node (node (lf 1207006484530069517) (lf 4362477609) (lf 105784551419033653416149022) (lf 3227943)) (node (lf 963857191877664902) (lf 141300197744817) (lf 495453140528185382) (lf 15436144742)) (node (lf 53328528777233) (lf 1794253) (lf 139104127639725) (lf 1597519)) (node (lf 128104984289447) (lf 52232641470487) (lf 16980476092) (lf 128104984289447))) (node (node (lf 1433745) (lf 311318) (lf 53332555735073) (lf 3342661)) (node (lf 1270064574955216914) (lf 1859779) (lf 7047274537) (lf 139648178307096)) (node (lf 106113677893785) (lf 14027432133) (lf 69826438324327) (lf 14362001487)) (node (lf 11745452195) (lf 1777753) (lf 1153061708313116862) (lf 11745452195)))) (node (node (node (lf 1122439) (lf 4228259887) (lf 1794139) (lf 3178761)) (node (lf 14026940553) (lf 106115557073053) (lf 6913024035) (lf 3244383)) (node (lf 1302559) (lf 127008023060679) (lf 7449976939) (lf 117659019165736)) (node (lf 1017911383730471075) (lf 53331750363153) (lf 8188084306) (lf 139653010145376))) (node (node (lf 110511187370117) (lf 8781505959783715651750) (lf 68725987057693) (lf 3211543)) (node (lf 151734483877906) (lf 140200686117039) (lf 127558718603460) (lf 10201653272)) (node (lf 14966579351) (lf 128107668906121) (lf 8389501029) (lf 139649520484396)) (node (lf 10847144907794660253730) (lf 1728659) (lf 8523833435) (lf 10847144907794660253730))) (node (node (lf 112711552868493) (lf 97318524526761) (lf 140202833862875) (lf 3178801)) (node (lf 1677910025) (lf 106115288670369) (lf 9076870068535266394278) (lf 92369177608216)) (node (lf 53330676293657) (lf 1794243) (lf 139104127393965) (lf 15302418532)) (node (lf 828759099802173576) (lf 423386749323591702) (lf 69826438225983) (lf 828759099802173576))) (node (node (lf 1433759) (lf 12416516248) (lf 436899747296051232) (lf 3162443)) (node (lf 10537361555) (lf 178127595176005) (lf 860261) (lf 13087506460)) (node (lf 123708011454621) (lf 15906480269) (lf 140203773485231) (lf 15301640271)) (node (lf 1053937981860438178) (lf 5973401673) (lf 141304358772929) (lf 1053937981860438178))))))
set_option maxRecDepth 524288 in
private def p2469819 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a351c717002d1a6639680168d2b1d5400b46918eb2005a337c757002d0d7e1af801685e70bcc00b42f585ea005a1aac355002d0bc6178801685ef0bdc00b46658cde199232dc66f0cb5194e33786528c7b19bc31e46258cde18921a8c6a306a101c6351807080071a8c001468f8d461a6230ac6b10c290ee635b83b88caf1adc32b464f8d6e193a320c6b70c8118ee35b863a8cf71adc33d46818d761a02307c6bb0c1d1a1e35d86a88ce71aec34a46398d7619ca319c6bb0c7118a635d86288c571ae431545c18d7a1702250c6a709410ee634783b88c5f1a441dc43518d0e0d42038c63300e118ae31580708c3318bc03840038c32000a30ac6150005237e12b88de90930e44424482f810220ba490c3bd086500fe20c803e90e7155c439484d85e621322bdc3890af5116e1c3845a88af0e1c22b4459870e11621d2c383074919fe1c8867e809b007c026404b803e012a027c01f009d0ebe1c583ae87630e2c1d843ad87160eb206cc02101b1035601080d481af008406b47d384661f4a2c1c3910b05071e01181c68393008c0e4446f871e11ba189c2f1062516161c885848b0f0e442c34471871e11c2236c38f08d90c96179832486430bcc190432385e60c8a45ec237117921161c788448fd700843f54907871e0e2c483491f8bfe235248ec3ab0109246e24b84d292330fd43bc49178bfe0bb248ac5ff1227118424646318c6201c2488c56b0bf1243e0638276921b1684260490b838a08fa307c60f00052426049865e920f122c3be49058ae2178a481c12508f1240622385f8901f0284407460b800606b430586b90c9523fe133808491fb030447dc1af04ed23e60f8828891ef07cc0cf48f58b4e14c2479c1f5051123c601e80ea833306642d648ef8b4a0a22476c10905152386470827491d7115422987f491d315ac2c746498c9201c2473c5b10bf1058e03881630c9318ac35c864891cb15f42f94491871e0e2c24843f3836e15c426b43ed87da168c1f948e3843214b4107464d835a195435d864c91c3030407748df84920964436c2b710da01c2318c6b10c61237613883e091b709fc17248d983521ce246bc44d1169235614982bd05d5234e29f85cc91a313cc2838770919f06ac466c1a70e45232e15e85f691931b0c28686ca901b09ac40648c78086029a0ebc1d705c923161ce85969187151c2e648c18b6e172a45fc0c1088e0fba45ec52f03fd22ee0f8820e917307c40cf48b7876a11241ee48b58b6e1792459c05d02ea0472458c6b90c16000a457c2fd0ceb1adc33a48ad843a1642311c6b70c4522ae27a8317065522a61e783d107761072453c43f0b951a263448350914b14cc2eb48a38776228620783ca913f10541e8489d873e0cca44dc5a709cd226606280c30c25225e1ce8334912b111c1fa4893818e09d2448c31709a9223e13482610109197e12e865f00e12236203887e91170944168462d8c5a01c2444c2511105221e18b8885892e134243cc55f10f1220e0ac82d091030df4260487f873a11fa341c68306a121f60a882cc90f7144425e46858d2e185e1a886170d0921e6032821890ef06dc26a48758606103c1e44873853607d410b48718a160e74199486f8a220782436c6310d6219aa435c53f0b9121a605080848c6f000c05f860b0d7218da433c3bd079d219625183070a1e12fa431c5070e01218618884be90bf0af42f9485d877a0f2242dc2ad0bc9216615682cc90af16dc2e3403f807e0c241a3467f814208c4042460d8c1a19fc1a848558ae211342f3485384ea09cc06481bd0376184a428c25b109f0e8c2cb484d864a144c190484b8b6e1722424c5290b0a08f411b8288908f147c29184b4908b04f4217846e90870cc4046832a9033061440c4841860e12ea41fc5710b1d20f62fe85d28d031a041a847cd85861f3241dc4610b6217d241cc1f1051d20de153828a906b0eec1e5483382f203b2408c2b9102120c622685e4905f04c4411c28b051e04d4411482d8b4e0f2a415c3a7092520a615185d4904f1c2438787110bf61752412c2bf05820212411c2350109208625184ba903f156c25e481d86f6174240dc31f0b660fc240cc60105dd205e18384be902b005c17882f3068d204e107821106fe019a408c2bb0109203e117813501092036131808490170af41454809877a0f2a403c18501d920162d383cc900716c41f748018a2a078a3ffc41901e1197635d865c8ffb17ec3a547fb8e9a06143cc47f9827a04223fbc5730ada1fd603883510c5a1aec34047f38b4e0f1c25f47f1855a0b2a3f7c3bb07e11fb602882188fd704e405880d48fd3054416847e787760fba3f2c3bd0b591f8e29985d28fc306dc26947df88061daa3eec3bb07d51f6e1df83ca8fb3009c07347d780e200d431586b90c3d18d633e861d80e2187431a47d5887e11ea3e9c19703911f461dd83f48f9f057c16647cd858a02123e5c15905991f261e285ac8c27000c038860f0d7618b2308c0030c2618423e3c0c104e91f1600183510c221adc34147c3808603aa3e0c5330b91186e001861d0c35197e31586b90cbd1efe0be816d01090d861b080168f7b06dc13943fd818e0ff41f047bb837a15cc26947b981960aac13a47b7873210f423f47b5886e112423d47b387f6102437647b1860e0f223d7c4ff09e61e823d6c2510595) (q (ReplayFast.packedGroup 6 0x69405d872c94a716bc53d44398872294a40cc2790542099440c4a81886e112c23c4a7f916219c417e4a7d8a7e212a53dc581057e17ca53cc0f5026603c253bc21f08fe11ec049812d0c3129d6154861894e7088410e84d2865f0cd419783ff063929be0d28a6e94e306943084a6f8176183a536c17b02d60212535c08b011a165a522ca450b9129a606483170c22065426a4a67811a022423e4a6593ae0f72531c1a31485253e155894f086a10ec51e4a618b7214f42e4494f8b9617342dd894e80ef01dc0254a5f84b6253e2a2894e94bb05740734a5b836606c430949d393a6039a52cc2ad04e5295e2d183cc94ab10d4529c5bb0b9529462e585c906e6293e21a8682949b0b2c1688a01055205843fa4a4b84aa29260b082d0948f113c22487f4948b166425a4a438c5a02e43074527945a12d20f5c1eb0a4d290615782b10fe928fe17c83ce946313dc5184a3b8a6e28ea51ec24b129e1fd451dc5b90b9128e62ba856f0fe928de1ce84f5107d28d60a987d4946713d4518c5730b2928be27a83170665221627585711109221e2b88886945b16642e34a2b873a11f2514c9050b3213424bac2cf0bce20c40a781610aea15bc2df87f512ea25a41b98478944716f4511498f8a6a263a513c3bb079128962b889050bce16f44b64a238b7e1fd2510c59d09a1287e25485ac943b16fc2f04a1b86120f324b4c3a312d1286618a83e2942f0c5c2684a15873a142c2ca4a138b362792508c17b04d60bba507c1b7121d28363dd88989417128c2714a098182111c4984a078b560f2a502c419079910ae2158057021d280e1488289052a0422500c2ab13ff053c16649fd84ee09cc30a81290c8603324fbc23313ed27ee4fc86c111f309b447c49f984de03fc14549f7832e07fa4fac2ad04e927ce18c867b0d0518d626984d1036a18d418c49f18166036248ec48d0926118c48e49ef876a0edc3e249ed83fa067a4f5c307100a12fa4f4c5b1082e279e23087dc93cb11342f049e38476071a4f0c5470b91277e12b87e88a47148c2cf47f78b2e16441d183990fed27761c9849293b715ec2ca49d9893212d24ebc59d09a9126e341849b0c21275625284c093a709c40ea4247848e0abc16549d180c204724e7c255139b056c16849cb829a031407349c98ade178a342c6850885271e0178332938b15142e349c387060e242c749c18946143c25e49bf8e621fd24dec3c10b59257e139895f04e926ee0ad86189373129c26049b780c200724dac14b059926ce356857a93631e2400a800b00261b024d7c24105d526b60af82d09357093412b872a93530ad4159862c934f057c4d2c25705a1268e0ab847e92eb165c4ba83a30c59268612b82ca933f17f4300879e8ffb1ff43a9499d87060e242ca499b85ea0bdc2d6499987060e1c23e49978f1617f43a249958ab6175a4c9c123024a17920b3c64902cd26461c483870bc125d62cb8591073225d24c6c71d1319263e2a08682931b002c00a80130d45262e22389898ae217824c3c56f0a6a1642182c3050a1e12ea4c2c5530bad260e0f4820693031644153856b0be525ae3a3896a92c7002c4b148d9834e23624bfc2af056218624bec5290b0525ee0af81510e1125e626e84e3047616124bbc2a3023925d62b7868092e70c5419549718c3219ec18d496f8726165a4b6c44b08a21fd244dc89b07e92596005896492d70054009800b0d7525a61cc87f492cf111c18a83ec92cb004c00a869892c7005400986b090e300bc203887092bf06cc4af4961888e17d24afc1b111312576126859692b70e1431a831c92b309442cb49578b5e15f426e4139827202c406c49558532017410749538f3206944a8c77b0c25253e12585370fe907660d78277018203b40ec80ee929b16dc45a82cd0596172c092842108ae023c30e86a4929715f425485308cdf19bc3094949877a117c219494784ca09e417249458622158410c48f384de23cc009493992721df24a1c769080a1df24a0c6bd08061ae249fc01708121af249ec7b30f1e100c377493b8f3e0fec3cb493987f61de249bc6f708161dd23efc9370fbe1b9a49bc3ff08161bb249ac9330dde102c3b6493388121014373493187da0fbc2d98322925f12942d6492d84de09b41af492b86f60f3a494c75d0515013e18884c3098200742d3804f067e0f32493c039014d2496149826104d220ba491c4990b3d21362d2828a905f204404280fb05191f4e2e685c9087211042dc86828ecb09b4147476381ea03ac20880d88ec316ac1e7475f8df213960d4870a89c313842d084e48ebb041c1af475b854e0af446b878c8eb316ac136875785e20f3a3aac1ed03e21a4404247418036019a396c8b10c22192c341854b03591c5e202887e8dcb01ec41740178da6005a360c6d90dc91af635f86bc8d771b1c35d46b98da21ae235bc6d70d6d1ac636086b08d531b5435446a78db61a9a351c6c30d451a6636286988d2b1b2c34a46ff871a21321b2c6cf06c919be366866e85e7009417946c980461f4a192c38d06490c861c6832086470e3419146918d9e1a4218ec38506390c6e1c2831a86330e1418c43658d920d9200ac01506c9002e00583648027004c1b240178eba005a372c763002d1af637280168d771d0400b46b98eb6005a35bc761002d1ac637f80168d531d7c00b46a78eca) (ReplayFast.packedGroup 6 0x2d0c1c08a3b087219243e985450d05013e0278b43071a0e444e082a70f7a09cc13a89a116461e140d787470ef20af43ad878d0efa16dc2f283d70b3e12544cf84e69383069c39980ff15761d1c12b82d1028a270255dc1a715761cca59cc02703a92aee027817701fe270647c8b44809f013c5a186eb06b60d741a989c10b92151c39982990526258c4ef874693832d0c2db89c0809f2d0c375804f16a22aea027c6eb009e27065a8878c809f2d0c2db85db0a8e1ccc4e08785009e241415388f8809f072c2998b430a7e1e042a387330dd60d6c03c835d06a602f44b180ff0d22018402749c1968614fc3c085330dd614243c6838116a624342d989c105f21de43ef8769018e00bc07383350172024459c82b514b609da5a9cb430a7e1e0425184c50a6e1514284878d0b6e0e341ae839109ce25e40d7850f0ed2102c01781d504b209242c5858d0bc61784199812d11d6256a5a8c38f07222ce415385f90b6216bc3bc8a0f0f09226e1c6838f0722226a5a5c39d16952d3e0d38732969b0a5c3c4419d871a0e440ce819709cd2d2e45285969693181c2ea4b4784ae1fc25a2c9d10d212d0e3c481a90f02069c3998b418536265259fc59b13112cf615285d6838f0e3404183910b5209b40e384e69677065c0e34b399646224c3bc4b37871a0e3c1fb87dd12712c761c7839116392cd614e85d896670ab43e54b3181261fd2597c21900c21d52524c24f14912cb60b0861c965710441f64b2987b21352593c38d071e16cc592c4110fb92c8e1c6838f07221ef413982750f0a06bc060889a964302ac13b4b1f849e1fd258ec2a70bf12c663408243049e18b21a0c3070681232e1c7839111952c4e0618276913716cc44d4abb90961e32484c7470f0a24245898aba92131d1c14e81f104ca2424108855b0f012aee3998391071e2c5c3c6838b16362c6414e88a515752c6e300817f091d2c6639981ab0f012c5e15e8b158bfa17da55dc77d09e62c52508c29d0e8e2aec3c08b1314221e3427985d70baa14cc2ad86010e661df458ac571070209b42c8858f0482094c1228399073a28943b482a70a2a0a240cb81e096270a740048b0d05aa0b8447c807906a601a408e4b0d853a175255dc909152f06ac3994a118bfa2a5a484c49709e61d1c1c0829d04da08040f888f904ca2c1415382110f1a14cc2b882750f76179c2c8858f0256242247fc2951422204455d48bf83521e8245dc8bf0bc908c6118858491730a6447c4839838622e23b2c29911f21d9414c800f162a2c3409d883911fe22ea41cc7650532003c004883903e22c4c1078241124a0a9c58b82cb0e292c5e15381a913421d3258ac299001e07c43b2880f041d2c4e54582169623095c39045038a0614043914b0d85320462545c55516191d960f8800f001220e414c826d00ca017400a84ad0eca2a2c09d8084961f157c2ab8014961b157400a45038a06142c3b7489d805a2272585c117023602640344b09854a265241cc299020624b441c4b078b7e112c2f0858908f12c1615e828896070ae41464b0186221d8257fc01b0ec12bf6299884a95f7018410c4af98bca08ac2f041fb857207ec1444af783da083a57ac10305152bce296828880b305ec02c811c95e306a43964aef855a1e92576c54b15d710ec2e64649834218420b2c64902c92ba62ae84c095cf240451548b984da12ac45c4ae5836e09da571c29905152b86081811a95bf040c21944bb8b4e12ea56ec4ff0b292b6e13c87c295b300a452e4945861e2512523c02b148d24a60068928951f0eec54749ed895a27b256bc023004a13822b4c38d072213822b1c56306b215a24bac44d12e928f612d8a3c8fef26743fb4a77933229da4a2c01b1289291e203889c94730e2451c4969870625a248ec387148d23ae1c388ea8923124448e496d870e25b24f9c38713e527ee14c89fa95ab1e2c3fa4ad38e061fd2417c295105d28c61248a30910f13ac443475984de1d62020c515008127b613689ec860b128c18246e580ea1b924cfc41715311ff64cf87fc92af12a44ab49658e6625923a0c37d0e811bfe01286fe864b00941924323804a0c8a568c299023a045c03080ff0d4d2b1e3c6800b158d2b3e53c80d8959b07d41474acb873a13d41954ac9873a0caa563c78d002a004c3534a998b460f2a1bbc377075d24a6083826f0022001c1b1892915320a3a562c4f5062e288651083e09587168425e4ac1852e175a4f9c44d089627ca505c51114150c860128320957f027402581e4957b11345154abb85ce0ba41318a6c957312ac0e184de956f0e7c0b0847e956b0e7c23e4891853203fc08d44ef89de125c4484ab395122942558c39f06692abe17d87c4955b16dc2f04aab854a1caa554c5f30be205042364aa7862221841a2c5a7079d0c2e4eb83e0808301041858344954b151c4254579855e15e42f14aa38b6e2412550c56b0b252a7e3a482510e692a763a782510e752a6e3a682510e712a6611a81fe952f0e441c785f0952b284c1ef4a93892e13ac2694a9188320f42547c40d079502760f0809d03c923fe11788fe951b16dc45349638e0a258a434c13110d12a2e11a8239033d20f62ad883c937b16c44de488186fe2202544c5b90a761722543c437089611ea317c6830c5e16f42cf4a85835e077a541c39d08f1126e24c849a94f7))) (q (ReplayFast.packedGroup 6 0x18043be80d50b46175c299883f073a22843b4419d81aa01042ea878881ab01045a640b1852e1752027c083009e1e32041c0410f120e3c1c88b14809f01e438e82790b4a0b1c0208789009e0d6c041808106ba0a5c144828b016227dc0ff8011021205dc48482e50ad216cc0ee80d901d502c638e827900821e241ad8081128e20640a281770efa042405880d50ef224e42268a2b0ed201243ff40d5871a0e3c595407980821e241c6808306ba0e3c1c881c913820a5c3c6807901aa0674145828d0b5216ac13684e707ea07fc3c287550ef1067638e827900821e2414b835b01020674144826d04de0424348817711e106760208789052e1c74041835d09421de43e885690a2606743b481ff07fe251c40c8145157a1df23e8c0410f120a5c163871d009e0d6c041808106ba1e143aa81ff0022242408447558ae201043c4871d128e20640a281770efa2cdc3828855089a279454382b5056611f42de8968894301043c48297058e1c74027838d06b6020c040835d071e0fd444d83c30f0a04245088177128e07fa06ac71d04f201043c48297058e013c1ad808301020d741c5838f01aa04e40588109163605dc3be894705ca0904250828903fe067448444a1871a0e3c1c885a90b56139c1f58785082613cc2b8876901d30e742ca40d580821e2414b871d071a020c040835d071e0a2c14685ab04da27c41f581ff01d2251a03cc0410f120a5c04080790fd60354059828a80f301043c4829703921c741c6839100f21e1444d856909ce144c2d38b530c02175203cc9c10f1a1284375857100f21de420187550efa113454a475580821e241c5838f16361b3e05e870489431bac06380790ef1075e0bb8946839312840e486c9035e09cc59386ce839301043c482970e3a09e41c6835b010602041c8828d051216a4136826f0392042426e817703ad1b3e3bc80410f120e441c78b170f1a0acc15a8297058e1c74027838106ba1b244fb8abb0402251c40c8781028a05dc3be893909fe1c142268a8708fa0e8c4b4865f130d12860d786eb00f2243c3bc407980f201043c4838d01020e3c14b828b0b5609bc06a83f480f30e341c787eb0fa101065a788010f1a12843a385c30e3a02041ae835313820af414a85a513f22c14020827902ee1d8c03c82e5128e07742b38ac2808320043c68b4f09421d1c14a89c10b4a2c1415e89f9008201e62508747052a170c38e86cf010201e41ae83530f0215840d5873304ca2cba020c8010f1a16c42d188cb0b861b3c040807906ba0d4c02087550ace24341838b53883a0f2a020c8010f1a16c42d188cb0e3a0e341c58041062210741e64b518172186a5a7c8cb0efa20043c684a10e8e1c7403c8705087e27042d185cd0a66151c1e787330e8209941498218919720043c684a10e8e17fc400878d0942232c3a34b4381b203ba55dc71d071a0e4455d4b39830a11cc591c417120d2aee251851109b920064008abb06821da45a18785164620d43bc43418e3a0e341c5851506812aee40085db0b862aec301840d082a1de43b48b2316861e1255dc5b709421d1c38e804f07022aec3bc8a7d0f022ce413c86eb106a0fdc206840f0efa1da41ce850716861e142b8883f131224142ca85470a8a14dc228844b0566197c341802b0cea0c0419a4b3995761de41dd83cb15761de459c85b30f0a16dc48282a70ae213cc2508747081a103c3be8769151a0e743828595052a09041734b39877612843a3871d071a020c040807906ba0e3c3ee83f50822103420780c10fd603543be800700222a34025827504ee1c1415381af052a0a340ef826503fd2aee2db8b390f0a2aec5a1c5b70e3a0e341c884a30a2213743e08ac296732c8c3b485710b6e0e2c1c789e50efa10542444b238ae213cc2db8b1d87fe0c5c56284d704e2241238ec04f0e392bae02581de957721ac3c04a6981120cd23adc31707b91286250878d055a12843c685b7009e1c744828785109609cc29f81af0eb61e02400ca7d0f011d6e288856889431284125825b04820e044cf82ab163a253c31686190b5e16c43be87850ef213cc40082770322290c3ad48018f0a013c38e808304e202ac0638a690c1e1bac3b4818f034a01240e488010f01267e1c082cd04ea09cc05581211233064430948378a8a2baa250c2c70b860e3c1c882cb05a20a9c15482ab163a17dc30484a10eb7267c37544a18702056c1cdc0dd038f290c0c88276809f02040e585090eb6013c3a3825704f6268416887f1028a1e345a88b1d0dd616bc2d8878501b206dc59c80ea809f013c0d38836809f2d0c02782a7057a1ef41398b2304ea1e343bc80cb0b6e17942f180c908a60f5c2b7859f03622d0c28483810c22186c52d868304b212842a5839b0b2d013e5a1804f0a12072c1c6838f051621342d581c713821e143c681b70ae216dc13b85e109ae03041ed8918906f0a4c399475b809e2aec137883716862aec5a98747009e09bc405878d118216dc5a78545147602a41c085e508421d6a5a9c25705960a9c55d804f04de0a2a5a7cb431576013c425878d04de0a2c40582a713421d1a55dc0a916860d6c1ae83531476069c399829912c610e455d8b458a8a11042e64abb87021d6e3248682809f1d6c0278299169d013e027875a93830e3c1c882bd0bf11d6e040835b021202a41a9835d12c6) (q (ReplayFast.packedGroup 6 0x2e563a58b470e412e4e2db885a9723069c3954b8f8206045a5c6c09102c92dae0478b6a8bbb167c2ee84d29717064431b4b8989a616644c44b87853617525c2c56b0dfd2cfe59f83de970701245c0c3070a2a0d1a5bfc01f01e12df61d983ca96f70ecc1ee4b79853a0f4425c85d696ef2da43954b7582520f7a5b9c751154a1caa5b8ca6703a9044e07d811296df02ec3244b6d951a1d425b5c09308f92da614d8b4896cf0edc05583e096cb064426a4b6391d626225b0c19112a11d5e17a875693272be423d8479132602440b14b5f908a045a5aeca8d0e4d2d6e2db8988822705a40894b59889e0f8a5abc73f15a31d945684b4d8e12091e05d8649048e2d32044c08902c92d5618b870096a70a945a44b4f849e0b424bac2570a1225d255ac15715692d3659c82d1059a09544bf4b39828e055430c49ff856227fa4b8c38512e12cde14e8b4880c7018c08e4b2f877a2b7a595c62300612c9e198884300612c8e39e829f0e1d2a56005801515292c6e44186dc9557069c5554b1784ae220a58ac31107992c3e23285f8957b0c442604abb830205bc0424045808a03d254bc41110692a5600986bc81a703bc07a80d300860212545c2a904960b2a536c00b002600543544a118e6e155c4674a0d832e14c24f8c55b098124464888592939b0a9c2b584470bed2706022817501e9268e12b8a14922b10340bf8914933f02cc2d646ff89ce1bfc26f49878a0e0caa4b3c57d0952139a4a1c55f03fd24e60608966924b154c260433987960ce41e7490990fe1f5a483c36f065523fe28384ff0edd23ce08b811b026602640c64875877621d2478c5fd016123b614a811c91cf002c00980150d71233e009800b002a005a465c013002a1ada450c311061a0d9444dc013002a0bc2447c013002a002c35b48698ab2174242ac5fd105120be186855d0985209618483d09047005434a48198a520d92408c12901cd203e25184be901b0be419a4801816a10ca3ffc5330ba11fb6153883a8fc70a942ea47d1919e1f3646c87128f7f0c44358478d84de005a3c4c6a508b51e1623f842108b50d4e1dd83528083010447f4781808220323bec041161d1de60208a8a8ecb01043b24769808221a23aac04114d9002e020800a802701040094747808223ca399c041111d1c1602089248dd70104417401580820052367c041101d1a4602087cc8ad3010441244a18082208a1c8c041102102160208084871f01043df438d8aae2b1a1c5c30f07a10e0645284b486b708dc2c24353881e1ec21a0c30707a107763c8855b0e69020623d836908f9013e3f6810e808302041a0804f0e8e01043c481dd0bae0a7414d87050e660944168814502b205441c58906868313cc27f878510ca1e020eec53306b61df4040832703ba01043c4804f0e8e21441c685910b2e08ac1cc83530f020d042ad84190e661bac1aec15f11150d4e2998747054e01043c4838106ba0e3c1a98391095e159414d85d50c0e17e42d782ab0f0a18b424b863905fa12d21c6c747054e01043c48381071e0e44128824b0e660a6c2ad85d50f02181c2fc85a30556069452183cb07171064375435b81020774027874700821e241c5838f082a1b3a040c04f0e8e077402087890ed2141c040878106b617542eb89950a661ccc1288597073a1a443be435b80821e2414e829b0e0a1ccc12882d1110605140a884a0810301043c480810a66150c39982d78536175a040c08106b61c1416b8a9686b71da40208789009e1d1c1c5838f0ad21d54245814505a2175c128838c810312bc3b481dd054e01043c4835b01020d741c5838f06a6159416b87050ad21d5424483cb0b9e16ac1df88ec8eab013c3a387690a0e07741538381071e0e443be89430ea915a602787470a0e07741538381071e0e441fb85690efa1d560ac885111060e743db87171456092c2c78437025a177c3fa878d0ada17e42d787848ad3105c05e86ea85af0774153804f0e8e01043c4838f07220a942b482d7055a1e342fd85f685af0fdc02087890ed20774153804f071e0e443be85d50c0e0b5c2fc87790b4616bc1e7878505f21c7618b8aca8ad312bc3b4850703ba0a9c0278747070215a4375840b0e3a1df40af8851073a28ac2cb812d04960694521471d80821e241c5838f0d9f1224348c5fb055a1e322b4c0410f120a941c7835307220f2c1e885d50b460c4c2fc80610c0e05e408e44a18dd62c8c3be438d85361cca19fc25b13990b5e1c7839111cd077602787470596092c12d899e839302342ca419d8a0e165a06ac1610107096c168404f80821e241c78391009e2c5c3c640798746268a027c04f00f21de415380410f120a5c13a8273018206bc44d878509e615c448281bb0bce166421485bd01060354060889b0f0a15c41c7838d07da0fdc38e81df03c20cfc2088769004e0e0437580c3141a186c1d086890b1e0dc419a40d580821e2438e827905aa1bac58686ce810701043c4824105ae1f8c2c84079809e01e41538b3911261baa03cc3d3009e0a9c02087890e3a1df449c8831089a21542cc859b0b7a16fc3c2829707be032413981af0ad213a428885130f021da44528381096a0694557404f80821e2438e80790b46020c02786eb033a180406a87790b6a031c13b81af0ad2144c5a940d580f2020c3c685b30f0a13cc0208789033a) (ReplayFast.packedGroup 6 0x19225d5cb3b02392ea621083b507b92e9e12589ba974b03640764ba38a2a27aa5d0c31107a1095612a8b7c973f0ef445083d0973b1df42eb4b9b8a9612d25ccc0ff0d6d266e005801513352e5e48d85968243048413a4b95836609ca093c12704e9260e2998982903f144440f48b38dae22cc0424b8d853a0a6c37d4b61859a0b2c0478b6080af087c02b491b87062e32439c35910e513c6278891a97270a94492494d8536253250dc41914352aae14c8aaa901f14444074adb83022b6a41ec2a110792c3e2d88b0e91cb16bc47249678b5e259a281c3270a052cee1be8b96846708cc59d481f8946207a5a3cb470d1a1ce25c7c50903a92e162c8859506d60e925c0c25b16fb05541684b7793ea2c6658c82cc96e7097c0424a2985960b3412d824b14512db62ac89649047004c005882296c304940b249bb829626ea58fc0ff022d1a9601781d488af1a9422b4b1982420b3a57cc04301e929ee273831507c123ce0458332878b03fc4798891016e01941e28aaa94df040c496828a94b3089c2694a4b8abe25aa346c5590bad1896312868c936f299c07349518772167a4a6c55703ea084249dc4a5097924962af85d6916b183c31080348da716fc22585e48a1f280458c8a4c8407080c3a9879f0a1e1eac36988b5087e10ec21a87110f16280416782a914920a6439f48b58da61e7c3c588b5136e1e940d5873f05321c440d581a90b9a2a2448cc43914f522d63c58a010b96173416785b90b760aa448c873f05322532369c79f116a1e94369843b086a1e2c5008a89147a2932369c8b50f4a1e7c3c586d307ee20d449d46d39402172c2e68a89059e16ec2a586d2916b22d4394879f0f1626dc4a8843f087610d43888a01059e0a9c1548a49124a1cfa524ca0114c22c7c52649b78f3e0fdc49d840507761ec43ba49518f1628042e585cd0b7216ec48c873f059e0a9c1548925129b1c440ac80bb00ae0b42492c76513f21a9c01e8311136d0b3e13a80ab059d2466102854f149922d645a879f01b610d421d843f1496268450082a903422b5431b85b9015a167c29085c8916b1e7c3c58a4b1342280415485cb0b9a18b42dc85bb0a8a1a02369c681149a0aa41648b6d0c5915e60168a5a8a1f080c3a98b370e22143c15482ab0f3e1e2c05d84cd16d21cfa287c7cb0f3d13360d18a48859f0b2c1668273011e087448c4203840625443ce874b059e2494266879b0b6e0ab43698275116a0304287878f07ae167c24a8a9914b1143e1dd881b0a1d13363bd85b7055a133413a88b50af20f5c4a64a59855a29642f181af17091336156859f14b213342f14a29828e043a4ebc5711451264e0e181e292a3080c3a58b370e120ab413a8a5905960b340558191043a051c0478950924b0ab4208878f04ea296406480cb05960b3410e808f16c122e625289248407080c1678b770ea216dc363874501b62df45c7844d07f62a3437e88d713260a9c21d843507a2275c18383090e9a29bc45c829913f20bc24ebc75107f6235c15a82a70b6e113457c89e5151a1bf43a189d70e9e2dcc41c829917012e3e5be8b8b906a1d225bec7510b6e1b1c3a280db07ee104420c8a8d0e921d0c37e844d1326235c5568af9087610d415382b516e61d9414c8b7d079e2e063a282f917021d342828b8f12d21fd4534ca6908f92e0618889f90d752df61df83c705ea00f44db4b7784062a5c3a4844d059e2e4c5c5874316fa0fec02483dd062a2e043a681ab16ed2e4e20c820317161d0a5c7c505108d2e2e1018a970e920fec226874501b62e2c15a82b3166e1bf455a80bb0c5a183c0d18b7693af13e418b83e307ba09c44eb4b8b889a09cc13a85e70322032406582290c6e183c55a862c94df06ac39548738aae0a6c0fa88730422099c033464783b627b2101c0db055a29644fa87cb01562e2a087ca6f0c59015e23f80930c6218ac323862701ee043c1b6820300ad2de62808543073a25625b6c09308fd2d2614e8b8e94cb097c57b4a498c1e292431642cf859e2e5227ec3f909fa0c5c5324975889a0fe454148bb917609d2167c2cf12ea2d245b686fc96930b3c38a8b4905362e424bac2cf0e2a25d459b88350e920f441fd8b9b060e2e721c5c765053216ac1de83bf05ea0a241c581f500152d4e14d85ab077a0efc5a681f50bae157c4b14b4d85122d341474b4792ca261439c4a098956216e13685ac8a1f09d450488b4859f2e645c98b9912ea2d1c38f82ad089a0fec42d859b14b20f742f381af062a133c2b5872509c20b3c3e88b530f961be2167c3fb0e362de428786f9059e1c625ccc97510692e262b88b88969b04ec08447c984de1f22599c5710bcd2aae13780ff159a004a48dc1b7123525d655589750ef61c845a6874a92eb104420c8aab07ee25d43a287150dfa1d243a1844d156a2ccc15a82b316de1862599c44d156a09d441885e71506032c1398229087a288a4bac41115562ccc4ba42cf889a0ab40ac885b04e61ee41678ab501020874511497587ee1be43818707055a25d2596c14f16592aae5ca841908220fdc5cc87150e922aac5cdc75111ae036c3a2844d021616dc4c982b5155a2e6c5cec1a90e992e6e21a843b0e8614343a284af073a28e42b7802d0c1a0cd4338830095572e6438a8aab16912e662088b3717272d1c38f8727089a2e4a5cbc01b0625)))) (q (q (ReplayFast.packedGroup 6 0x1cec612c1ab0f41232e2998507073a256439d85570abe06764658c230f420c9c005886710122cec00c85d7082e15943cd8517073a0674120820f03521c9436481e29847261418888670015232e6128985119620244ca84170e761e6c1ce819d153a093439282791845309619386d70f420c4c43383cf077e0bd45ce81ab0e75308e4c288cb10ce202417c85d707ee105c25c879b073a141c0ce824103ce009c19a419d8bae14cc0ce482b879226e445c83bd105530863c186d70e1a2f843d38867053a26141e7868d0016168c3ac87f897c3151c51d85c90b9a165c2dd847717c1307e0d1860f05960b4454581230c591de63bc89b8983b2dbc3414c1b82961e0c1cdc2a9073530662fd8b0c98270ab42c54ba792fe0b345d382ca8a0314fc28084b4939b13e418b89cc8c270c0c54844fd8a1a06dc18b84fd1006135c227849f04e609dc11580c90c25287e2d78a1e97232e440d48bf58e9a1d9414c86c7182630641888bf4913f0c1c44f4c19879e169c1de8c090981304e14c8c1297eb1d6435d80ff17e9304e3b2811d022e018407f86ba97cf012428981e49233108c2cf487b894621ea2a6c5cd0a9a172c2dc89188787092412c863081a30f0c06883f0913b10fc4614613913a184a5eac2ef05ce06041c84b9b876e0ed44f78aaf1735174e15085d2978b040c08d8bc500c224b2066c27704e604a40664bd195162d145be82ab17cd2df651d8439168a1fd451e8b7c91370c24181889a892316b41df8a0285a7306420a882d0796168c1df83d1060e0c2418185ab182617ec2e88529092217cc29685d5082a0f44183880917a20c2417c83cb077e16ac41682d2892313a428487af12ae137c17981c309fe1c8a169c2a70a6617ec5ea86d50e721eb43a682bf05a612425eac4b503561f4424b869917aa1cea60cc41507a20c0c1e585ab18260c2418383bf105a1e943538c1903521ca40d5873f03e623dc298823b0386161a60cc41507a20f2c18185ab18260c1c2ab873f182f06ac3d2482b8ab2305209bc415103a20ac1d383c9144e04da5e8c5fb17a2155c60a4a4b94961caa60ac365002a002c00982f105ea0f22609c809079630462d187f8981f19640df4c0d8ae606d426b402d805a302e12c81d4981315742aa896a94bb00ac52e4a4b8aae292a603c13d051527360638893144227341f14c05839a09da601c5b90a76171a600c289133617ca5ffc2f910b9162e2db85e30596162c4254137891204dc2164b77855a1ba45bb4bfd889a0f8a5fdc31111512fe61568b7697ef1d94032805d00c20e443ab875915ea1d1a5f7c2050b292fb65308beb8b9a10ec3414baf8ada2eba5f3c43905960b340a38a3c97cb0e445794b0385321d540f68b0297b30d142604bab882a05fc5d544b189622f9a5bfc1fd05112d3e1ef83dd019625c2598c5e10bce087c5114acf94c2294251ac15f081210fc4d6821f087217342e58a3508fe26641b585b9025a2cc254fcacf01e125860108b7e890b17e424285f2929f2a245308738927b1adc27686a8902304ac13a4803862e13e426a47ed82462042121c375040d071e0e382430e6a100c06387310bb625844da8473067e2a2c51d86310d422fac2e485cb0a8a2fb44df4243838e176c49e8473153d071e12182c70fda18241dd8461081a200c06081c692230dbc25a41c78e620cfc4da8a8b038d1fb612182c70c12103423085b1111605142a3848b07261eb415382c91221090e3f6894f0e7a1e740af878705a2090c05c89b50999253e3f685db129e258649e87310e6e2f643e7493d81b624f44da891312c22f945a749b5855626d25f2c15f13322f925a7c78f018e2fba4b0c15b169d253e3f685b1129e102439b877b04a22fa24a7c94f17ee0aa41ae89611115253e4a7873697ef244c3e782cd12c31dec5ee89ba929f1cc43e789ad054e253c4b08b6a97cf02b42cf47ed8fda1e1c39e8be70f2a222c0a5815b11260aa45314bf5976212825f8c77310ca1e9a3f6c7ed17e21cc439a8bf3818e224c13b82a90556064419f8a4297e311cc2ed8a9f9116052c0ad8bf1058e2a7c3bb8be897e3031c201891317df2fbc1c2838707c52fbe318861d0d422fac2e585c90a7a2fb61da842107bd2fae2cd85bb08b20f7a489c2a904860b2a3f6c7ed028a244a3f6c7ed05992fa654587ad05a20aac0ad8a6297cf1fb43d64be582be0b44127894f0f9d0f1614c826f0789238e14c8061003a238c4a2493b8aaa24ea5b9c43f10fd244e2068912813b02745b981e0912b22545154be38d0616ec5284bdf97be17225f0c3690d092f7e2dd8a610b9a10ec3418bdd81722f025edc1910c152f664d68bd781aa253a4f3c40d13cd2f560e1819e9763046c04c8116807300e400e442d885a11c21e0c3c108ca2ec25e9c4690be92f462af85d089a713cc2694bcf8b2a11f42b58900933714bc11b85828ff30d94009899a8d7310bc3fc438f871e001401286b908c220ec24383ec80ab01541034bcd8a9e17325e5c54b0b992f264c885b70f0d2f1e0e0819e978b046c08b805d09412f0e448806515552f060d18610977f003400286bc977b2e040874bbb84e609d40de81bb11312ee639d876515561ada5dbca090b5a2ed613782f29767068c30d853c97630fd43f584328a7b153c29e8688975f127426844f589ea13dc38c4bad8172) (q (ReplayFast.packedGroup 6 0x1e6c12380890e9e061407780c104ea0a9c4ba42bb8efa04343cd824701121d3c0c286d7039609e40ec81df0f5e03bc02185470a7e030404282770436064432681be833b04343cd80890e9e091c0c2877d111e1ea43d382bb116604de086879b048e02243a781850526251c0ce87a111f204da447c5ff08c61232414c0890e9e1b5c3c08733177a1c923d7c10d0f36091c044874f030a17244258c2b122e1ea23c1c279052e2f54174826b07211df6123810d082e1e6a044c2c70112043412380db0f4e1df408587830e762a7440687af11a214243928353048e0c94626480d8a8e1eb43e5c2d10f2716442cb81230456246a3c1c77d021a1e6c12381791551095605d8649134209541558a748a9b2a2421c80bb0a9a069422087c48efb02243be87a68ee310e451d8b728d6f17cc2fa86b7117a0a24146826f0d711ade008826d0d720a2a09bc247021a1e6c20b8ba10fb61ada044c0890e760a6c086879b0f0617542fd8bf90f510226612810d0f36091c20b8341021a1e6c12384170fb62e8435b818f151e1e4c09b82510bf61ea406d87830ee223441ff82d10f5a0abc158870d123602244068c208e1b02ec3088b38826f04343cd8247082e1e0c58685d10e1a14cc41487a9117e1e843e5810d0f3617442a98247082e04dc3d883bd111d22fe3d682af15d120a6086879b0ba214cc12384170bb60b4c3e5c10d0f36222c468814513ba2562379c2a70f8d091e123827d0f95091e37980bd0e1a091c598873a848f04343cd8829048e1c9437980bd0e1a05fc3d38295022e1b5c2a389e1109630ac3d480fb0bfe1e0417548298de604343cd8601017a20a438647cb8f961c94123c10d0f361e0c4f887a717721d3c45f85fb0f52091c3868a6f177b069c39d4bb9821a1e6c5ccc601016127c63c181a714761cec4f8874f16621c3421c8b73968a3072598c10d18521e6a4f8c6f304ae26844e78c1b05a11f2e379878313e21e9c3e587a10f5e14fc0d285c90b3216ec2dc80b9096a17341b787c48f971f2c3a789f10f4e04343cd86f30f06304c3d48b3117e61e4a598c5b113ce0d4c1914ae985622ef2537c2d70abe155c447829b0dae2f124f8c7cb0e9e22fc086879b0bf61ea43c18bf8917f1bcc05e8b0d0e191f2e45f86f30dae02f43e548bf8de622fc05e870c92eb0a4c17248bf821a1e6c30087a70bfe1ea42db85c90a8e30a439d48b3954a1cea448c2a10ba91f2e020870c8efb1e0c5e8870c89370e8c12c8596833b12bc45f8724821b04341fb83fb106a1e4a086c10d11221f2c3d3410d91221e9c0ce810d0e1a1e8436b81ab117e1cec39282a50efa099443c849b0bad1df644887a7021a1c340ce87a103561cec15281a5117e1ebc3c1874f10a21df4379815f0f9e26b405c821f0c1e290c31087ed025a28ac01a477d91221df43d34891833a1ebc086870d0f421e0c29f8c3303561cec425886b147617343d48599117e069421d84b50e4a1f1417c8299155229bc05c87610dca299445986f28f9706743d085330a860b5c39d449b8aae2f14447410d98962a5c3c9849b083204343b84491873a2a044ba844d087a11f455a814914722cc42ca410d8f0606743d083fb10161d3c1ce84910f4e1f2c3d48975089a043423e47cb8bfa17540d587ca90170fec0ac888301aa28ac125844f021d126e0ce87af07f61e8424887a70f060f4440482f910161d3c0ac80bb0f6e1ed4538849b131e12d2405c1ab0e760a842eb85570abe223a3e5c2a10e75124629f843f0b9906760ce87a709221c343e586d711220f3c188830d0eb2229c44e85b718561cec3d48293160a202c47c81f51861224638685a70b560ef41df889d0e760a4c5a681f5111e228457444918f9606743d3878311220c1c5488761079e1bcc2d385a3077a124439d854717bd124636b8aa902f61d540b5839103da1242448c7cb033a1e9c23987830ee223441ce89f111221cea4f8c5470b2e163c12289b3986628ec42585cd08761a044d94891852a1b5c5fb889115521d940bb8bfb0d6d1f2e0ce87a70dae1d3c4f88311060e0c343b88c47080a08043e582a70eb22dcc386829915ea2ee25b9c15916e51f2e3a789f1060e311c3e582cd0e1a0514554c299173121fe12582c910fe28ac21a812d0fe927c63a7819d08e618241e883cf0b4e168c1de83bb13e21dc446888a9073a080c554856b189f163c29984c093e31064379815f134a1c9440bc515102d06760ce874f189e0f441e785a713e21cec623835d08321bca627c19d060e2d04623c74f11a21dc41ce84730f061cec54e87ad06ba2564445859504561bcc29c8b2d04061ad42ed857a833b31240ce870d054626146234c4d88322e0a0cec297130a175c2ac888f10ce0c1c3b8819d189702f43794c4985422652623c68d111e31166118c4382062c2a620c04904f2079a61fc1bf04e530f617782e904d20e4261dc41917452e663b2811713a22e6261cc27917a930de3aa8b0303da044410a4acf97ba2b3a61ac41913d529be39d82990dae018402e806517721a445374c338b7610d42e34c318eba223a4aec54712b92e561598b94985f25c40d98276985b16842fa4c2b8b6e0af43d44a35946a1f2a614c29f02fe047436b8bf6984f0a64581811891970c1c548477d8e9e175c4658771083220943ed86b7083220241e8877d060e) (ReplayFast.packedGroup 6 0x14cc1ce850712b21a644ca85570abe0d94189886680af02ec02b410d826e043436882d3001e2efc0278005001a005c36683bb081e1b2c19e80bd0d620a7436c838105c2171456782990d310cf608686d1009e103c36583bb026e0b4c0078005001a005c1fe833d0bad0ff609b800f177e0434368804f081e1b2c16983bb000a003400b86cd0db202e41708381087610d42e28a3b0d061f140ca895087030b4c012800f000a0084006847b1182111c35385b107e90cf629982e1804a0084515844707ea16cc2d88089146e1b6a0d8c5b1078104de0078bbf01ba003c002800d002e2efc13a8277044e05340ae80b9032219ba086c00f000a00341698017177e013c1e9841d021a031c09b83df0362039c0ae844f018e224c17082768363003c5df8893001e0014006801705a62efc063804f07a6107409b83df0892113c22383fd021a1a9c19382a703621b5c18d85af0cf219ec2fc86390ad60cf43618ad9185d0cf6193802500461b342898a0b09c61b5424a84ff131e12d42c7836705f906c60078005001a005c1698bbf018e013c1e9841d026e0f7c22783fd03622b9413b83270d9a089c26787d7011607220d8c4c904ed04de169800f000a003400b810d0d4e0c9c06383b3076e224c13b81b1089e0f5419e8ad902ba1b0c073808b011a11fc09b808903760e0449e83ed860e0f3a1c0c59d07661b3451083cf05f20c1c36a8847096a0dcc4f74137809e009401185af026e282c2b58add0da90cf611382d30d9a18ac30f82e101ce296c01a42e18d9a089c318866b02be0ada0d8c2d31126031c13b8227076e003c002800d002e0c9c1f181b1036e06ec15d866f116a1fb215dc15d136d06c61138327063619f432d81b1048f06440df41b18cfa06c430d413795ae0cf41e7410d864e031c226889317fa0f7c15982b50b3609dc4f284cf0ad61b5c4b88ad715b2144c361404f826e0b4c007804f177e00140068017004a008408686d107da111c23d814502be054c36386b1048e16c414a8b5e848f009401087ee821b04dc169800f009e2efc002800d002e031c086815f01ce11fc04680c702be039c3dc86cd112602e413b82a914b62422086c00f009e2efc063813705a600140068017112609dc1138247057602240dd810d076e0b84096814d08f50b8615b86110cd1043606382770376224c11383df089e043215dc00f000a003400b804f177e04dc36382470d4e0b4c44980c704ee089c15386cd0b5e0aec2cd83df088e113c22485f50bfa1b642dc886d12d2057423f42bb801e00140068017009e2efc09b82470d4e0f4c03d8893054e16bc012802312ce202423683650bea17f436c85c70a7e1b5418683d0848f0b4c44980c704ee089c22682b508f20f7c2cd83b513ca15bc4b441899012042209bc00f009e2efc09b824715320622123c8930da10626404800f000a013c5df80730312091c15d829d023a175c16dc37f06ca155c03442bb801e001400680bd0d61091e0078005001a005c0278bbf05a604dc36880c700f611b415386d9048e1aec156842d0d4d0626007804f177e0b4c09b807b0da2031c0398145031a0624073807b08da0a9c368800f000a003400b82470db2215436d844d17fa0ad41598a67167e28ac4b8424780f60094011800f000a003441683d1079616ac1d98a0307be11d422686a70bf2266c2b5852f09c6228427486d50a7e163a09bc02500420fb4223807b0fde16c436d846f108a0d8c09b85a500fa003c15382ad0d8e2134148829303fd062e27482f9062612d428984970111013e0078005001a005c00f8021009e1b6c101818b0d6205dc076418b803e008454686d9052e258407682e10ba903de16b85570575013e00f802101da05144b082d3152e1b440078005001a005c03d80730d9a091c358818b01761ed413c82db05be1b0c0d481a716de1b5434c8645107a1b643ea843f0fa6113c07b8533009d091e00f802101da05141c0800f000a00340bb86bb059a0a9c1e585ab0b46091c216c6090be90e0654b807b101211b21a3c0ab07bd0b4e0078005001a0b4c00b893f07f62a5c36842d385a61b641fb8025001e0014010800d068e2efc4a0840b07761fbc1f686cb103616c4223808916b61b6a1a3c2d30db20fdc012801f0d9a003c0028021001a0d1c35d838103962fe435380ed13d205e436886b107fe15343658b830da90e061a383f704f625821a3c3f7003e008440342d387020b4c36583ff151e1b42169c3f7085a1b541a382d2885b0fdc1a042d387020b4c1fb864d0dae10b4299872505f20c0c25a84950796009401185a3077a20642734725804a008c00f8a5707920d0c2d3839311d2139a326c3f705a6009400f8497085a14cc25a82f906860e4c41f442d8bae1b340078005001a0a5c5fc86ba87030fdc012800f000a00840068017127e0fec20286d10d960eec3f7881b0b6202241018a2706a60be436a893d052e125c1c0434789d2009400f8347060e13fc36a42bb8abe0d92123c07d001e0a742eb828915ea2bcc4a18364833b222c36241378b6616c40448b330db5043615b866901721842044c10d0f3602243a78b990f4e0674414877d021a1e6c12380890e9e061415d8725034e1cec32687a1026e0f2c16a83bb085a12323d0c10d0f36091c044874f030a247a09bc1370e75193639d877d021a))) (q (q (ReplayFast.packedGroup 6 0x107c1de87f5072e0db43b682070f6210640c98a430ddd1df629984f30402156c2af87991422125c3b4c4b505f2219a3aec25113021eb23acc39105151d5e3ab86c302de00123abc2970dad1d562a985d08e9f06a45a087988e7709b43c6473381f61b0a392c4db035e09cc1538297051227dc382c55301111bfe2b98a588dd7071404246c78db21b1c0b7866a83ef09b40fb8bc684d709ac4634011802207c43b28b4c8d9f0eec16785ac80b31d8402c86ce8db71b144638391128d001600287828db3001461e46d7800a30e236ac005186d1b460028c268d9f00145f246cd800a2f12365c00516051b26002889a8d8f00145ea409d800a02721c5c00507151b160028aba81a700140694041800a0102361c0050f011afe00287688d2300143aa467f800a1d72337c005125919ae00287328cb700143ac42f1800a0bc217bc00505ed0d7e002835e8c9b001440a4361800a0d8217ac00505e91916002870486ab00141aa45d9800a1baa2e3c005126116d600286ce8b6700143484569800a15a22d7c0050cfd128600284a0872300141c84085800a02122b1c005062200642b1873311c5161e3e980bb1781160e0e180e88b030a74621457d881e0faa2a6ca89017206ac2e585cd0b7606945784519849a164228bc0050ead1316262899a811321ec0444513943e0222288c4c51801139e5f3808889c713144be44e1976e022226fcab90111137653d808889b7207c04444d993260222266ca090111132647280888957259c04444a9901e0222251c6ff01111216437808888eb20e4044442d941602221feca5301110e6e4bc8088871f20840444305860a02221c0c94b01110df64ab808886cb242c044433d90ca0222197c81b011107160e280888387070c044431f863e0222192c58101110c8e2be808885c312ac04442db89b60222169c5af01110b3e2d980888427144404441ff8a2602220cec4c50d9106262628582826f139c04440e989c2022203ec4df011101ee271808880e71374044406789b2022202bc4c50b0d013e2548088804b128c0444023898a0c92010c4c50a2d007e2628322801f131428c400d898a16d2002c6cd001e0014006804f00f6015c0128bf90d4e007c0108c190db2071c07486be80430a6409b401f801e001400686cd00f6013c02b8bf90d4e0b1c03e8023003e00840a28179059a0b445df827d054e09041c781df018e3014361402580f61b340128bf90db5009602780250046259c044807300ce279c3684067804a008c4b38067011101ce2d886d100cf015c03d804f0d9a003c03380e9177e224c4da815b0735019e02b807b058e013c16882410046007c00780e9177e09f40ef8a0f0d85015e03d804f003e1b340078005004200343588bf9017a1a9c35f841701da051416682a700ae2a64242405780e6001402b835900ce01ec006800f0d6202f435f801f0042013c20b80ed028a0b44120852f0a52084c0ce4057809e01ec002800d001e1ac43668bf90d4e02f435f8417003e00840768145059a0a9c02b816712920b1c4b0827b03960f441e588a10b56168c36a8291090a153445e829b0db1059e503828a821b0bac174826504fd03de30085d880f71b1c002800d001e013c07b86b1052a05fc03e807b00e6045c08e810301d22efc086840d0da2224c153816700d20d641be81ff0ec2280a0b3c2d3001e013c002800d0d8e03dc35880e9177e02e4086840d0da2031c13b81911162192c30786791126089c15384150d960a540bf8117020611cc03d86cd040204dc0fa8a030a0e1d8417c8bab095e06b4507802f01ce1fb4197809102cd04360078005001a03dc35880e9177e0a540bf81170206047403d807307a220d41be86d106ca01a444981f5054e281c50140e9882e03a207bc01f004202f435f8417100d03a600f80211065015e03d800d0311013e086800f000a003402b80e90db2013c35882a3059d013e16980e90db2015c027810d08221b4420c86cb001e001400680170046007c3668021017603dc36281a70356068c36186d50c3609e407581e5028a13a428887b501121edc18b8baf0d1103de00280f706ae219c5a08312859f01cc002817712ee175c5a482da826f047408b806502060d92074c05705a6013c08684110da2106436580db001e0014006801700f6008c00f86cd026e1ac40bb876304f21b0c46484fd0352068436b86d50c6e128c05680ab04ee0f7c0e6844d0d4e16bc53d856b01d104de02b804f021a104436884190d96003c002800d002e008c21f8439017617342e58599026e1a6416781a10322069436188030daa09e4132886f0dad0b3e21c80bb087e172c2dc86cd168a1f1209bc6cd1765015e169804f021a104436884190d96003c002800d002e009401186cd0d76080c3dc8137059e0aa417086d900ae1ac414c86c50356069c26686d50d862d9c18b86d70b5e282a02bc6cd05a61ee4167815911061ed421f805685c31b3416782a9001e0014006829b053a1b1435880bb099904de086800f001a001435d81370d8609ec00f802101d605144d24137801e0014006801705a6013c08684110da21aec3dc84190d96036c36681cb026e1b6416782a905c20b4444181610c5a18643198657017e00040558b6704ee0c5c0df42e18d9a2f5a09bc10d001e003400286bb009e106436580170bae) (ReplayFast.packedGroup 6 0x1fc23182c10bee138c2fa883b0eee1b6c1c1890d15860be428a876707fe22aa36dc4f307120e142b4c71b036e135a176c2ed0de61b5c3c582ed054e15a43de87c30e350bb617686c30cd61c6c0d387308daf13442cc899089a313cc26846c78816271a2c6c3ff0eb5158e27d83890706095c2ca44d1870a0e2426843c5933229dc21d8a4e872b10240af82d1072a17342c6847e872b102406a84350876057c4cc82d10f9e2f8c43f8a3d0c460e3601a87ec87172a245f5424f82062b8a101cb3d17260e320aac38b079502861ca843b08fd00ee0aa803b0ea2080c37180bd166e1bf201dc563007602840c6c0bd0e210286003856302aa00ec05080bd0d8e2da437d40a1817a1c3a01dc0070ac6057c0aa8b370f56093c0aa8b3704061cf414c83c50eca145c0308ae10076002c0fa80610532274408d80fb031a02844aa403b80c20a6418789d10ec222a4372818d00760072363c15f049f27fc3e782d1043e057c20482d1049e266453145638406158a322c7b304cf0fdc41a415584060554133856396ee1bda133c00702aa09560af840913320b445eb87ce82ab080c0aa87530e8a001c37185b7159e1cac2db886b17e90556101800702aa1bf4388884b000e1b7446084350e0626b44ff8a5e82ab02f454686f680ab0a4c3634017841227440b586910daa158c0f687610511001e00b874b000e1c840aa877b0c8a015439b806104ce0952322c7710e11095602a829913a21cda00bc77b000e1c8412a8709162201544d082d1054e05143b2829913f2005a1f2c2930c8a083a133c29302d61a443358af68227099c12f8084800f1b6c089874b00aa0a4c13286ef0dae05bc362818105b207b4146805503da044c3a5829307ca099453288130e82001c0848431079d1bbe1f287808db70f9438481130e96015414986db128e1df236dc3e50e12044c3a582a707221df4089874b0f8e2b6a1f2c1130e960f9402a829f0d221b2c0888a6487cb01543b2874b053e2c7c00bc9d1002d044e02a81550b860f9437786db05321cdc01e806111c6044c532826701091cde02a82990eca1cec00b80ff0e672ec425081168db705543bd8bd10e11164e58c827487cb0f943cc81550ef6164c193854d89fe14fc2e481a50b3212d405c854d0c4f0dbc53f459387ca1e640aa877b0eda02e451d886b034a16642dd8aaf0a010f961f28593068b0c1c28a8345097d164e06d82c700aa1d941e28bfb002d0fa60fa8555042d0f9605e870886eb13fc2e48599096a2d1445787d285ef060457c405585ee1bbc0aa87370a8e015415385c30ef606ac3cc80b917ba068c334837509e6172442585990b3616e42dd879f0f8a071c3dd85cd06de0da415b858f025204b413b84cf07ca1e3c1a9876d126a0caa1bac1550e6e06ac3cc81a70e42151c2e1802504260cf40448861097e0dec2b3884b0a521e7c169837d0e7624bc2fc83e906410bde0aa8737034e1c842a38055054e1dec17b874b04f2161c3848177052a0b94399811685ef055406d8547054e1dec163825105560aa410182f704a213cc5e8880c85ef05542e182c70c121dec16985f317a215ac2c9891b05a1088e25382f680ab055439b877b04ea09cc36d805504e606ec13a854709e617242c385b90b7602ac3e285cd06d218dc2cb8253177501560e581a302aa151c3bd80ab000622c432c8627037e01bc12282230b0e081c02a83750b991b6e36d87368da300942d642098c8a19ac10480fb0da108c618f80d08327169c260418b881e0cba0aac79d02aa062c0c9874b04622b02392c357188908c611883f7101108c63a783630e421cdc1ab85650f0612ec3c683ad0eda107c3bd81a310ce2a5c17c8311096e12e43c7832104620c5c5d7832b16ce0e5c3e2423186c60d5c3a582310f3e1ff442a82d307fa01ac362826b0ad22f4c042423184f2176c1cd85a50e4a078411880e88f1b0d5c1b185650dde02f44338709062216023c1c50709761db23a7c1a70e6d12ee183886683271e740aa818b0e6e064c36d874f119e06ac3cc830d0ab20f3c45485150975064e0c587370f3a05540c986db834e1c820c9c73703261e0c45086da8f071cdc3a7c74f0aa61b6a3a7cac10e951c1602180f283271cdc0c988cf035622e43cc41938e6e0f3c2d383bf03260d5401e81ab003a22043cc419383261b6e0d58798832715644dc418b82aa1e74382874b03260a842eb855f119e0ef415089950f32175c2af85330e9e1c8413288670316286c00d83ad14ca1b6a0c5c18b18820c4a382c7050f031c243bec0bd0ddd1d761598575115a09ca0c9c74b0e9e1c84132894c82ab1e740aa8721034e1d3c39b4155858e1e740aa81930e122c3414e86070bae0b4c382873703561e644c2877c8e0b1e7414e85d71726155c36688ce8327055416381930c0e1d741ac83630e0a1e640d5873714220b5a3aec2d30f020b5c39b81ab0f32084c012838f10c21d74450478185a61dec5c0877d0f3228a405d8a8b0556254a3bec5590426009443088cf0ebb1cec3f2419382160b1c2e88533170e1cdc12882d112f61bbc10182d30eba141c27f876d067a1e620aac19302aa0b5c39b415584a20b440aa870906db0a742eb41558ef6055412880bb183d064e279877b0a661df439b81ab04a21eb43cc82d10b22165c09185530ab215b41158091119e)) (q (ReplayFast.packedGroup 6 0x1d0412c83a304e2165423c859707be147c1b983b50c2e1a5c32c481f889a20544b88b4f116e284c40dc56f147225a40408479087a058a40ac44d0922058c515465988f211f40ab8444848f15e415a844d07f6031c1ef82bb04ee0edc372844d018e0fec2bc82770d260acc15a82bb00e2196412345dd8bba09da1eec44d0b3a20541ee45dd9652177240ac59909962792349c579089a0fec59f84f304e22e222dfc049083203d22bcc893089a0fec13a88310bce032c064859b0b7e16f42b5827307ba06bc1148315099e03a44b484e908f21a4c30c8b4f0e4a187c1b783350af200c2349c44d07f620c42df85e70b7a09d406582730452166c1ee84cf12d211e423e81af0ad60c5407484e911ae20545338157066a0dbc3494819812211e240ac06d089a0fec41886d50b3616fc2de83dd12d20c6c23c86790ca20dcc2cb4741889a2dc436ac44d16d51b2e37e83e9855a164a1f2c5d713060a221acc2f9082e0f4215cca8504ed08260fa82930aaa12941f48211098209a43a040178eca005c1ac836315561a9c0fa806107c9005e104876505262b4436586d50d2203fc08182b90d4e2b1c2af8016901f00a4605480d8b9216642dc85bb096a173405d836f0e1229fa405c5b90b921486290851f0fc9201e18b87f596ce18da041ca710e6e020c30347e589f2285a3cdc79b05951226223839309111f5e0be80848fab0e4414447d3810e1d2a3e2c1af062a04da3d9c46107d5026610c8211013204d43d9418782e6061c0424693888a183434947c389a217523d9c23501091ebe2d884610be91ea614986d905ce061c1c844b1896229c204dc09b01091cce08187328f4f10bc23747a1877a1ec23cfc9850d1a004a1c2c307070a219c009457d859e0eec2be42fd85fa1e7633a86088f370b4409185470b221e04115876c8f332a5c3ed8a9e8f1f0c5c1f083e3076e113c3088606871715ac039403b80760e2a3c6c03b17c51dc601d87708b2700ec2c9454d807615321bac03b06e91e2e01d8ba6892300ec248478780762f42386c03b0e191e0e01d89b28f0300ec5f045878076161a3bfc03b101513f601d84fc8efb00ec5cd477b80762fb21e1c03b07851dde01d898e8edb00ec5be476780762fa229ec03b0a791d3e01d87c48e9700ec5dd4745807628a239dc03b148115e601d85788e6f00ec4dd473180762d82087c03b021d143e01d850e8e5b00ec52447258076288a390c03b1659058e01d816282cb00ec0b2465f8076197a38dc03b156518be01d862e8e1300ec5574703807628f2377c03b14491ba601d8a508dcb00ec52d46db8076290a36bc03b14991b1e01d89ee8d5700ec4364635807618d2347c03b12bd1a2601d897e8d0b00ec4d4468380761fd2340c03b0d090d4601d83508c1b00ec30646178076185a328c03b0d0118c601d86888c3b00ec30e462d807618c2315c03b0c5901c601d80708c3300ec315460980761a0a303c03b0c31180e01d872c8c0300ec46f45ff807622622fdc03b10a5176601d87d68863141c38c4389802600540058516870714cc51b434f886216b21a4c573048a165201dc03b0efe0d3c3c38389070614fc1a44581830a03ba2bec31f0af9028e24680a309110dd629f8374880310044e64121824604822b4c9950e49158e1ab8580882705dc4bb440789ee3032016c50b00590bde2038a5c84d709e417b4231882608c20c0c18104d5150e20c882488e711cc301441d88e61072271c4730c0d122e2398608876311cc1d843ad88e60eb2237c47308dd11b6239846c800f122c003448f891e001a246c48d000d122624480068927124c00341838306001a0c3c187000d05b60b6800682e305c4003417382e6001a22ec45d000d06160c280068907120c003440d881a001a243c487000d106e20d800687530ea400343ab8756001a231c463000d117e22f800688c3118400343a7874e001a0bcc179000d05f60be8006890312040034417882e001a268c5fb000d12562ff800682ff05fc00344438c02001a20ac415000d0bb603f80750bb100ee01d876705da0cf21a7c03b0ece0bb419e834e870f2e6400343858aa62102182c55906090d3e3bf8389070613fc0d5858f0e6214cc16b434989fe163a07bc2cf063e01ea01dc443069e1d14283803b000e0d2438d82ed138603dc044877e81ef150c29f87310f0e0a8407b434f8a0e0d2438d82ed1386267429982510e6202243bf853f05ae1e1a01dc473069e176c01d83870a662b045e4434f880a0e141c1834f05f2261a1a7c3490e360bb41a7877f04260e3c221c533070f141c4e1434f880a0e1c1c483830a0a28ac2c785330a7e150c3c387310ba22cf44cb81590e050d261c283830a1a0d24374834f06560be41c3838508861ddc1ee83b3079d110e2088a26869f0fdc1ff88350eed0d2628686c685db0e1c1c2838309a21674176800706921d9c27c858d080a1ddc19582f9069b0eec1e7434989a2125c3bf849507120e0c18384f3189d0bb623984d1092e127c2cc8389070613cc17687450ac616542c78251069e0d341a481ad0c96194432788b10d1e1aac05d84430b961542176c4f3070a0bb437486d70f16134424b877f093e0d241c180bd16a21c0c33b8915113e0c043b387df06550bb62798389070a0bb413c856885db061436b878b0bfe134424b877f05da) (ReplayFast.packedGroup 6 0x1ace28388310ffe12d200cc50700e2146c39f84af064e2a5c190873501b6099c169877f05f220c400c85d1103a0e742b283630d6520c62838a8b09a20e743dc80d5066a181c0d48b2a8eff01c454b873507a2105c3bf8b8c8d6714cc2e7858f0ad617c42f9814108d901c628d873f0a0e2a5c39a80db04ce17542eb84d10bfa14cc1ce872b0f722144462858f1356092c30380710c461acc41882f9079e00c41d98a2f0af614944914831896a276424b857a8a3712bc1938a9706421cd4123888700320c4e22181db87d21caa00cc41707a217441e585a30b4e202440e8965062614a400c813700e61e640ed851a90430f4417c85010b3221aa133c3ff04ce1cd2403c401062e13f45b38637032215e20cac807032206543d78820900f1ebc39a8401100d20a620684170e6a1004370482190061cd240fc227037d20662dc85bb0c1107962c888190b1d03ce28a804901e623f40f2481b8c7e09640e6862b019a032c13b47e189f61f82347c6850d1d2066049865e902b10e45b78a3b0c111ece2068a26871b02e419f8083034a052c30782cd0c420e32165c24b05960b44157815102be1cfc5c687c28e8308ac11082ca8e4b1cd41a9872e85770aec1e841d183fe0742365c4a7102d0fce27b83f28d2f02e437245818aa62db21dcc4170b0102be05780c707711a4e0278530869f0d3c219442b886e10ac23d459d88be123a2bfc405145515e640184ef093e182a2a1c5710f5a094415782b10b2a0b442c8836b012214e43928b628a7700f40f344e5830a105c07a40f38092106c079430b87fe0c5c27c830a899f010c54244c7865a145a248c5ad0bf20ef4236437787a20ddc03a809f01da1f6c54b80d887db013c29486cf09450f8e15288670baa0c4c24389d087bb172429d84b10dd10dc620683bb0b621eca196c31117b105c60ec818302e2021209ac3bf05e9028e2d88461091a028c2f881350afe021215dc3bf06120bd20e8c2e1038603da072c2bb0dba0204063840313ea09d415a82b30dfa09dc0c88b510cee1b6c07281a9005206dc0e8870b01ce0cf41c380910e021c3c19a85b705ff17241b8830081cb0aec36e80c704ee064413a82b50566020420189f50db61bf437c80e501ce00ac1ee870081cb020415d86dd018e100c13a8277056a0acc4fa819116a219dc05c860f0caa06fc17f86f90db61bf40728091065a2d541eec41517461c2c0d586fb05260c6c53e870e865b0f8c19685df0e02288420a84e909da27ac38542ff87ba0f8c1f085df0b3a28843f284ed05fd0f7617c8b55068f10541e84339882e1f6a15dc08105761be419c870f0d9609e40c2884b0a8e1bec132829305ca105c135839086730aec37c8081082e001437e82ad0f5a1bec5a983ca800b0614221800485770aec272431b8886175215dc081082e069c37d83cb07d22e7c10486fc81030fec2268579055a0ad4159822d01b602045568a8d063610ec21a884b0a3e18c431e80bf015b02b41a34081845a0fec123857905660ad4156844d0ea2020415d8293052a1cf438780bb0356069c0d186110f461c9c3038c3b156a1dca040c2470af20ab43a8822d01b60fec15982b5089a05140bb847b010211f43878437089a0e8c40d872513c90aee1238579055a1d4411683fb054e176c34982bb0e1e11cc17482790e4e06a428487a309222fc215dc22d07f611342bc82ad01b6042c08e82470ea20a9c19c808714ce0f743b9839f057609c41ef83b30b3627942b5869709d228fc19a42bb8bb60aea1eec6130a8627ec0344339889a0ab415a82b306361a140b18673010211141da8a2b169d0c6e40c816308f50aee01684730e4e09e4174422d8af20acc15a82ad07a60aec1168327083a0f4417c844d07f6141c1ce8a69102908b61fd88330576113455685b70dce08b41ee88210b3e1bc41d983ec845b0fec22682bb0dce15e44198aad151a131c40c82ad0dc61b740438339086a0a9c2db82b3056a0c6c1164339862a2dec19c422d852a15ac07484cf08fa051408b80fb010a08b40e288da899f25a428f85c8898f0acc15a82ad089a131c0b188b7010228e218dc579063609c415d83fb05660ad415684e903fe1b7c3a0881e86370fec2268833155a15e413b83df07c60ed42678829098e0c6c40c867b087615bc304482987f611341ef83b307a620c215dc3fb089a20cc556857907a6031c15d83df064e0ecc414483387f6091c2bc844d07a61bd406383df0766166c4f282bb10630c9c414c41d079520965c886fc8bbb19ec30442bb889a031c15d83e3098f0acc15a897107ba131c26785dc90430fec226857907ba13b42ee8271099e0f8a36ac025042621842c1835e8c2f10643d8424787f6185c12386930af20acc15a82ad089a176c40f86d5074611f42cb81570a662b042718b350df9185e2bc8247055a1a4c41088250af20ab434982470c2e208441888290a0e13fc419876f09cf012427381af038a09dc36280c1083203ca419c6930c2e091c1e9882110620a5c2ed84e9004a136c25f86590aa630d443088a1064224a4337835f1092160a418c4e90a0e13fc38c8c350e4520a613c882589d2141c27f8743186a1d32410c50709fe1b9c19e86f09033206423d46178a12185a34bc1af04e228640744659804a12f230bc3fb048e1a4c2e1857905660ad4156844d103e))))) (q (q (q (ReplayFast.packedGroup 6 0xaac39c886b0a7e13fc2cc85bb0b9a12d41b789be871b1bec00d87870e790c4e189838d07bf0eec20683ca871b0e341f683cf0622196c3708735018e0f7c3978183095e0fa405c82770e7e06442898a0f0c150fb61c683df0e5e060c25282670dc20ecc2d183e903250f7e18983c7882a0d021c6c3c70626105c1a0431380361cf4189872f009a1b843e782ad038e1cfa189c01b0e7a0c1c1a9873501021cfc54881c70dc10b2e20a87a082a71494291412f810e096c0b083a30b662f3a093c1bd055209ca019c033171d032e062812708a204ba00dc01b0b26054c06580bd0dc20ab415582a90e7e13440ac82cb05a2269412d87130c561edc314842b18761a0c397851d06250b2e268826707f61c92141c3530e69032e25786fb171a15a45a3401b8e72117400d856506260dec397887515221cd4370840307be0b2c1c6401b8f9a117429481530b9e1ce416383570df6032c2d285ab04da09bc1e5869907ee1d84184801b0e5e047408d8145090e0a0c57384e281971ce40a9845d0a56173c29984ff15e60a9c13a8273035e11c42d683ed0776125c39a84b51126032c17c86e10bf60f44428841688e30a9c0a982c70b4617a427183cb082e103437088930e69117639c836d06ae1bea0a9c5d1161a1bec0a9872f08b302f400c86e082a72c3437d81530b021ce41abc74517022a2c155810e82a72c3437d835706c60ef42b2861702a50f7e25788d887930f7c13c8713079201341e8872f060e23621efc177079201341e8872f06120c0c4e0806911d90f2620c83c7809a1cba1e0c7c701d50ebe09e87a68703163c110865e86fb0f7c096845886b70c4c39e804d0dc2060c39c894f10d602e42cc85bb034a1c242804313809a1b840c18739032e17542eb856506f60d6c26887b30e7e0c4c39a435b86f601342998505064e0e742c7856b06b60eec495435b8dc21cd420e822d1126295c1e4873f054e169c2d58491180e17e2189c6e1018e08b422189f50e55060e006834d0305076e253885a8307060c006804d0dc20f3c13385a70766168c0c9c735018e0c9c190873f112609dc1f083df035e0c5c223812d09ba10b40c9856b0e26180450a4193818e224c13b82a7044e06bc2fa842d092a1c4c39589a5175a1cda0c1c00d009a1b8413381830df6064c3d98735018e1d841e783b307c20c5c189829503b50c4e2d183b30b4e1cd406385db112609dc15381af05120d6c26e4193801a02041a68734830701340a9c0bd0dc103a601285670981003602686e104ce22840c1873f01d21cf42db8193077a0c3417c83270ace0c4c0068989088e10cc56f87eb0df6171c2068153087e2232189c41f059e1cd4063884b0a6e1514189837781121c4a189c507005e2e54073833502420e844df40e9832616940c1873f009a1b8419381970bae14cc25c884901d20ef4193800d146e103422e89210fd6171a074c2cf0e6a0c8406388fb01d1064e1de8311009a1b8433781930e7a16b425b82ed8bae065e05e8b8c83270c441de81830e7e19bc2db85ad004a129c33f898b0865060e188804d0dc220240c9818305a620a424a872b09a2071c39e4183877a117c219867f094e060a0c9c2f9009a099c193841d0b620f0418a809f8a0e2b22026c267152e1cd42838197009a105c040839d0e7e027c17c8311078e146a04fc193032d01360cb804d04ce141c00c8327152e0c8439a8ba1105a0f443ed83cb10120be418686990b46228404f8081073a1cfc1958317064612ac1c58a0c813f1cf404f818502f21cac3c386fa813f1a640c7873501b60bb418983af00ea027c5d24313800e124c2238495015a1cac3c3863685db1a64503873f07d21cac1bb81fd000e2d341768470832f006439e8739032e105c410419784ce2a5c39a850700321cf40cb853f0a0e0b761ce858f118a08843c14247873a163c110833314d6074c018861f0c32032c5ac4197892e13bc18b850103762ebc17c83d10efa105c1f088b701921c22026c2670a0e006439e8a970e6a013439c853f10d629f42e685990e7e140417c83d1082e0e74462843f0b1e088437d8783052a122c403404d84ce141c54b873503260be4188804d11420ef4404841701020e7428d873e8307196c2d6404d8326006439e8327152e0c8439a8267048e0c4c02683cb082e020439f837d070212ac1098232809b0c441908735077e0f1c34c8089009a020439f8381032e12aa026c2dd0f32013403a818316850b7613d82dd030a191e1bb84928627099c54b8735064e0c8400c873d0326091c252831105f2141c18b8acb0662105c01387db0f321a6425e8647001d091e17c8507147614cc25c884b0b9a172439f85990b3616ec1be87bb062e1d6c195884307c204ac1b486828327006439e82670a0e28ec54b873507a20f3c20b85a707660e7426085330b9a23142c7843b04421e0c3ad8a2f14d6247200cc0190e72091c43383cf0b02064a123c0190e722a5c39a86b30e7e091c20b88090b020c4c2e846b38d66006439c831105f2141c54b873504ce0efc1de86990b0222842e884d1073a0cac18b81fd07011ace00c873906220be42838a970e6a099c1e58417073a146e195831705a6196c368438b8a6612e425b838b0b1d01c61698072803301c400c82970e55006628d873f152e1cd406d82670032125c35982f90efd) (q (ReplayFast.packedGroup 6 0x321b6c7ad11160abc1b686dd03461c321cbc29b0de2156c0068365855a1eb214dc1ab001a0a6c00685d70aae24941c485330baa0d94373841510110d961de83cb083e13fc2408365165e1b7425d8599093212ac2c885970aea0e5c1d088eb0e76179225dc4ff0ed112ae125825b0e8a0ac408744a7931223042108680892326540064489801a175c49285330aae0e245ff84b488e30a6c006446d8cde16b20c6c419031a1bda226c25106ba2c6a110c2210b2d101e29f84ff073a1164110c2210b1d0bce27b8571073a0e8c1cc844d08a218d424e896d13e6101a00ac3010655004e00a800b00260bca22ec5470b21116628388c4889f113c5ba444b862e0ffc2cc859b11ba200a215c9130a8e0944283878705a223145cb442994aa244c396843b1799109e21a8b07186510962db85750bc6087c2ca442388762712209c39d0ca21a0c33c831d10860ccc0458413071d059e1dd818b0fd6059a0dec317148e243c06381bb037a1e3a209c53f1189100e149800c87db16dc2c784890bc108e611e823900f90ed613c83b50d8a0afc13182e6879318c40c7861a85430a8400643b585d20bbc16086c2871f1e74180437f80560ccc04880e686ef0ed42cf84290eb50dd620687dc86cb1034376435b82a6194216ac2d508fd0d36213842308f10bd6214842508f10bb62258a1c85ab108423e42cb829e058431542b98c3a1e22141c71f152e1b7a133cbc10ef505b60b687d6845b08b42e8829b030508b62a9855912d612ec2a9855912d60ef42ad80750dfa003429983cf10120c4425c84b704ce0a0c32d85ad0d9e0b4c1164283882e04f2133c8090e86099c20684170e921b8c507890f0e2a06bc13e8abe84cf20241fb83bd079e0be4283839d034e02ec0d180bd0c1e0cd43108a6b006108b63a980810e9107ee0a481570c0d060e03a86fd001a173c06c874d03061d0c28380bd01761b8c54b81a70e921c540d183ff01122f64307831705f2188459341838682106409ec0bd0dc503660d5800c80eb0a7402c800d01b204f44c2868d00ea15a4450413d83561dba06cc00d01b20c6c133831b05960a0a06cc0d9027a060c133800c8363094c427413d81b204f40c1c30700e904f6006813d114606ac3c8413d90aa00340408c1681b3003406c868d04cd036630988750636003442a868d03561e941168790812f15c418c867d0cf6025c41f859101260e6430e82b50ddd025e29c854913e628743044059853a0162034c6c707c101660d881830bae0c9c0348059130a308c03a8563114101d6611898510ce0f3c3cf801505e901a61bd837f12560f44209813c80b30c9c2ea856503f60f3c1e883bb077e1074209817700b20d840348075012e036416a876283f714a429683270baa215417c8b3b023a046c209869105b20b8c1d781fb0b4a16ac50387eb073a0fdc20e83f5062a007c1b28503065506c60c1800d05da0be415c83cb07ee175c2ea853309c60e74283832b0b2e163c18a856b03562a6c4c288a1097212dc03883170e9210440d842b9801a0ef415c42ed90ce0ae613382838d1a26144b54183801a0c6c0c1898504cf06ac3a641838baa175c0c185d512d620242408b2e83270e842cb418386f60dfc1e88487023904f61dd841c81b309b45bf40cb89e615c44eb82751272179a026c14d056a032a01dc3bf0776036200dc42f027a11b200cc53f092e173461984b5087622bc01d400d8032003439f801b0e56013439e85fd03060c1c43488670b0227544b2418380361cac006873f009a1cf442a86fb003202f437084190fa209e40248a7901e21b0c051c0c10571013600c80a30b9a14cc29f8739060e0cf426084c3100a1454207804c814728ec00c832700361cac051873910d60dd418981a50b761bec1b7874f079202e437040a3867a0d041a98345009b106439a8713141e1b8200cc00d0e7e028c169872f00361cac02686e1003212541ad84c906460a9c2f8889308c21cd200cc72f00321cf402686e1017228ec051800d14aa060c0c98739034a1c2418941938b360134370873f05a6099c01281930d9e065e3b083110cb5060e00c873d1476028c2e4886b0dd214cc39c864906ed028e00c873d0e5e099c006873f00361cac0518495009a1b840c182f9032b0f441a6841c8147006439e872f04ce003439f804d0dc202f420087350776028c51f818389f202e4189889701be00bc5ed82768147013437084010e6a099c1ad88290146065200cc72f001a1cfc00d872b10aa116437d400d83061cf400680190a0e1cba00cc4e909e6006427f873880330c1c1c7858105960204141400d801a060c39e801b0e56228c39a8081070d00360c1873d0e5e003400c82ed0dc10036299872f001a1ce40d288d903061cf400d872b00321b840cb80b914e22d442ea86630cfa1d742218081073a28dc2cb831d148e0972006c72f03061cf41f685810aa6003443343ed80362b04395418380361cac53e8739109614cc5ec830d06220c1c32d872f0306013437080bd01721bec14a8b0b03f603ec07f80850d32021c0c7860b071b183c34743138a7e13fc522401b80361cf4189894f07da100c1c6843b086a1b5a1c6c40307da006c39e8313129e0e34085873910d614fc27f85bb0b2e0da4340440380361cf418988d30e710fb612d801b0e7a0c4c4a785930552) (ReplayFast.packedGroup 6 0xb5a203c407089e1c2c19e8862889f13fc203c4cd0df21bf4227870f0ab6101a227c4cd0df2136c385844f0df9101e38581a5080d113e0d284070e1e11c42c98a8b05560ab441380d50c0e195c53881bf1641101e29f886b15120c4c2e6859b0b760dbc3a786810ca20bf405c840701aa0b2c2028783073a113c247455b833e0094109808909b615d4430855b0a661c3c4b1813510961c44169846c899b1bf40e5875f04ae0cf438084cd005e2e3c05c89a1134a19241138736899b1bf40e5875f067a1c04012819f03961d7c0d0863701521ac455e853304ae26844d288c50f25067e37e818f05c2133437c826d04ae069c0f8819f035e2e3c3af833d0e0200bc1cb44cd8dfa19fc38882d3038611d434383bb09991a1e16981ab0e160cf4190842c8cff0d9423a466b88221c1a331c3bb0315193615e8495030e17d4326851a8bcf0af424a85e68c9b118c292439b85a60b3c38880e50e0d027e1098025059e12a404482f90aa60e6c18a831f013e1c02321c2ab0d05113e16882cd043e113c3154635811e165a314c80f0bfd189633f866f051508f61338a61178208f437444ad817229c415dc71b15da20620f9c4ad03e614c211ac2bb079508be11a822f03a1075e3998602801b075c0064201912200320c1c201030501d6100807480b3080402c40e9840203a200bc0170019185e492800c8c271ea40064209841200321f1c3e30019180e5e1800c81330264006405580aa0032008c0110019093e127800c8407080c00641138226003223ac47500190436086800c8c03274400645fb8db200322f4c8790019179e10086b68bcb1b3400645d3981200322e7cb9d00190f561ea800c838f08040e345b391c600322c5ca65001916065c3800c813b02740064575927600322b4cacd0019159e57d800c85af0b5c00644db89b600322b2c94d0019158e5a9800c8abf2c24006455d8fc600322adc82f0019155e3b2800c8aab23e40064551840224a22a7c9fb001914f63a3800c8a57251c00645258cd60032291c9450019146e46a800c8a27204c006405d80ba003202dc05b001907be0f7800c8417082c006420d841a0032130c2610019097e12f800c80d7080403541f583ea00320f9c1f30019140e10085668a03155c00644f18aaa0032030c061001907c60f8800c854b0a94006426584ca003210bc2170019085610a800c80cb0194006405f80be003224ec55d00190fce2af800c842308440064219843200321edc55b001909a6134800c853f0a7c0064299853200321ebc603101908f62a78bc1103105be15387d3072103ae13c81df0d8605bc0754189847a06221eac4ad11ed08fe52a81a301722d4429e826683f30a9c1e080430721075e14f81d6838312b40e081f9033d01fe13c807f02de034a10dc7570886086c20283fb152e1daa10dc6c50eae0b641718177028a110c14b83a5058e086c11f87110eea1edc283839d14560b5411885d7152e14cc3cb858f07b6054c1ea83d7066609d453586aa87b7163c32886830d5a29ac517857a847f020411f83c3952e1c1a11fc0810bae14cc54b876b073a2a1c3db847d08a2141c51b858f0b2e07142b58a39047e094c0f6c1ed00190e962fe83b486b7077c0f0804900410ca6114822b04e508c60968810841f21cc00641d1841e003201fc2cf04620c7c02481ff03a200fc32642ed8ae20322149c5bd139105560aa800c83a70c4417840af818e12ec23f82d50d3e1a7421d80af06b5072636e80c70e0d03860d082ec8193038404683d30a01023604681d309e213ec0db81c903aa093412b80c903b9072604680e101b606dc27d829309ae07242ca8329006618945c2429389e2074c12b824d001a0a4c3a8874d0ab608b42eb4293849a003414980e1011a06140e984f104ae09340ee82410f7a0a9c0db84fb05d6110c24a87ab07e62b941ed8b8883bb00343ca874903ba110c2e941d3878606dc27d84d701c2036c04681d3039216442ca854506520e943128032839309640e443c381c213ec0db80db0f7a09dc09481d50786190c24e84fb036e0754064c2490f7a09dc09482590c0e0324324450181b606dc3f0849f05d913de3bc800c89bb2a5c3c844bb8f0a11f224ec0ab019902363f0849d093e16640db84fb0f7a13c407080db1642192430786e91642069c046821f103512ae5aa8706811b28540ea85910b2a02341b580330aa21a1c31042ff95620be42604093805e024c19a861b0cee0bfa18cc77306a61e52070c319036e13ec3de8ae5018a030c06f80dd01c2274c10f8649101e181a18cc3190dea1dc457280ab0fc2127c31b4397964218da18cc0d909e21bc418c81a7001a2c2458b86dc863313c437883970dc50bb659089fc812f125c2b888850f760bb418c80970cfa19ec33287770b1e16441d1825c891f163c2ca87770cf6188c18e8333011600c21d4cb770dc50e5e0d38383989200320a3c3830bad036606c84d108861bdc0a386e28563117c56f429b8752124a06cc0b1053617443aa855701b10a6e3718b770dee17442ea853305362a5422f847104a2222c3d68145054e123c2fb839315410a6e2ac855f01b30364378414785361bd42db82af028e0ab439885e4855f0abc2c5414785361bd40a382cd05621db20a3c29b0dea051c3b6436d882a1ec214dc29b0de20e5c1b684999682))) (q (q (ReplayFast.packedGroup 6 0x24403881cb0e1613fc16385db01ca01341d7870707760fd41f78315081e1c041ce81ab148e027c299853f05ae1c3a04fc75d0cbe165a049c41704f21c12046c2f912e60e2a038c0710e1e024414b88f10636175c3888533011a1be4072870706a61c042028a37013d0236038870f01220a5c2eb8533011a23c4388831b049a142428c85970ae20e7419e8700811b0d34038c12f0122056c1328a3b020e024c038808d0a66151410881ed030e072438885b7094d072624a851a825f056c049807101221be41768711092a023429980910df20324176856b0e22217c2d0812f001e12f2046c09309e6056c0388091058e023424a87110b6e2a8c2b889890b2204b410f82ed03c9023604984f302b601c404882c703921c442db8aa30ae226242c883ed025a087c206808d03c9072604984f302b6041c0388091057a1ebc383812f0e022d541ff8401175e1b740cf81850a5628b443b86f8825f0c1c20a812f0799056e04984f30a8e041c038809114c217242e6884b0b3616ec3888681092a179c15e87af06d2168c383895d06da101c37c83b50391041e04980710122041c388815b05f20c1c380801f09f20dc43838b5510160ffc0cf832b0b9a172c1b58b6710322f04201415b8122100c0388091020e1c4424a809314c20af43d787070a8e17340d386f907a20f3c1a283f70fe61c045aa84e9033d041e0ad8090812702440498711020e056e42585470805041e0498711154a041c2d583bd077e04bc00887be820f024c3888025073601c40ed85ad04de1ac40728311020b1ecc38340a1892a179c1fe864c812701c4048849507fa01c4048839b0b8619340488495004a069c37c82bd0426022426484bf061a140a038c4af0122041c0ad87010412024c37c8105093a258c1de8071041e0e6c2548025062211b2038c15b0e02041c08285070a660e742c7856b08b20244104849d12c630cc04986f9080a12bc16382bd161e1c1c19080a10426009403840a1873a163c110856d0e3a28bc535838f0cbe10ec48180a0820b041c048840301261be40ad8701095e099c044820f057a0412107c39d09f2101438885b7107e109c4c48571084a108c29b859512da1824045867506020cd2049c09302b61c042868107012208242028533093a258c1ce858f0ad6083c51b8711057a2c3c27e8706841f14cc0ad87010a1a0b72049c15b0e02041c048809304ce036c20282b90d6204d4054826f041e068427e81b713f90ae62028abd0622009440284fd0cd5099e20181f104da1f5413482108127056c38086dd017200bc2868405095e024416389cb0c920684334826703aa09cc13b821f056e17fc2db809284cf06dc372802505fd083e1cd86d082b7041c18383cf025f169c1de83bf09ee1ac455e849d09e2258a083c107080a0fec38083530e0d041e2a381070e0e295454b86dd0172099a083ca55095e041c38085470b9a1dec21d8675073a141c110858f002a2d543c14107847e069c36e8c3b0df102460488107091d0246083870b025e056c46981070e1612b436e8aed14aa0aec04885c509610246083870b1512024424b84ed096a172453882f905fa166c05583d1064e1044203870682b7041c385812f1512024424b84ed02b6083c25a85cd06de1a02107c12f020e14fc385415b820e1c2c04884970b7624642e5412f8e1e11c42b1858108961f0c10786dd08121b7409783270122041c38584ed0dfa049c15c81c9089a056c13b83a310a20b540dd8b510a8214d4318420f820e1c2c2b184710b02112c3e1812f140a106450d81a90606202437c820f12c5113637e87070f72041c38586dd039206a40af85d901cd0ae6451812f8bb60244083870b09da1bf40938701080a113438385b1025e0ae454b86dc85730e740af874b14560b5415582b8889b1c042028091147e1c72225c1070e16024424b84ed0e22138c2448885081a105425544078e022d541ff83e0820f1bf404881070df206dc2c98ae5055206841cb89cf0bfd0e560db8396872706443a74335873a101419a412381aa1a0a000c001017d041e04886fd0246041c2c984710e1e0ab438883931476072c1a28bd90e020be41ca83cb07761c1c1ff8406872b1bf404883f7080e1c1c2068411072a1b72203c70109e62d5438e844b033e172a1c9c533093a13c42e48963077a0f3c1a28311096e1c0433789bd08961c1a083c6fd0246164c1538555020e12742788963077a0f3c1888624820f048c2aa8105898e017e1378289051607b40838105010a14f4089805f04310d3624c870e85eb13cc115c2510f35067e5d4868106d2241a0b2c16517ba181a091c6fd012213cc12887ad05a21e6c0a281230e1e067c17a822b0fe21c4217ac6fd04a20244279834d05ea16521a6c6fd089a0e7420342f58dfa035422684cd0a7215243d6825105a2048c04884f30ae616241658ad30c720e4c2578c3b0e02101400a82f5069a132c2cf44cd81221bf412882d1028a1eb409184f30f361c3c0cf85910ae21c44115844d118a101e3808c3b0727069c37c422b89a217420cfc4f30a66154c2ac85910b2e258c2b885730ada0e4c20f871112d213442ce40918dfa067c20381a7034606ac37c870b0112084c012833d0a66218438086b10152184412887ad0a0e0b442cb8591024602441158606891f06ac385444f8a66) (ReplayFast.packedGroup 6 0x64403440758aae0a6403a89f90a2e18040b68487090607b447785f4857306a439342b5867e095c28489a1134a2eb434587370e82089c3528b84853f11840064295954a0032149c03b01e203d614a801881e3151c2c3403f883200fa01dc03b04f20b1c0788019151a1fec425854707721bcc29540f1807605dc2e1884b0a8e14ac04980f4807709e40e580db058e00341d283b50f46125401d81770b7e1dbc47f8a55147620dc1a8860d071e19b430f8335004e00c41e0806f00da0ada01dc3a50f460ed424a8019087e0af401d876f0e2e295405d8145047a14aa01dc019076a12541d287a30832012413c85bf04d603c453c82e30d8a00ec44e81ed1436144a02cc0bd00b2006207ac27904ca03d2140c4170795047608e8018846713c455e422f846614c20e6c5d10ab2154c0e6421b81b61f7c20483de8207040c00c420f83da061c0864209947602e42e585cd0b3216ec2a2839309a904ce24f8b6481af04cc1ef80d68407137c2c182cf0641073e151817e839b105c60a418d8b2a11741ce87728317044c0e8417988521e8a0b7c8250e29056e040871e82ab08c40908a2a824b05e400c40f5853e0bba075c6ff025a079203ac557053205541e5813500c21804117816c802f0a7c00c400d80ea06a439480f501d612bc00b800d0dee02f400c818b082a202410140f5801a1bdc03a87ab01e7153429f83130b920bec2dd85b9034a02e43a740eb835601d63d28075002e003437b80b9017a00641ef8797018e09dc0c8860b02de04943a94075802e003437b80750f56069c2a387290172068c308869f068a0f7c49b87971126031c2e4859b0b760df203ac017001a1bdc0d180bd07be00643cb807511260cfc15582a90db5005e00686f7017a006400b87ab047e08240ad4017801a1bdc05e8019002e0d7403a4017801a1bdc05e80190aba005c271400d801a1ca407581a90f4903ae0068729034e03ac006872903521e9407988cb0ee903ce00687290a1a06840d487a5034e036c3b88a3b0c6e0e5c05481af039a073c0798a55118a0cd42a2838e81e7105c5d083d11012281c35383d511410036149879705021e9407a818d0c0a09e410d820f001a03cc07781d90eea0c8406083ff07960ecc2d183e1062e10b2149c00d07bd0a060c687ab001a097a07ac18d0f56003407a87a504bf0d6418940f5801a083c10d80f50092191a10dc00d082d03d6107818d0f56036c10d80f501da09e4060875304ea1e1c155801908562d5a10dcc3b0ee9083e0c687ab001a05e40c280190f0e1d4a0c6c18d0f4a00341078357035600640bc8b56841f00343a987fd0ead07de2ab8018831b00340c685530ab22b1c0e4c417101106360c6800d082e0ce45d086a713722024450418d801a129420b833917421a9c0fb817182e227b2020c29d0031003600687a5031a01043d581c918761dd42838279052e086c107824103f307e4172423b80860f02107c297169507263a984e304a2220c0dc418d801a1e9402080eb89321eaa055ca010c0d003602087ab0356072413c8265034a0034055818d0092028e05180f0815701043d582a1034a003400c82650eea02ec307865501560a9c10d852a8157069427f8279095e072c13a8273018206bc075835b004e06fc19a84b3025d003606d810b001a18dc15380ab04e901062e1847304121d4c13c820f087e010400c420f8b9a151c02a420994aa03545458a01147620dc56a41c989c616020dccb0d0031062e3d281ab054a062c03285e9023a046c12f86be8317080c1f1880882ff02f400c416f84ae0b440a28b5682b7005c3a941258032069c00b4107824a058a048c24d0a8e0242082c3f90e3903960bf80188123142c462407185420c6a00cc0710e1600640d486f8803301c4385809100321b7413c80e5035609942018055012614ac0c286c508e607b4582828d0aaa169413786b90d6217e401e823b03bd024e15382bd07220b6413a84730182024a072c09100321b7414b83a50e2203941e140198122041c2018019054e0af40ad871101ca05bc383839b0776103445d85b706361c3a00cc107003204120adc107012201c40e5870b09fe0b1c15382bd07221c4404380e5009a0a4c369816f04e609d438380c101860eec0c58701073a027c2a0868303721d3a083c071091d0416048826508060a3442681ed03ea07c4083826f0d62056c18d864d0a461c44072810482b70244201828d03e2041c13786b103ea07b42d580db0796056c20e83090ec1056e2d583cb08120244132840f0e02056c4b183ad0866119c22380851456016c0a2892682b70c3c3b041078122100c14540a18ade104a00cc09100e21c2c00c826f050209b414386b10356099457f81d08033024403881cb0e1602841cd81ab08060a240f6810700321c3c2ea82d70bfa14cc0ad871080331024038870b09fe0e6c0e5853f02b61c442d88707037a00620adc0710e1613fc04882c701ca28dc04b4107812201c420182650e1613fc24b87bb03960b1c18d81870e1e072429f8711154615c415a81e48143036c3f580710e16041c0d5809100e21c2c132840301421c440728707077610341f787ef085e1ae418a853d110a0cbc1e88b3b06f60862050c091092a14440504107812201c438581070e2223c4256870e825f0ca42c8821d043e09ca083c0db0fd6)) (q (ReplayFast.packedGroup 6 0xa3c03080ff0d81037e3b981cb0ea2310413c804903fe13940408096800709ac00183d30f460c9c1b686f50172069430d867d063a183c0d5821b07d21d4405e80f306e6291c02686850db609cc13a86d30452037c2f183310b7a1c22001c26b06da1bd43d181cb0f2a02e444980c7034a0acc13b8003181d0db63d183e90ea209e40d582650806015454b87950102061404982e484d70c9c3d183e90ea206ac1b684030dea221c3ca83bb082209ac03f80850b162cec1e6436d8f4606940d5832707d21d4410d80b9017a29c430a860f01e60db43ca8893062e031c1bf868486db02f424b832707a60dc4342802b06e605741cf8ab105aa0db21b9c40d01ca0d521b8c3d3092e1d2c01583df0da62ac41b6c2fb0c5d0d561aa83d086b3185c1ac436b857e16021b4cb8d1012173a1b3c06316ed0d761b382fc86b70afc2ea43598a020e221aacb3b02390d4e36080ff022d0c3e1878714869b0a7c0af82b0867f0a7c0af8374866b059415642e181921c9a119c2430466021209fc40f027d066617081988587198c161857c865f09e40bb82ee865b19bc3674151877610340af829f02a2171a085c24f010a075c3a881ab065a06a421c8a8902150cb602e811a83af17542eb81d7124206ac525432580ba0062191cb3b02350c3e16981a9034e1d34116849085a71d443b88824859b15ac0f241eb8a7e108c61984eb0356163c1d184eb0b22125c0978a9304ba06ec330865d03d61942147c2d903e20044081828e859303ec146421d843a165215dc5cf026904fe331857d027e202415d42c587e20b0e09f82ba858315ac156418981fe0d520bec0ff0ad1011e0be804707560174053411985620624157410b817606941eb406b821601aa084c10b0211006608c80188237046c00c4117822e00620bec17d003105a60b4801882d705ac00c405d80ba0062030c061003105ee0bd801882eb05d400c417782ee0062151c2a300310196032801881fb03f400c40fb81f6006207cc0f90031044608880188203040400c40ff81fe006215fc5db09c50af62ed84728577176c23740578bb6015a15ac5db0b0900362fc800c856317c400642af8bea0032156c5f300190a762fb800c8533118c0064295892a0032148c323001909b6234800c84ab0b0c006424f858a0032121c2c1001908ce15f800c844b1194006421f88d60032103c325001907a615e800c83af17b400641d38bde00320e3c5eb001905b62fe800c82cb0b4c006415f8b6200320a8c40f0fcd052e2838334802309b400840998b6a026202dc4030bf500e602d8038822b129411940f385422c8a05bc2bb0b9902ae38186d681072a2c055406982da0062031c08300c6277c00c89a5028a069c034408390fa1eb4166807580320514034c557053218040eb851680c7057c03a81510592018c00c829d0f861fc40064063810605940af807502a20064164814b028a0a9c07980630e4e02dc03483df06222e841968aa70f2a0f3c20a853309d2084c1d985a30ee616442a1858d0ad6240400640b7831e0cfc54586da80d3196c1ef8795026a145c1b680ff0ee602dc1488115018207a402882070a661524034808882cb01d40a88019028a0a9c079832f053218042a7407580ea0ab4006407591160a9c0af80bd00ea00620afc0830f9e0a9c4d6824b02be269c1ae833f01e6018c16380bd00320d342af848b0e4e05941a287730a0e0e7451582d5088e04b42fb862b0ad619cc2c783730889059623d8717088e1dcc616881681e709540b280f3017a006405c8063095e141c15a81c7061e2f64188860b031e180c178416581e602f400c80b900c612bc0b2818f0a0e0ad430581c784a21e04445416580c6042c1de841f1476071c2a28681118205920e3c3bd10960596006845f12420f3c08081d281e702e403180bd00320cfc0b280f3077a0f3c18883bd0cb61ccc1588295053105962e1818f0c221e2c00681c70aad03ce0798063056a1c6405e801902ca0c3c128876682cb131c04482f50c0504c622f800c81e70f1c031408380c60fdc1a0821a80c7018c0d5806306ba020a04dc8ff0455020e05e801900c60944445833f0f5a020c3d1829d0f862bba041c14b0a8e05945ee85c90b9a0894121881880c702f400c82af0106018c14c855703ae0d4c3544063865e020c05e801902be1f3c16882a704820a642ab89f901e61aa4030829903a208642968a6d00c6046c098809a81e70a642ab89f9049e2b8457f86a8810703cc0af82d1059a087c155808281e703cc157832f017a006414c85570bca180c36083538c0205b41618074855f02f400c82af01e60d3419782990aae075c36080610c0205b42c582b8869b00340af8858855f003405e8019055e057c168824105320cbc2ab87a31096075c29985670d510abe00680bd00320cbc3d182af0e460a642ab81d70d520184300858b02d90cbe06d82a4861f1274278838882ff05fc187432b971a1752152c30f065605fe0bf82a50bc90cae18782d707b61bc41ab8b8d06150c3e23886170712140416b430b8bca0062181c4d10019026e03081d10b6607b404d41d784de075a17fc0bb0e9d0b8e24f84d2824720dc51d8a551402048a16ec1a305521c3216cc29900310aee2998658810702e404142af855e273c5d687370d120b320c8c1f50d2501a61858521062e) (ReplayFast.packedGroup 6 0x4240d581788213096c13c81ab052a100c107810d051205cc2d281390211096e27f829504b6090413286c305320a742b5845c84b706ac092424b852a03d415785a50715090e07280f505d5042614a8403041e0a24146826f021105a60f4802a824b039400b82ea8077097c003803b057103b60b28291055900ee01d80d78592001a023c40d053e054406b848c807700ac0728017052a00ec13f810d04860bba01dc02b01ca0a5420b835507a2124c08b833b007500ae003802b008e0c0c2e8853301da0e7c12881250fd20362092c41704a213fc445814512de124a076c3030baa06ac5c640478056018c003802b008e1bd429f84ff062621ac4698787074a164c1b785bb0b72096c1258642808f001c0d5802b000e0d5c015841702d204945038593054e011c076424f8ad60032023c37103be044c02341df85b2093c0fd80848057001c0d5802b073e1d4209cc131055d00ae003816902721b8c29f84ff04fa00ac18985cd01720694313402b825e102c16687491126243c06381af05fe009c01581df0d56047c08942ff81ce1fb435583a10c690b36205832702be0a7c19f8151062a007c060837f04ea09dc15386ab035e003408f82db013900862058327000e13fc449890f035e008412081130b2e047c1d086aa80430a9c0e581e103be008401381650fda0b341564169800e08ec38a835702d10b2616481a508722a2417f432b88720bfa192c50113190b262208bca82d305a411d871500c61b7a160c321026d0a4e031828f81b21bd20b4c16904bf06ac0034169827208ec0b48726847706a4003416986060caa09cc25f000d03b616c835480a3093c0fd836d023900ee24680ed053e04e200dc2a70581001e0b4801b00a21e8c00380bd0de20a4c02887a3000e006c05e803b0de105a60b4874c838f056421f87168077100c01d417984ca184a0b4c0510f461e1c003401b8e4601443d18771000f001c00d8051154a1e8a003c0510f46006c00386f1047e1bc400d88cd00c61d34072829500c61d340f480f5022e0bac07d86c28137039414a81e901ea0ba2003c01b02d21d34003805102f1001e00d8169034e1c8c3a680510f46105c41683d1024a0bd4115809b02ca13a401f87ad03b20a9c251807b06fa071c19b800682d305a400d41f1854e08ec119416980a21e8c0d382930e45006e0f883e903e20a3c03186f1058e014416c82c902ea05a4042825503da0e4c14685af0916006a164c1f706e907c60f883a7051e014415e41f18e9a07c40bd816b010a14940bb8017072207b4173828d0222162c13f41f18e9a0c943a6801705d60dd429281f105910e6e0bd816b07350e9e3a6801703d215541ba817b02d614941cdc085072707b4146811103a1090e1218524851f0a3c1c9874d01ca005c2aa837487271d340728325802e0c941c8428f80c61bc40928417140e0a3c1bac2d9022e047407f837486fb23fc279841b02ca123424982ad02620e9c1be4355882e0d52192c05d02390b7615782eb05321492028c2dd07360c943a683af00c61bc43d682a71116051412880410bae0474299805107260f9420c8a06875f0ebc16ec3250e9a0e6c12882d105ba164a1d7c3250e9a0fa418181b8874b018c3e5859287370c943a683a500c61bc41cd83af083211c430b815905a20904404856514d90ebe58b815900c61dbc44187170b26096c125843d0556181c33a862306020eae018814a874b0c943a683e9073f0c0c2c0439b864a1d3403186f1171a185c2eb850114da0c8e40488670832040c1914325864a02f41cf43258162110c0b682c701021e44192839b073d07e613c8177022e03ec36181f8873f02c40b6844301021374378432585460b5c30b850114da040c105817b09420acc337420b82060c9400c839104160a321cdc05911461dba1cbc17b0eb10e4e3b788ff11890e2e14e8289055e13140b2437d852229b200dc29d055a057c00d437b80ca04721bac0610d510dce279857108b909860bd8084830f0b9c1748261030d093e127837083f709540fd437185b203ec145436d80ba02121a6c62b0a9214e432840d181a2018c37a40d189da125c37f8327003e10145bc80db01a213bc18b82ab04e206ec1f083b714e218dc3038883073e23ca068c3e90f2a057c2088b2501a2111c2bf814502b20b641a680930d810d36153855486630a6436142b388e2185c03085d702361404081800a845f018c3a4413782ca0a441178136832f00940b286590a060a44039834d0641043e0d387268127018408e40558ee601543a8806301aa05640938a0101261bd202ac0bd00aa1bd2049c10f0c3a19dc15940558ee609e40cb84af03560084132840300aa14ec049855505ca1b04362826f03f707b41444197873a08a43d18197069202ec0d1861b0c2219dc0fd82b3873a101411487b7002a2a5c18b8794832f09e4132840300aa0af40f482e50d8a07b40cb828884c72fc43d142298a0e1dcc27f87a309e60cf2079c0630ea1037e120826504c61b0c362811f0b7e1dcc2838405073a06342cb83290a3e152406f80fb022d037e05d81a305fe184421b80790c0d000e3d183e900061d440d582650ee6037c37a80bd01e608a40408795081e09ac0e881f502360f4408186c884d703cc02e806107221554360826f01fe1d62114c0f3082a039408e8117140e)))) (q (q (ReplayFast.packedGroup 6 0x1c4066872681c7001c07180e7021600641f4875104be10540c482d68217001c071810a81ff04741e8811700c203fc17840e7823e039c00380e30032105c12f83e90ea20b5c12f81899012292a073c00711fe038c07341799096006208fc01906ce047a0a9c117023a03fc0308516823f03440858751051e097c238858105ae0d641de83cb090210cc05e81028217001c27f80e681d709ac08e40e780320e1c00140e394fa006206ec007003213fc29f85b704be125c2b88aa301d6262206bc0bd002d034600c80cd94fa001a062c2c507d5030e04281ed0519030631586070c1e195c0df8b12815f08dc15a40ab85460c6a051c0bd0751023e0d0838c806b0b0c013857c8057000c3934027885e045a00ec14d02ba11dc0474019806a02f401a8007004e097c00e802b003204240d484090a7e069402882c7048214942c8811f0652028a00cc0070352007412f801905be013a032c111051900660138035003a097c00b80db0b8609fc13281f700ca017410c81d103ea15841bc8019124e0622032c25f000e00ac00e82c7004e07dc132853f09fe005c2e181df04de0694055808503da162c108806500c20d842b040ab823e102409780a383ca028c0ae83a314d602bc07340a38bfe02aa04ec01701a209a40858524806b001c0d4802701ae00d2028c01703d2013c1724035803a097c00b80350dbe09940f481f7009e0dec028826f0d7a018400c828703a101461458289020607d454a404f83d2005c1cd403584be007400b817700a20474030865a804f001c0d48027017a007412f81790e4e0994013800700561bd40d28109006a013c3b98405073a02ec538860f0d5e18fc32a80a304e60334153809d08061ddc29581450f69028e0df8329043900d60bc802b003a09e412f8265004e00d402a404f83fe3102024c579019900d602484190145009e00381a9000e05e4015818b0dea102400e810904be00d4013839d017206943078655009e09dc40f8274809f03140d280c7018629c4307869f0cf212ec18e80e30665009e39384090ee607fc0a9827704ea06bc113804f04ca005c05c80c101ce009c0f140c1828a05740a6837b023a045c31589b100c20404307818f0d8100d60bc800703161bd40158409003a042416384970f7600d40d2819d05ee06ac36d807d846228aa036c0c101ba225201ac49708121eec0d280b90c1e18840ce81ab00fa039c0368034835705740a680aa833b031406e807d8812069405c8b510c221b6c34d83a305aa11fc3bb89110889013e0b2804f052201f20c5c00702f2007412f82b902fb05dc00b827903e214aa0bcc25f003a05d60b6820082cf005c132832e82c705b42ea41538182031c3318794828305ac130410b846605ac17440d185ce0bbc0bd823281571aac13a40a5817a1b9a00ec00703560072010c8670ec230441e7401d8042081c00e404582be018410b82190a5e044c10f82b0807b0d84011c26f02f9007600e8021054a2e342eb85010c2e002e01180510016196a011c10300a2046c030866e8043008405e8007003a2e342eb8a4b0206075c14582b30cb5008600e80450056001c371803d004213fc1e980230b8611c430b80ab0e861064024844f092e12d417c834310ba0ec4052856512d502ae24b83fb06ee04143f2880305f615b40dd83510d8e17042cf402180421b8a04ec39d025e165c2c781bf048e15ec13b83d902a5008627f81cb08e2008430b896b0bae219c404853305f210644ec8743073a052c11085970b1e29ac2bd825d0cca1ad201ec6e3152e1d22010c50102e500760108063004201140158007013a0d5c37a81cb0b262a2c50080d5034a181c31b81f70cae02a459086c1037e018401e80d1003a0c243b9409d804200ac055800680730864108805d00c2067457540218056122c0038751008a00e401081cb021610ec3a1853f186602f406d84ff04fa04bc04e8497096a0bf42dc856d03d5027616c80db02ca07fc04e8749081e15f418f816703a620b4039409d8396224c48782a7035e0ab404e856b023e0792085c53f186613fc204852718060bf40bc839902ba0534047c3810b2d008601580bd05b2001c06d853f09fe01141ce82210b1e15ac13e80210e92057c15682b1028209540858085050a01740c540398ea2122c164853f0dc613fc0ba80390e861164107808f024304bc0908162807307dc20c83cb0b5604d40ef83090071083e16c839d1456163c223856b00a21694158417587ee0fec5c5404584761c540318007035608ec38a804502ea081e1ab800682eb1b7c5c685d706460fcc192417385220642028c17300a10116022806302e905e6619847f18060d742934175808a02f40b7404582ea00ac11d8727000e1b7c164827b0356011438c850507ba10142c981790b7616e42e282a90556152c55b8682808b07dc20c80450b5609bc50d86a2808b05cc02281de82f3164c2e685c905520aac21d84350b3216e425a868305f2021c3b081de815721ac46985930b7616e421d82ab015505d6003816f05921d420b9c17503bd05a616987148273081c19a4125852a092c198824280771eec341402b807600ac14b803b00560a542ea410989fe001a01dc00703560424015803b052a05e2084c109000e00ac01d82790dea05a405e829503560994092410982d200ec0158007052a) (q (ReplayFast.packedGroup 6 0x19a036c5070455019e08e820118260c3a009c0090752018c3a881e3061d0026004801300ca019c0368201021d01b60e48097030a105c0128213031604940d58529034e1c9c13c81d9040603bc0f086c1019e1b0a033c065004a07242018011802226c40d582228023009402d811500221b040cb826f00cd01960408a970f29013610080250112062c294813f0a05004e0048013154a105c01280a300ca049405d81c9118210e41e581ab088204d428e83c8802700240f18aa5012e2a340bb80810b6e009400b837b009a016c27480130ed61c7c4738423080a2e5428e842702aa104a009c3bb08220b3c06283cd05b6004c0c4819080b7062c0d981aa809b05dc01340098012013437a80bd0dea025c02d80e501ea043c04b802504020674044818b027e140c294820306a5016e10d877304520094040839d0f2a0b3c04f872704020224046818a804f0ef407a8103004e10ca026caa50013016c37a8009017a0132004c0970ee608a437a80090e4e099c29980e30172023a026c6f5012e086c3b980770e4e2e5407d8081009a21c43ca831512b60eec167806d15b101de04b80250402067402586c0801300241008265036601da02dc5b703c603e402d87c104cd04762db87c10425046e284843081f323042208815012702f436f406595fa03fa02dc09703c609fc00b811b012604940c482f100b6039408b811d020203e402e81ab0a4a02140f7821080b709fc15e806500b5024e04b8093077e0f3a049c017032a039404985168237005c01281b30426062c0d5812505e2040408b811b101203940b5817b041a107415e8085059e08e417341e395fa022203bc2010406136403b82b48097075c10081b303560994012819d002e040408b816b02f6012c04281c503c5088e0b380fe8007088c0014007800e098a0e6c1cd0005045608a800284ab2c0400140b7816e000a046c08d0005077600381dc802b001c00a424d957a000a125c3190005092624c800284870e0c001423b8922000a0edc1db000503a60748002846f1b2c00142358da2000a116c007071d089e1168002843b1b540014217868a000a10ac3850005084e32c8002841f30ec0014207860a000a100c213000502260448002804b009400141ff800e0c020fac42d000507c61a0800283d713dc00141d78952000a0e9c82b000507462e98002837f26e400141b38aea000a0d7cba1000506b658a80028357228400141a9930a000a0d2c92f000506764308002832f13c400141938aa6000a0c5c4bf0005062625c800282f3001c0d64167893a000a0a3c559000504fe1868002824b0c440014109897a000a07fc4c1000503ae261800281cf0c1c00140d38a2a000a068c8cb000503360018025098204dc450407f8006104413c817700fe034c36181c50909019e0018025157a099c0c8813500ce16b2051c185082e005c07340a182620ef41a7402b80060094015409f800609340128773031a00bc438856b0f8a075204bc33d000500fe18e895b0cf6057434f84ba806b06cc1248b8e805712fc1868196803307a40924007895e000e00183e90031000e00180d10ea2033412f836b0031000e11d80a10006033400c800704be020401584ed012e113c51b402b8032033404080a1000600ac54b871e8057028400c80cd02122a5c13c8081006a097c273876b080a0e740aa8a81089e027a001c0cd0032001c01a800309da2a3401540038032033401a8b5d00320334040803500062a343ca4003819a006401a8007007e028c2828a8d0005028e01a80cd00322a343b940a1806a006405180cd0032001c07580810dda042405084050dce04fc0d480968143001c0d480cd0032001c07f825f0212020415080a1028e025a050c0cd003203ac07f825f0212020437682a1006a04fc373839d02aa2a04452809f819a0e7400c808104be163c050809e81ff033400c803501d62a3437a40eb817a00d2050c56f014100d601a80cd04be00640758b8d06b503ae07f803502f203aa07fc03502ce03ae00c80c187d21d42050ca6b014100d600381a901d6001c01a80cd09fe0b1c0c481a502ba053409780ff0181062600c8007006a033427f82c7009a03fc00381a50032033420484ff04be013409780c103ca02e41d1860f08fa19542ef8c3e81d703ac12f844e82cf14fc00340eb800e06a4068872704be005c13580eb02d605ec2c5808480cb005c0b5817b0a4a0e4404281ed00ca085206ec16b0a4900d612f801702ce00d416381890dea08ec06e41898032097c00b80cd02ee08ec04080d10e4e1e5413c852b08220a9c470403584be005c01a816782ce185c2eb850106162a520b3c25f002e05dc08e809302ce2cec43382bb079d059e20c836904690286066839d080a001c199814b063a0bec2ee40358476059c37a86df0032033404086ed000e00d43738505080a028207bc37b0312045a050c0190b6e0334003853f073a109c097842302aa02842c7403584be005c0668019006a103c0ff816b02f620b437580f682cf08ec12f80cd0032020414182bd02cd06260818a94823f1064208876a821709e4132852b054e0e44267827281ff097c00c8007092e15c43dd81e481f7039400b811d022e017407d827f0722149417240e384b2064a066c0070352006407180cd07d21c52073c1f701fd0336071801904be) (ReplayFast.packedGroup 6 0x4442c5402782060e5c013404380d60e1c021406b808601ac010406d8bae06a40a38a9480d7085c451800705da056a026c12f03c9010e02580d100860134033c0bd0de90136021808901a6010c073843f0b9a14cc07540438086012e073834680870344021400981ea0022023c1290d5500a600384fb034206dc06487bd15ca2c4c19481290bfe183c308802902ba199c0ea83c50aee0ada021c007042e0c9c02186f50e4e06dc487824a8087085c021823f013d010e0738017008607ac00881be8087039c01fc3cf0b460f3c3b085a7077a04d4126811502ce1fe2012ca830e31004e13582188023040c105800982f605ac1c880c2800f001c00980250086059400484170606019c0e64009809a010c003800902ca004401f85ab008e089c12888830086001c0b2804d007e16ac02080478bae06a40a387f8807f013404b8043008e012c1908165007e0f3c01281ab031204da026c04302ca0ef411a82550cb500fe012803e808f010c04b804b064205940128201033a07d40e181350cb608d2021c007008600240098011009a073402385d706ca060a026c0430392004a025ca970025011e0a381930711010e008800700120afc0dc85d51112089a004c0070012008201fc07b0332011a010c16d016100260038011052e0c6c0048021034e056a010c007052e0c6c0048011002600941078201033a0c84560814703260eb4010806b03020e4401f808111cd00fe0128201033a00442a8866f043a02bc144402182ee008401381aa8013004c0128411059e0eec03381ad0011006e5c6823a8023092400340098026009420882cf09c20312003c0070022002400d803f061e010c0098417034e01b40f88718807f00940098165082e019c14a818503d203b4157813903560a64074829b0109001e0088009000e00fc021c01b021d00fe00d842902d1006e0b28201009a00940398013041e067426f804b0641001e0088009003605940878229000e10141ce80768037004400481650036025c08d81a70085006e44e82010026083c012807f06420262008c009007e0044009841702ca0094033807502ce065c4d84011807e00240b2806f0e4e025c3b980110ea2122c2c9801b134500462018165004a004420181e90aaa0ef43e485ad04aa0d7a01fc009007e004c20b8165004a019c03a8167032e305203ac0250026059420b806702e601d2033c3bd0f92076c0d6835e807f002404b803f02ca01bc0b4811b00ce2c5c021c0430e31019e0b28013004a0b640fb8067049a05cc09a85ad0cde01d60d580fe80df0094100819d03ae11d402d87c905e100fe0b28013007e061414a81e908060b7201fc097002600940f484030aaa00fc0338321049a012e5da86ce807f00fc00981e90806155402580678a66059c0cb85cd087e002a025c165004a093406687c906bd011e012807b13c601ca021c39d0026036c52a8a3b106e194411686210d5a052c018806f0116276a01fc1650026009413c8201033a099402d81e703c20ef402181c5038616b411980850d8a0d7c05a80b304da050a01ac14703261fe2017c2a30bad00ae09281948027004c015802f01b20c0c2ea80630162089a017c645005e00d436f81a702ea0a94371403582ca00d4373839d0a0e01da01ac025040206741038237042a1af2017c17f012e018c02c8743039e058a015c013008e1bd40318751005e00d40d3802b0e4d00d602386f500c61d4406b8295009609fc0f48186805f011c37a80130c8a025c3b9816504520e7403b872710e200bc4e58035007e031c48782f70d2d004e00980670492036404b807500c6016203ac063070e1d0a033c0670026092404f8067012e004c1248063034e016438c406784021914012809703ae042403a86e70102141c1ce80670dd901d600981d70402009408481930356025c0ce824900c600940408059065a1daa033c2cf0119011e2e180670012011c03a827d013a0c3c031809f834e1b7a04ec09702ca0094100819d157e062c0e1813505e20274190899f02a102761008165004a0266026807280eb011c0338009005609fc078809a80570a5404b82010055011e0338009008e09f403a80990f0e0c3a04cc09702ca0094100819d157e016c0e183bd014204c4400835e80eb0024033804704fa026404e86e30dbe01d44d2409d80c60c3a04cc097004a08040ce81d7157e016c0e183bd02620bc40808432808f011c0258089817a1dc436f404b82ca0094100819d00b619bc0504047852a025c0b28025013a011c13f8321040206740eb804b00f6070c1784077811202340eb406780ce09f40048077047e069c5308a550dc61b7c2878201087602da03bc08f0dc605a405e8076811f2a2c0914077812e0094100819d157e016c0e1813510120d7c20e8101044a10ca033c009004a025c03381a7047e295436f823d0402067405486bd009a080a033c067017a10fc3b880b704021b7a033c09714aa28ec41b860d0c96009403380771012016c01283d1079606ac0c483bb058101de00b8097083a01dc04783bb02ca00941e78125035606241488137034a07cc1f38517001a02d404c8116811f0eec00b8025044a1b3c1e7843304aa062405a80fd05e214940cd821080ef00940c581250cb61b3a033c097004a072c100819d0096075c0bc818f05e1002600480c10012))) (q (q (ReplayFast.packedGroup 6 0xa4c0054005800a002c44480110012002c002825100c60b440a28041022e040c0364011800e002c17a8005800a0064008839f001100460088787001500660058019054a002200cc00b002210fc51a81c70dce039c58b85cd012614cc06980ea8023001400d8009002207dc16c8153007e01a4092865b03f5002600486f48023002c008883714aa28ec00c86df04ae1b5a00cc83714761e34327863b039600060008178802f0e54003401180c6002e001813d000605bc001800b0dc60014003800309e6085c00f821b0e860cfc3a48317175e067c00880170ffa06e200bc00311861d42008c007000613cc00d82090ea1002e00186e3017a002a006c2490ea1002e001816f00061b8c0058003047e002410b80590e85002e00182170036122c00180070e861b8c20484f3000a09f40de822f05b2057c0058119044a087c0e881130071002e16c81f7032e011401e400580060ea405e8003000a002c1d480630006069c38a40058006002c1d48063154a002410b80590009002e00183a90016000c031816e8017000c1d4800b0096086c00280070ae2000c00383df003a08ba005c0030752018c00d80090396001c2db8409084615c427985e108a2109c0268537002d002600180f2800b000c031874280070024002818500060a5402184170c8d0016004800b051e02f4002400b800e13cc02180090006007c0028b4514760cfc05280bd0dda0c5c099832a800b000c004801904fe026a001c00705da001c0048043000600342b884f30016001438c83ff00210016021800507fe0e1c3b94005800e13cc0218005000e15c43b98011862e2b1401089d680170024001800d154a06140388011000e13cc2b880430b6e002c58e8718804309c426b400d80060024006800700860f4c3ef8571051e001c02180c7017a2b140558772801b2a94003804300060f4c3ef800900e215c4006828f0ee600760638ac4801b001c00180090ae216dc4c48453001a28ec5a280178c12193c003817903760b8a006c0070b6e262422a8453000e15c427982c7009a14dc2a286811181000e0048003030a0f7c38f800d154a00143ca40118e4e0036201810a8017001c55182a7080614aa001c009001a000c00583870f29000e00386ed0ae20b1c0ee85b71546178409680bd000e0b1c0ee8aa3054e1c7c2798571009a14cc001400d80120f7a005c0070a8e16dc1b989051312215c1228253025a108430e84568013002401080070012010c163800d01b600440078027080a005c011800b01220072011c00709e610fc3b8883714762954453802500f21664118803a802f001c17087270ae6005a005c00b000e0e7451882c7002f00a4003400b802e05dc0f4855506f6008c1b1800a804f001c2798043058e1dcc38c81a70ee2032457287bd0ae604a435580870936077c29985a9021100460218011002a05f400881cb01b600740f4817704f203d406f82e4803b001c2798547106e28ec52a81b10ca21e34310867503fe0eaa00ac007080a0e742798055087e20dc51d8a55114e01e423f859902921a0c5398a328023010c3b98011113a03d40fc401184ca05f421f85cd03d2100c29980270a5500360048043058e24cc008827f002a0e7401580bd001a0072015c0070dbe28c4014c1b715ca1ef40168046803b001c2798011002a007417087270ae606dc57281a10c5100760f48007073a13cc16381bd00521c7c0af8051048214942ca821f049d005602182c70ee61b9c01487188023001c02184f3058e00740088015073a0d2400686f50a8e20dc51d8a550362048403e8682801b07a4003804309e608fc0de879502be0e741a482c7005628ac16a84470462116c00686a10ad618b4129818c8057001c0a6815d0d561d2a00ec00709e6015421f80a5106e229c51d8a5500f21c5c2cc814900750046132801700220074015821900060174119402b802e09940cb804f01ed0076003839d002e09940e584f300860b1c0158233010e05ec02e82190a66059c2cb8221003a0eb432f80a7029a04ac3ec402b800e0e740e584f3058e000c2998459025e163c2b5801d088e08c4006865f0b4a021c0ef401d800e0e742798a2b003a11e2001c0170aaa099410c805f00c2000c17880fe802307a400b8265008600ac0b381970022208a015c5550432017c0308694804f08440f686c4802b1dcc11f86e68013002400a802b0086090c003857109ea032401387188057072c02182430056001c27980db010202ec01381a3023e1dac30780cb0c421a1401b83a304a6014c0ab809480570a8c0fc4027800e15c401340158012005400384f30ae2010c12180a5004f0e745f78a36802b00240038043054600bc01581a90a66051c51b88230cde009a004c009002a019400380db151a1c9c04081b701c1019600a800900ca001c02184f502ee16dc2b88aa313120af4153806713c2165400b89ae80cf001c1ce82f30e31008e4c6811500461a8a00ac009002a2a340334015800e0af42b8827f00860b840358aa3002e0a9c08680dd05cd00260048015151a019200ac009057a03d40bb8279065e0ba4361813b022d004e18b8014801300240038043151a0152004c007057a010c035801704ca00243b98a370a66004a004c007002e2a8c1538009021901ae00384f30ae22a940c68773040a28da004c1410012) (ReplayFast.packedGroup 4 0x140018001082e0ce40d786bb03a607240d582270351002600180090ea2004451d8b4508721824320864f000e002c0788179017606ec0244009800a000c003800b0002105c0088a9705020f443a483bf035e0bc41ff8317031e1fd2000c001034e00340008b170011003600580010342005a000c001001a05644458249000a001c00080150e4e083c02a400d8022001c0018405002a1d442798227000a000c003800b002a1d441ce8a970bae1d242998317048e165a004c003002a0032000c0050026000454b8019001609441688161029e2a2c39082cb0c3219dc319861f017e00c4004834b03fe052c3b583fb089202b2000c01300160354041863b0c9e0002009c0050006001c005801500221d4427c840500362a5c3a48317073a22dc5d781050692004c2a4836f036211fc0838478802b170c00a801d000e002c4d2814f01aa295441b8a3b04ae1e3434186230ae606d44d18032803b000c1694015800e00542028011024e048a00ac005000e13cc00a8a3b106e295454b822b0027000c00887490c1a19c40094015811e0052009c007073a004a00cc0d10009005600180050b861c54008820f002a002c51d883714aa18c431e86530001004600180050e2a083c3a1400b81b60012004c00704a213cc50080d5069a1fda002c011000a)) (q (ReplayFast.packedGroup 2 0x422005c007000a00040e4841707a206ac0e683030796168c5038035067206bc28b81c100ae07f447a4003800e000c279800b0e4e08ac004c005000e00040e480088017001400081c9082e1f6c0d783d1140e145c0d581c102e1000e00280070002072400181cb034e0026140804b0b4e003c02d40038012) (ReplayFast.packedGroup 1 0x81cb034e0022000c005000e00040e48417000600641e58a07105a168c01a800b001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469819 : (runProg 6 (evenMask 217) (s2469819,get4 s2469819 0) p2469819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h3 h26 h27 h28 h30 h33 h56 h58 h60 h64 h90 h93 h106 h110 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2469819 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1076,Z2232,Z3306⟩,⟨(R u71 Z331 71),(R u93 Z1479 93),Z2467,Z3663⟩,⟨Z632,(R (R (R Z1737 u2 2) u33 33) u42 42),(R u56 Z2659 56),Z3968⟩,⟨Z801,Z1958,Z2850,Z4121⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1139 7),(R u37 Z2278 37),Z3352⟩,⟨(R u71 Z368 71),Z1541,(R Z2511 u33 33),Z3754⟩,⟨(R u7 Z710 7),Z1813,(R u37 Z2706 37),Z3992⟩,⟨(R u26 (R u18 Z866 18) 26),(R u56 Z2030 56),(R u121 Z2936 121),Z4153⟩⟩,⟨⟨Z183,Z1182,Z2349,Z3425⟩,⟨Z493,Z1589,(R (R Z2592 u82 82) u122 122),Z3898⟩,⟨(R u71 Z751 71),Z1865,(R u56 Z2765 56),Z4066⟩,⟨Z944,(R u121 Z2102 121),(R Z3129 u29 29),Z944⟩⟩,⟨⟨Z290,Z1210,Z2414,Z3546⟩,⟨(R u10 Z550 10),Z1651,Z2643,Z3941⟩,⟨Z778,(R u101 Z1899 101),(R Z2800 u120 120),Z4094⟩,⟨(R Z1018 u82 82),(R (R Z2194 u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1018 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1105,(R u60 Z2242 60),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u7 Z339 7),(R (R u93 Z1495 93) u125 125),(R Z2482 u110 110),Z3670⟩,⟨(R Z647 u69 69),(R u106 Z1753 106),(R u60 (R u56 Z2665 56) 60),Z3973⟩,⟨Z806,(R u37 (R u7 Z1974 7) 37),(R u56 Z2862 56),Z4129⟩⟩,⟨⟨Z158,(R u7 Z1148 7),(R u37 Z2290 37),Z3373⟩,⟨Z387,(R u27 Z1558 27),(R u121 Z2525 121),Z3811⟩,⟨(R u7 Z722 7),Z1825,(R u101 Z2729 101),Z3998⟩,⟨(R u26 (R u18 Z879 18) 26),Z2052,(R u121 Z2943 121),Z4161⟩⟩,⟨⟨Z187,(R u56 Z1189 56),Z2383,Z3469⟩,⟨(R u27 Z509 27),Z1614,Z2604,Z3914⟩,⟨Z762,(R u37 Z1873 37),(R u56 Z2769 56),Z4071⟩,⟨(R Z969 u91 91),(R (R (R u106 Z2164 106) u110 110) u122 122),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z969 u91 91)⟩⟩,⟨⟨(R Z296 u69 69),Z1222,Z2424,Z3609⟩,⟨Z579,Z1655,Z2647,Z3949⟩,⟨Z785,(R u37 Z1907 37),(R Z2805 u120 120),Z4104⟩,⟨Z1023,Z2207,Z3244,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1124 u82 82),(R u106 Z2253 106),Z3321⟩,⟨(R u7 Z343 7),(R (R u93 Z1499 93) u125 125),Z2486,Z3703⟩,⟨Z680,(R u106 Z1758 106),Z2677,Z3979⟩,⟨(R u18 (R u1 Z814 1) 18),(R u101 (R u71 Z2000 71) 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4141⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),(R u71 Z1165 71),(R u101 Z2320 101),Z3386⟩,⟨(R u65 Z424 65),Z1563,(R u18 Z2548 18),Z3823⟩,⟨(R u71 Z733 71),(R Z1842 u164 164),(R Z2748 u125 125),Z4006⟩,⟨(R u27 Z919 27),(R Z2061 u120 120),(R u121 Z3037 121),(R u27 Z919 27)⟩⟩,⟨⟨Z247,(R u56 Z1197 56),Z2392,Z3495⟩,⟨Z523,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3924⟩,⟨Z770,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2778,Z4077⟩,⟨(R u18 Z974 18),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u18 Z974 18)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u27 Z1358 27),Z2434,Z3632⟩,⟨(R Z596 u74 74),(R u101 (R u65 Z1692 65) 101),Z2651,Z3954⟩,⟨Z791,(R u37 Z1911 37),(R u56 Z2811 56),Z4109⟩,⟨(R u93 Z1054 93),Z2220,(R Z3258 u125 125),(R u93 Z1054 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1128 u82 82),(R u106 Z2264 106),Z3325⟩,⟨(R u71 Z362 71),(R u93 Z1534 93),(R u57 Z2493 57),Z3747⟩,⟨(R Z702 u110 110),(R (R Z1787 u3 3) u33 33),(R (R Z2698 u120 120) u124 124),Z3987⟩,⟨(R u65 Z851 65),(R u56 Z2025 56),(R u57 Z2923 57),Z4147⟩⟩,⟨⟨Z179,(R u71 Z1172 71),Z2339,Z3413⟩,⟨(R u26 (R u10 Z443 10) 26),(R u93 Z1581 93),Z2579,Z3866⟩,⟨(R u71 Z742 71),Z1846,(R u56 Z2757 56),Z4011⟩,⟨(R u27 Z928 27),(R (R Z2086 u33 33) u42 42),(R u57 Z3110 57),(R u27 Z928 27)⟩⟩,⟨⟨Z284,(R u56 Z1201 56),Z2406,Z3505⟩,⟨(R Z545 u91 91),Z1642,Z2625,Z3936⟩,⟨Z774,(R u101 Z1892 101),Z2796,Z4084⟩,⟨Z1004,Z2185,(R (R Z3210 u110 110) u122 122),Z1004⟩⟩,⟨⟨(R u71 Z322 71),Z1437,(R (R Z2456 u64 64) u176 176),Z3644⟩,⟨Z626,Z1712,(R u60 Z2655 60),Z3960⟩,⟨Z797,(R u101 Z1934 101),Z2824,Z4117⟩,⟨Z1062,Z2228,(R Z3263 u125 125),Z1062⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R u18 Z1088 18),(R u60 Z2233 60),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u71 Z332 71),(R u93 Z1485 93),Z2468,Z3665⟩,⟨(R u93 Z635 93),(R u106 Z1749 106),(R u56 Z2660 56),Z3969⟩,⟨Z802,(R u37 (R u7 Z1962 7) 37),(R Z2855 u120 120),Z4122⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1141 7),(R u37 Z2281 37),Z3353⟩,⟨(R u71 Z369 71),Z1542,(R u121 Z2516 121),Z3756⟩,⟨(R u7 Z713 7),Z1814,(R u37 Z2712 37),Z3993⟩,⟨(R u26 (R u18 Z869 18) 26),(R u56 Z2031 56),(R u121 Z2937 121),Z4156⟩⟩,⟨⟨Z184,Z1184,(R Z2351 u42 42),Z3427⟩,⟨(R u27 Z496 27),(R u93 Z1594 93),(R (R Z2593 u82 82) u122 122),Z3900⟩,⟨Z754,Z1866,(R u56 Z2766 56),Z4067⟩,⟨Z947,(R u121 Z2106 121),Z3158,Z947⟩⟩,⟨⟨Z291,Z1213,Z2418,Z3547⟩,⟨Z551,Z1652,Z2644,Z3945⟩,⟨Z779,(R u101 Z1901 101),(R Z2801 u120 120),Z4100⟩,⟨(R Z1019 u82 82),(R (R Z2195 u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z1019 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1112,(R u60 Z2243 60),Z3317⟩,⟨(R u7 Z340 7),(R (R u93 Z1496 93) u125 125),(R Z2483 u110 110),Z3691⟩,⟨Z652,Z1754,(R u56 Z2666 56),Z3974⟩,⟨Z808,(R u101 (R u71 Z1988 71) 101),(R u56 Z2863 56),Z4130⟩⟩,⟨⟨Z159,(R u7 Z1149 7),(R u37 Z2291 37),Z3382⟩,⟨(R u10 (R u1 Z389 1) 10),(R u27 Z1559 27),(R u121 Z2529 121),Z3813⟩,⟨(R u7 Z723 7),(R Z1839 u164 164),(R u101 Z2732 101),Z4002⟩,⟨(R u26 (R u18 Z882 18) 26),Z2055,(R u121 Z2944 121),Z4167⟩⟩,⟨⟨Z189,(R u56 Z1191 56),Z2385,Z3488⟩,⟨(R u27 Z512 27),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2606,Z3916⟩,⟨Z764,(R u37 Z1875 37),Z2770,Z4072⟩,⟨Z970,(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z970⟩⟩,⟨⟨(R Z298 u69 69),Z1225,Z2427,Z3610⟩,⟨(R Z593 u74 74),Z1656,(R u56 Z2648 56),Z3950⟩,⟨Z787,(R u37 Z1908 37),Z2806,Z4106⟩,⟨(R (R Z1044 u5 5) u29 29),Z2217,Z3245,(R (R Z1044 u5 5) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1125 u82 82),Z2258,Z3322⟩,⟨(R u7 Z344 7),(R u93 Z1528 93),(R Z2487 u110 110),Z3742⟩,⟨(R Z699 u74 74),Z1761,Z2683,Z3980⟩,⟨(R u18 (R u1 Z817 1) 18),Z2011,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4142⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),(R u71 Z1167 71),(R (R Z2325 u110 110) u125 125),Z3388⟩,⟨(R u65 Z427 65),(R u27 Z1571 27),(R u18 Z2560 18),Z3824⟩,⟨(R u71 Z736 71),(R Z1843 u164 164),Z2753,Z4007⟩,⟨(R u27 Z922 27),Z2064,(R u121 Z3039 121),(R u27 Z922 27)⟩⟩,⟨⟨Z261,(R u56 Z1198 56),Z2394,Z3496⟩,⟨Z526,Z1635,(R (R Z2616 u59 59) u179 179),Z3926⟩,⟨Z771,(R u101 Z1889 101),Z2784,Z4078⟩,⟨(R u18 Z982 18),Z2170,(R (R Z3206 u122 122) u125 125),(R u18 Z982 18)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2435,Z3633⟩,⟨Z597,(R u101 (R u65 Z1698 65) 101),(R u60 (R u56 Z2652 56) 60),Z3955⟩,⟨Z794,(R u37 Z1913 37),(R u56 Z2813 56),Z4112⟩,⟨Z1056,Z2221,(R Z3259 u125 125),Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1129,Z2267,Z3327⟩,⟨(R u71 Z365 71),(R u93 Z1535 93),(R u57 Z2497 57),Z3749⟩,⟨(R (R Z703 u74 74) u110 110),(R (R Z1788 u3 3) u33 33),(R (R Z2699 u120 120) u124 124),Z3988⟩,⟨(R u65 Z854 65),(R u56 Z2027 56),(R u57 Z2924 57),Z4148⟩⟩,⟨⟨Z180,(R u71 Z1174 71),Z2343,Z3415⟩,⟨(R u26 (R u10 Z446 10) 26),(R u93 Z1582 93),(R Z2588 u122 122),Z3868⟩,⟨(R u71 Z745 71),Z1857,Z2758,Z4012⟩,⟨(R u27 Z932 27),(R u121 (R u106 Z2093 106) 121),(R u57 Z3111 57),(R u27 Z932 27)⟩⟩,⟨⟨Z285,(R u56 Z1202 56),Z2408,Z3506⟩,⟨Z546,Z1644,Z2626,Z3938⟩,⟨Z775,(R u101 Z1895 101),Z2797,Z4088⟩,⟨Z1005,Z2188,Z3211,Z1005⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z1442 u90 90) u91 91) u124 124),(R (R Z2458 u64 64) u176 176),Z3645⟩,⟨(R u93 Z628 93),Z1724,(R u60 Z2656 60),Z3961⟩,⟨Z798,(R u101 Z1937 101),Z2832,Z4118⟩,⟨(R u93 Z1064 93),(R u60 Z2229 60),Z3293,(R u93 Z1064 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u18 Z1089 18),(R u60 Z2240 60),(R (R Z3312 u120 120) u124 124)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u93 Z1487 93),Z2471,Z3666⟩,⟨(R u93 Z637 93),Z1750,(R u60 Z2661 60),Z3970⟩,⟨Z803,(R u37 (R u7 Z1971 7) 37),(R Z2856 u120 120),Z4123⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1143 7),(R u37 Z2284 37),Z3359⟩,⟨(R u71 Z370 71),Z1546,(R u121 Z2519 121),Z3757⟩,⟨(R u7 Z714 7),Z1817,(R u37 Z2714 37),Z3994⟩,⟨(R u26 (R u18 Z873 18) 26),Z2033,(R u121 Z2938 121),Z4157⟩⟩,⟨⟨Z185,(R u56 Z1186 56),(R Z2354 u42 42),Z3445⟩,⟨(R u27 Z499 27),(R u93 Z1595 93),Z2594,Z3902⟩,⟨Z758,Z1867,(R u56 Z2767 56),Z4068⟩,⟨Z950,(R u121 Z2109 121),Z3166,Z950⟩⟩,⟨⟨Z293,Z1219,Z2420,Z3551⟩,⟨(R u10 Z557 10),Z1653,Z2645,Z3947⟩,⟨Z780,(R u101 (R Z1904 u69 69) 101),(R Z2802 u120 120),Z4102⟩,⟨(R Z1020 u82 82),(R (R Z2196 u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1020 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1118,(R u106 Z2250 106),Z3318⟩,⟨(R u7 Z341 7),(R (R u93 Z1497 93) u125 125),(R Z2484 u110 110),Z3696⟩,⟨(R u10 Z665 10),(R u106 Z1755 106),(R u60 Z2667 60),Z3975⟩,⟨Z809,(R u101 (R u71 Z1997 71) 101),(R u56 Z2875 56),Z4131⟩⟩,⟨⟨Z160,(R u71 Z1161 71),(R u101 Z2313 101),Z3384⟩,⟨(R u10 (R u1 Z396 1) 10),(R u27 Z1560 27),(R u121 Z2532 121),Z3820⟩,⟨(R u7 Z725 7),(R Z1840 u164 164),(R u101 Z2736 101),Z4004⟩,⟨(R u18 (R Z887 u2 2) 18),(R Z2058 u120 120),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u18 (R Z887 u2 2) 18)⟩⟩,⟨⟨Z190,(R u56 Z1195 56),Z2388,Z3489⟩,⟨(R Z515 u3 3),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2607,Z3919⟩,⟨Z765,(R u37 Z1879 37),Z2771,Z4073⟩,⟨(R u18 Z971 18),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u18 Z971 18)⟩⟩,⟨⟨(R u7 Z304 7),(R u121 (R u93 Z1279 93) 121),Z2430,Z3611⟩,⟨(R Z594 u74 74),Z1657,(R u60 Z2649 60),Z3952⟩,⟨Z788,(R u37 Z1909 37),(R u56 Z2807 56),Z4107⟩,⟨(R u93 Z1051 93),Z2218,Z3247,(R u93 Z1051 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1126,(R u106 Z2260 106),Z3323⟩,⟨(R Z360 u136 136),(R u93 Z1529 93),Z2488,Z3743⟩,⟨(R (R Z700 u74 74) u110 110),Z1765,Z2689,Z3984⟩,⟨(R u18 (R u1 Z821 1) 18),Z2022,(R (R (R u56 Z2884 56) u64 64) u184 184),Z4145⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),(R u71 Z1169 71),Z2332,Z3390⟩,⟨(R u65 Z430 65),(R u27 Z1572 27),(R (R Z2562 u58 58) u178 178),Z3825⟩,⟨(R u71 Z739 71),(R Z1844 u164 164),(R u56 Z2754 56),Z4009⟩,⟨Z924,(R u57 Z2076 57),(R (R Z3050 u91 91) u124 124),Z924⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1199,Z2401,Z3500⟩,⟨(R Z540 u91 91),Z1639,(R (R Z2618 u59 59) u179 179),Z3928⟩,⟨Z772,(R u101 Z1890 101),Z2786,Z4080⟩,⟨(R (R Z995 u28 28) u148 148),Z2181,(R (R (R Z3207 u110 110) u122 122) u125 125),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2437,Z3635⟩,⟨(R Z598 u74 74),(R u101 (R u65 Z1703 65) 101),(R u56 Z2653 56),Z3958⟩,⟨Z795,(R u37 Z1914 37),(R u56 Z2815 56),Z4113⟩,⟨(R u93 Z1058 93),Z2222,(R Z3260 u125 125),(R u93 Z1058 93)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R u7 Z1135 7),(R Z2274 u124 124),Z3328⟩,⟨(R u71 Z366 71),(R u93 Z1536 93),(R u57 Z2499 57),Z3752⟩,⟨(R (R Z704 u74 74) u110 110),(R (R Z1791 u3 3) u33 33),Z2700,Z3989⟩,⟨(R u65 Z856 65),(R u56 Z2028 56),(R u57 Z2926 57),Z4151⟩⟩,⟨⟨Z181,(R u71 Z1175 71),Z2344,Z3420⟩,⟨(R u26 (R u10 Z452 10) 26),(R u93 Z1583 93),(R (R Z2589 u82 82) u122 122),Z3871⟩,⟨(R u71 Z746 71),Z1858,Z2762,Z4015⟩,⟨(R u27 Z935 27),(R u121 (R u106 Z2096 106) 121),(R u57 Z3116 57),(R u27 Z935 27)⟩⟩,⟨⟨Z287,Z1203,Z2409,Z3519⟩,⟨(R u10 Z547 10),Z1645,Z2641,Z3939⟩,⟨Z776,(R u101 Z1896 101),Z2798,Z4090⟩,⟨Z1015,(R (R Z2191 u59 59) u171 171),Z3226,Z1015⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z1443 u90 90) u91 91) u124 124),(R (R Z2460 u64 64) u176 176),Z3651⟩,⟨Z629,(R (R (R Z1734 u2 2) u33 33) u42 42),Z2657,Z3965⟩,⟨Z799,(R u101 Z1938 101),Z2843,Z4119⟩,⟨(R u93 Z1067 93),Z2230,Z3294,(R u93 Z1067 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1100 u30 30) u150 150),Z2241,(R (R Z3315 u120 120) u124 124)⟩,⟨Z334,(R u93 Z1490 93),Z2480,Z3668⟩,⟨(R u93 Z644 93),(R u106 Z1752 106),(R u60 (R u56 Z2664 56) 60),Z3972⟩,⟨Z804,(R u37 (R u7 Z1973 7) 37),(R Z2857 u120 120),Z4128⟩⟩,⟨⟨Z141,(R u7 Z1146 7),(R u37 Z2287 37),Z3372⟩,⟨Z386,Z1553,(R u121 Z2523 121),Z3774⟩,⟨(R u7 Z716 7),Z1818,(R Z2722 u181 181),Z3997⟩,⟨(R u26 (R u18 Z875 18) 26),Z2048,(R u121 Z2942 121),Z4160⟩⟩,⟨⟨Z186,Z1187,Z2382,Z3446⟩,⟨(R u27 Z503 27),Z1606,Z2600,Z3910⟩,⟨Z761,Z1868,(R u56 Z2768 56),Z4069⟩,⟨(R Z964 u91 91),(R u106 Z2145 106),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z964 u91 91)⟩⟩,⟨⟨(R Z295 u69 69),Z1220,Z2421,Z3608⟩,⟨(R (R Z571 u28 28) u140 140),Z1654,Z2646,Z3948⟩,⟨Z782,(R u37 Z1906 37),(R Z2803 u120 120),Z4103⟩,⟨(R Z1022 u82 82),Z2201,(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1022 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1123 u82 82),(R u106 Z2251 106),Z3319⟩,⟨(R u7 Z342 7),(R (R u93 Z1498 93) u125 125),(R Z2485 u110 110),Z3701⟩,⟨(R (R Z676 u30 30) u142 142),(R u106 Z1756 106),Z2676,Z3978⟩,⟨Z811,(R u101 (R u71 Z1999 71) 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4140⟩⟩,⟨⟨Z161,(R u71 Z1163 71),(R u101 Z2317 101),Z3385⟩,⟨(R u1 Z402 1),Z1562,Z2541,Z3821⟩,⟨(R Z728 u143 143),(R Z1841 u164 164),(R u101 Z2742 101),Z4005⟩,⟨Z917,(R Z2060 u120 120),(R u121 Z3036 121),Z917⟩⟩,⟨⟨Z192,Z1196,Z2389,Z3491⟩,⟨Z520,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2613,Z3920⟩,⟨Z768,(R u37 Z1880 37),Z2773,Z4074⟩,⟨(R u18 Z973 18),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z3199,(R u18 Z973 18)⟩⟩,⟨⟨(R u7 Z305 7),(R u121 (R u93 Z1280 93) 121),Z2432,Z3613⟩,⟨(R Z595 u74 74),Z1658,Z2650,Z3953⟩,⟨Z790,(R u37 Z1910 37),(R u56 Z2808 56),Z4108⟩,⟨Z1053,Z2219,Z3257,Z1053⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1127 u82 82),(R u106 Z2262 106),Z3324⟩,⟨(R u71 Z361 71),(R u93 Z1530 93),(R u57 Z2490 57),Z3746⟩,⟨(R (R Z701 u74 74) u110 110),Z1773,(R (R Z2694 u120 120) u124 124),Z3986⟩,⟨(R u65 Z849 65),(R u56 Z2023 56),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4146⟩⟩,⟨⟨(R (R Z165 u2 2) u3 3),(R u71 Z1171 71),Z2333,Z3412⟩,⟨(R Z436 u74 74),(R Z1577 u29 29),Z2573,Z3854⟩,⟨(R u71 Z740 71),Z1845,(R u56 Z2755 56),Z4010⟩,⟨(R u27 Z926 27),(R u57 Z2080 57),(R u57 Z3106 57),(R u27 Z926 27)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R u56 Z1200 56),Z2404,Z3501⟩,⟨(R Z544 u91 91),Z1641,(R (R Z2619 u59 59) u179 179),Z3930⟩,⟨Z773,(R u101 Z1891 101),Z2788,Z4083⟩,⟨Z1003,Z2183,(R (R (R Z3209 u110 110) u122 122) u125 125),Z1003⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2450,Z3641⟩,⟨(R (R Z625 u5 5) u29 29),(R u101 (R u65 Z1704 65) 101),(R u56 Z2654 56),Z3959⟩,⟨Z796,(R u101 Z1932 101),Z2817,Z4116⟩,⟨(R u93 Z1060 93),Z2223,(R Z3261 u125 125),(R u93 Z1060 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1137 7),Z2276,Z3351⟩,⟨(R u71 Z367 71),Z1540,(R u57 Z2503 57),Z3753⟩,⟨Z705,Z1799,(R u37 Z2703 37),Z3991⟩,⟨(R Z859 u82 82),Z2029,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4152⟩⟩,⟨⟨Z182,Z1177,Z2345,Z3424⟩,⟨(R (R u10 (R Z462 u2 2) 10) u42 42),Z1588,(R (R Z2591 u82 82) u122 122),Z3896⟩,⟨(R u71 Z749 71),Z1864,(R u56 Z2764 56),Z4016⟩,⟨(R Z940 u3 3),(R u121 (R u106 Z2100 106) 121),(R u57 Z3117 57),(R Z940 u3 3)⟩⟩,⟨⟨Z289,Z1209,Z2411,Z3545⟩,⟨(R u10 Z548 10),Z1649,Z2642,Z3940⟩,⟨Z777,(R u101 Z1898 101),Z2799,Z4092⟩,⟨(R Z1017 u82 82),(R (R Z2193 u59 59) u171 171),Z3231,(R Z1017 u82 82)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R Z2461 u64 64) u176 176),Z3661⟩,⟨(R u93 Z631 93),(R (R (R Z1736 u2 2) u33 33) u42 42),(R u60 (R u56 Z2658 56) 60),Z3967⟩,⟨Z800,(R u101 Z1941 101),Z2847,Z4120⟩,⟨(R Z1072 u69 69),(R u60 Z2231 60),Z3300,(R Z1072 u69 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469819 ok2469819)
