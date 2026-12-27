import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s1724043 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (lf 15235113123) (lf 8560262138234951729288) (lf 15906480301)) (node (node (lf 1302673) (lf 105564659515436) (lf 1302673) (lf 1302673)) (lf 8707709976289488437388) (lf 14698569875) (lf 8389615707)) (node (node (lf 3691241495) (lf 13422420040) (lf 3691241495) (lf 3691241495)) (lf 12953526425) (lf 53332555702301) (lf 3293455)) (node (lf 2214846487) (lf 140200551833759) (lf 6913024035) (lf 3162443))) (node (node (node (lf 4630585349) (lf 13422878792) (lf 4630585349) (lf 4630585349)) (lf 6912598055) (lf 7315529805) (lf 17114718383)) (node (node (lf 14026940557) (lf 109963377180726) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 7986536471) (lf 208915598884972)) (node (node (lf 119307817394327) (lf 17046683727) (lf 119307817394327) (lf 119307817394327)) (lf 9224227824150619963546) (lf 123709890863261) (lf 3277083)) (node (lf 12819095703) (lf 869299194305118368) (lf 1892455) (lf 3424599))) (node (node (node (lf 188423) (lf 85772107743256) (lf 188423) (lf 188423)) (lf 1333122667527847944) (lf 15906480269) (lf 974947)) (node (node (lf 14161240211) (lf 123157785346106) (lf 14161240211) (lf 14161240211)) (lf 417827) (lf 15101272277) (lf 14093884496544365527102)) (node (node (lf 87421711769747) (lf 139654889193596) (lf 87421711769747) (lf 87421711769747)) (lf 1564735) (lf 105785658228184424664121374) (lf 3309867)) (node (lf 53330676293657) (lf 11953832472922519257092) (lf 15638257893) (lf 3408231))) (node (node (node (lf 110511187370117) (lf 94568469331996) (lf 110511187370117) (lf 110511187370117)) (lf 59926672416781) (lf 14027432137) (lf 8523800679)) (node (node (lf 117108257235091) (lf 13422362691) (lf 117108257235091) (lf 117108257235091)) (lf 11437512784544503578662) (lf 14967070931) (lf 3285391)) (node (lf 10478164982626875817996) (lf 96114251522628260181950494) (lf 12986944728738332016672) (lf 3408193)) (node (lf 106113677861009) (lf 927851487757353094) (lf 16040943787) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 11543085063) (lf 1335429) (lf 1335429)) (lf 3020202019) (lf 876635) (lf 139104127393965)) (node (node (lf 1433735) (lf 11543371820) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 12544200349672429731860) (lf 8523833403)) (node (node (lf 100615985488019) (lf 15302459464) (lf 100615985488019) (lf 100615985488019)) (lf 11585104751532957909018) (lf 105180088500219139439820828) (lf 3178773)) (node (lf 4228112411) (lf 1581121) (lf 15772475619) (lf 3293515))) (node (node (node (lf 4630814725) (lf 14227767303) (lf 4630814725) (lf 4630814725)) (lf 819750800901554310) (lf 7315628109) (lf 16040960233)) (node (node (lf 14027071633) (lf 123157516910646) (lf 14027071633) (lf 14027071633)) (lf 4362477585) (lf 12618104422856315682838) (lf 139105067180221)) (node (node (lf 119309428007061) (lf 126458065109076) (lf 119309428007061) (lf 119309428007061)) (lf 106115557187741) (lf 139103053717661) (lf 3522845)) (node (lf 1318945) (lf 1597507) (lf 108203214755541699262988326) (lf 3244381))) (node (node (node (lf 1237127) (lf 105563317338136) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 778319) (lf 1007667)) (node (node (lf 1946329107) (lf 139650460008506) (lf 1946329107) (lf 1946329107)) (lf 12282388643) (lf 15101272265) (lf 140204578824383)) (node (lf 120407060603027) (lf 69823350956091) (lf 140202699612319) (lf 3359031)) (node (lf 88521357631641) (lf 117111478853765) (lf 15638257865) (lf 3539303))) (node (node (node (lf 42333143965709) (lf 13087506460) (lf 42333143965709) (lf 42333143965709)) (lf 103915728511147) (lf 123709085524113) (lf 7986798647)) (node (node (lf 117108525670533) (lf 14227767363) (lf 117108525670533) (lf 117108525670533)) (lf 101717107957927) (lf 16846119067) (lf 3416479)) (node (lf 103914654638235) (lf 140200686117051) (lf 123710025179345) (lf 3522881)) (node (lf 8265006124671624741008) (lf 44535120453701) (lf 1639370194860736556) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 12482723847) (lf 1335443) (lf 1335443)) (lf 125905692565667) (lf 1925325) (lf 69826438291503)) (node (node (lf 1187857) (lf 15302230060) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 121510330785989) (lf 16980598971)) (node (node (lf 18143619768341) (lf 14227767375) (lf 18143619768341) (lf 18143619768341)) (lf 138001394393243) (lf 123709890977949) (lf 3375385)) (node (lf 6375858207) (lf 175926223028256) (lf 125909316706469) (lf 3375445))) (node (node (node (lf 10000375941) (lf 1867783) (lf 10000375941) (lf 10000375941)) (lf 7046750245) (lf 14832771277) (lf 15638077617)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 5973385241) (lf 139104999932092)) (node (node (lf 7969714099905612644488) (lf 126458870415456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021021) (lf 1826911) (lf 3375401)) (node (lf 53330676293663) (lf 811075) (lf 1071984270166999238) (lf 3375457))) (node (node (node (lf 1677795333) (lf 10201194520) (lf 1677795333) (lf 1677795333)) (lf 102815948431523) (lf 1827023) (lf 13651140118577370775602)) (node (node (lf 1677893637) (lf 12885549120) (lf 1677893637) (lf 1677893637)) (lf 837769598262853778) (lf 1794139) (lf 140204511707326)) (node (lf 120409073868947) (lf 69823350956079) (lf 1843297) (lf 3506487)) (node (lf 123705863954585) (lf 125907840311429) (lf 1908937) (lf 3285391))) (node (node (node (lf 95117487743109) (lf 116558702215196) (lf 95117487743109) (lf 95117487743109)) (lf 103915728511141) (lf 1728595) (lf 1900728)) (node (node (lf 954848893111279748) (lf 1867843) (lf 954848893111279748) (lf 954848893111279748)) (lf 855785096552530086) (lf 68725987057755) (lf 3547567)) (node (lf 6936696433977169445004) (lf 140200686117039) (lf 123709622460577) (lf 3227973)) (node (lf 87650737709102135901454371) (lf 99135754527523827993837576) (lf 139104127639781) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 1597447) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 1053962173398220994) (lf 17114718443)) (node (node (lf 3288604689) (lf 102266795671606) (lf 3288604689) (lf 3288604689)) (lf 12819226795) (lf 990910679573217428) (lf 16846250171)) (node (node (lf 10330573015638421454856) (lf 1867983) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 138001260044443) (lf 123709890928845) (lf 3490073)) (node (lf 12819112095) (lf 106115691421873) (lf 1062977070778040484) (lf 3490133))) (node (node (node (lf 13221798021) (lf 16912449543) (lf 13221798021) (lf 13221798021)) (lf 7046733833) (lf 15906480325) (lf 130857723101360)) (node (node (lf 10134659219) (lf 109963645616186) (lf 10134659219) (lf 10134659219)) (lf 864788446912544912) (lf 53332287332425) (lf 69826438225983)) (node (node (lf 7969822190145161560200) (lf 16913301628) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100905906333) (lf 6510338079) (lf 3506473)) (node (lf 53328528777233) (lf 1859779) (lf 1071983720075411622) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 15302066200) (lf 40133852274697) (lf 40133852274697)) (lf 837765199746654370) (lf 44535388905489) (lf 1859795)) (node (node (lf 5704491029) (lf 15302393920) (lf 5704491029) (lf 5704491029)) (lf 3355738132) (lf 14967087323) (lf 3187075)) (node (lf 18143888236565) (lf 69823216705591) (lf 12986944728738600517712) (lf 3522875)) (node (lf 123705863938201) (lf 8412670170696942895236) (lf 7315742763) (lf 3391859))) (node (node (node (lf 112711552966797) (lf 138548935098396) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486564) (lf 745555) (lf 15571026104)) (node (node (lf 30238650343447) (lf 16912449603) (lf 30238650343447) (lf 30238650343447)) (lf 855784546461073558) (lf 53332555767885) (lf 3162383)) (node (lf 8117414155484147122316) (lf 140200551866551) (lf 1013431976446263456) (lf 3424585)) (node (lf 11476983971) (lf 119311039013063) (lf 15906676941) (lf 3408255))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10200743943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8338730055520019054755) (lf 8560262142083443769480) (lf 139104127590605)) (node (node (lf 1433745) (lf 11543273516) (lf 1433745) (lf 1433745)) (lf 3288719403) (lf 981901281160872082) (lf 8389615675)) (node (node (lf 84022336846697872777953286) (lf 13893173320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105565532897432) (lf 68725987057693) (lf 3326223)) (node (lf 4228128799) (lf 7084410014100092207262) (lf 15504023779) (lf 3195211))) (node (node (node (lf 1409392645) (lf 647175) (lf 1409392645) (lf 1409392645)) (lf 6912663591) (lf 5436448781) (lf 140203773485287)) (node (node (lf 10805715081) (lf 12214460470) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 12618104422856315781190) (lf 208915598884956)) (node (node (lf 119307280507017) (lf 17047347326) (lf 119307280507017) (lf 119307280507017)) (lf 9224218816401005428890) (lf 139103322218653) (lf 3326235)) (node (lf 14966579351) (lf 869299194305052832) (lf 65427854647335) (lf 3473751))) (node (node (node (lf 319495) (lf 94568200896536) (lf 319495) (lf 319495)) (lf 1333122667527831560) (lf 8707854109071898083468) (lf 974899)) (node (node (lf 7748434236364146507923) (lf 15302344762) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 417811) (lf 14564368585) (lf 14093884494345342271550)) (node (lf 102815008792731) (lf 35738356244535) (lf 140202833862875) (lf 3391789)) (node (lf 53330676293649) (lf 11953868503918561476612) (lf 128108608659657) (lf 3424615))) (node (node (node (lf 684626317392527492) (lf 100066027552796) (lf 684626317392527492) (lf 684626317392527492)) (lf 11068262641749675245580) (lf 15101206733) (lf 1040503)) (node (node (lf 117108525670547) (lf 13423370312) (lf 117108525670547) (lf 117108525670547)) (lf 11437512784544503578646) (lf 16846151899) (lf 3293443)) (node (lf 10478164982626875768844) (lf 106115691405495) (lf 12986944727638820388896) (lf 3440961)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 9224444023324234498218) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 11543830572) (lf 1597573) (lf 1597573)) (lf 368677) (lf 12175328519692063703106) (lf 9298226494919463764140)) (node (node (lf 1433759) (lf 13892943916) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 12544182333624451366932) (lf 17114833147)) (node (node (lf 711652314142883974) (lf 126457259802696) (lf 711652314142883974) (lf 711652314142883974)) (lf 11585104749883086422042) (lf 105181121531399715726917660) (lf 3211543)) (node (lf 6375596059) (lf 35738356162593) (lf 15504007331) (lf 3342667))) (node (node (node (lf 10000343173) (lf 14228185172) (lf 10000343173) (lf 10000343173)) (lf 1035923583015338118) (lf 6241755149) (lf 16040960209)) (node (node (lf 14027202705) (lf 15302311990) (lf 14027202705) (lf 14027202705)) (lf 106114751783085) (lf 1777753) (lf 139104127525053)) (node (node (lf 101715631349897) (lf 138552693194836) (lf 101715631349897) (lf 101715631349897)) (lf 139101174472891) (lf 139103053652125) (lf 3522847)) (node (lf 35736342749213) (lf 565315) (lf 108203214782563847118569510) (lf 3277149))) (node (node (node (lf 1368199) (lf 10201096216) (lf 1368199) (lf 1368199)) (lf 10994736881380318601250) (lf 909391) (lf 811091)) (node (node (lf 5704425491) (lf 12885450816) (lf 5704425491) (lf 5704425491)) (lf 12282388627) (lf 15101272217) (lf 140204578693311)) (node (lf 120409073885339) (lf 35738356211759) (lf 1008928926708908190) (lf 3408183)) (node (lf 106113677910173) (lf 125907571875973) (lf 1908965) (lf 3309933))) (node (node (node (lf 9887797112474236461060) (lf 109961632350236) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318390292621) (lf 14027399313) (lf 974903)) (node (node (lf 702645114753925252) (lf 14228676692) (lf 702645114753925252) (lf 702645114753925252)) (lf 105015777091751) (lf 9224371956933029675162) (lf 3449251)) (node (lf 121506840682651) (lf 106115691372719) (lf 123710025179297) (lf 3547567)) (node (lf 1335331) (lf 44535120437257) (lf 15906726117) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 12483354682) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 1794243) (lf 13503516619794991923246)) (node (node (lf 2214731789) (lf 126455380754476) (lf 2214731789) (lf 2214731789)) (lf 12819243183) (lf 121510599237829) (lf 17114816747)) (node (node (lf 48930482233367) (lf 14228774996) (lf 48930482233367) (lf 48930482233367)) (lf 105015911211163) (lf 139103053766869) (lf 3408153)) (node (lf 86441664369572614550798358) (lf 1441187619047604256) (lf 130307766132933) (lf 3391829))) (node (node (node (lf 13221601413) (lf 1867911) (lf 13221601413) (lf 13221601413)) (lf 3288653833) (lf 15906513101) (lf 130857723298000)) (node (node (lf 1812111379) (lf 105565599039546) (lf 1812111379) (lf 1812111379)) (lf 12953460909) (lf 6510288969) (lf 1139548160517701820)) (node (node (lf 7969822190145161576596) (lf 138553498501216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115557073053) (lf 6510338139) (lf 3408169)) (node (lf 35736342732825) (lf 1614019) (lf 1071984270166999206) (lf 3408225))) (node (node (node (lf 40133852209157) (lf 13892780056) (lf 40133852209157) (lf 40133852209157)) (lf 129205167038635) (lf 1958095) (lf 2056419)) (node (node (lf 46730922074117) (lf 13893107776) (lf 46730922074117) (lf 46730922074117)) (lf 409636) (lf 6376104027) (lf 140204511576254)) (node (lf 981871590655615122) (lf 69823350956063) (lf 53332690051153) (lf 3522871)) (node (lf 123708011454623) (lf 125908377182341) (lf 1925227) (lf 3309935))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 97318390243469) (lf 696403) (lf 1769656)) (node (node (lf 1237015) (lf 1867971) (lf 1237015) (lf 1237015)) (lf 855785096552530070) (lf 53332555816989) (lf 3383707)) (node (lf 8117288054694580748428) (lf 140200686117023) (lf 1013431976714764496) (lf 3342661)) (node (lf 11208532131) (lf 99135754527527676485877768) (lf 130307900350637) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 1105987) (lf 872488965) (lf 872488965)) (lf 3691307043) (lf 1679437) (lf 16040943791)) (node (node (lf 5436088337) (lf 105565330604086) (lf 5436088337) (lf 5436088337)) (lf 16040452267) (lf 972894631594852500) (lf 16846119099)) (node (node (lf 10330573015638421438472) (lf 15435874383) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 7010609527555859234970) (lf 139103322218709) (lf 3522841)) (node (lf 10671579287) (lf 106115557171377) (lf 1044961022799544484) (lf 3539285))) (node (node (node (lf 7231862348606289805445) (lf 16912539772) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1333091880531165192) (lf 13758931085) (lf 130857454665904)) (node (node (lf 10403094675) (lf 12482895930) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 53332287332377) (lf 14093884496544902529118)) (node (node (lf 1269787) (lf 17047519358) (lf 1269787) (lf 1269787)) (lf 864795044787617948) (lf 69825498701855) (lf 3522857)) (node (lf 53330676293661) (lf 1613893) (lf 1908841) (lf 3514795))) (node (node (node (lf 4899086345) (lf 126454038577176) (lf 4899086345) (lf 4899086345)) (lf 1053937981860438178) (lf 53331750363153) (lf 1859763)) (node (node (lf 5704425477) (lf 126456722931776) (lf 5704425477) (lf 5704425477)) (lf 294932) (lf 14832853203) (lf 3195139)) (node (lf 51129237069845) (lf 69823216705583) (lf 106389051217826615441096736) (lf 3277119)) (node (lf 106113677893777) (lf 8412670172895966150788) (lf 7449960491) (lf 3473779))) (node (node (node (lf 918828891648401540) (lf 139648446742556) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707655931444491223180) (lf 679955) (lf 2056315)) (node (node (lf 2080579607) (lf 16913031292) (lf 2080579607) (lf 2080579607)) (lf 106115288719513) (lf 68725987057749) (lf 3211535)) (node (lf 8117414157133615890572) (lf 140200551866543) (lf 1013430876934635680) (lf 3457353)) (node (lf 12013854883) (lf 119311039013061) (lf 15906676909) (lf 3441023))))) (node (node (node (node (node (lf 1106053) (lf 10201653272) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 647245) (lf 139104127590573)) (node (node (lf 1695889) (lf 13087637548) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 1744981) (lf 8523833451)) (node (node (lf 87421443301523) (lf 116561655005256) (lf 87421443301523) (lf 87421443301523)) (lf 1531963) (lf 68725718556749) (lf 3457297)) (node (lf 6375612447) (lf 9371810785588483047582) (lf 15772459235) (lf 3244363))) (node (node (node (lf 2483200005) (lf 1105999) (lf 2483200005) (lf 2483200005)) (lf 127005875298467) (lf 6241755205) (lf 140203773452463)) (node (node (lf 11879456905) (lf 13893025846) (lf 11879456905) (lf 11879456905)) (lf 4362477615) (lf 12618104422856315781142) (lf 1711436586065690716)) (node (node (lf 119309428007063) (lf 123159530176596) (lf 119309428007063) (lf 119309428007063)) (lf 9224227823600260169882) (lf 139103053717709) (lf 3391773)) (node (lf 14966841503) (lf 869299194036617376) (lf 108203214782563847118798918) (lf 3490135))) (node (node (node (lf 581639) (lf 100065759117336) (lf 581639) (lf 581639)) (lf 1400875) (lf 663631) (lf 1007715)) (node (node (lf 1220629) (lf 126456320278586) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 119311307448473) (lf 115457101795695841518534718)) (node (lf 120407194837147) (lf 35738356244527) (lf 123710025195679) (lf 3457325)) (node (lf 87045020344130017658339344) (lf 125907840344261) (lf 1908967) (lf 3457383))) (node (node (node (lf 900799099506311300) (lf 102265050841116) (lf 900799099506311300) (lf 900799099506311300)) (lf 11068532859376786243596) (lf 14027432081) (lf 8523800631)) (node (node (lf 86321931657349) (lf 647235) (lf 86321931657349) (lf 86321931657349)) (lf 11437512780695877238806) (lf 14967070875) (lf 3326211)) (node (lf 88521223397525) (lf 106115691405487) (lf 123710025212121) (lf 3473729)) (node (lf 123708011454617) (lf 1035941177349128326) (lf 1941613) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 12214255623) (lf 1204359) (lf 1204359)) (lf 303109) (lf 1679555) (lf 1957999)) (node (node (lf 1695919) (lf 116559775957036) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 121510599237843) (lf 16980599019)) (node (node (lf 819742003734659206) (lf 138551887888456) (lf 819742003734659206) (lf 819742003734659206)) (lf 105016045559979) (lf 123709890978005) (lf 3227927)) (node (lf 4228112407) (lf 1441187619047604256) (lf 15772442787) (lf 3178833))) (node (node (node (lf 11074084997) (lf 15033171975) (lf 11074084997) (lf 11074084997)) (lf 3288653861) (lf 7315496973) (lf 16040927409)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702701) (lf 6510288981) (lf 139105000063196)) (node (node (lf 119309428072601) (lf 139652204838996) (lf 119309428072601) (lf 119309428072601)) (lf 103916399599773) (lf 9298167940976811344076) (lf 3178785)) (node (lf 35736342749209) (lf 581699) (lf 108203214782563297027211302) (lf 3318163))) (node (node (node (lf 1630343) (lf 13087473688) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 1712335) (lf 811059)) (node (node (lf 1946361877) (lf 13087801408) (lf 1946361877) (lf 1946361877)) (lf 12550824099) (lf 14564270233) (lf 140203773386943)) (node (lf 102815008776339) (lf 35738356211743) (lf 1144037465621381278) (lf 3424567)) (node (lf 123705863954589) (lf 125908377247941) (lf 15638241481) (lf 3211631))) (node (node (node (lf 9887797121270329483268) (lf 10469629980) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103915460059301) (lf 15101206673) (lf 15638143161)) (node (node (lf 954848893111279762) (lf 15033172035) (lf 954848893111279762) (lf 954848893111279762)) (lf 105015777091735) (lf 1810525) (lf 3482023)) (node (lf 86322065875085) (lf 106115691372703) (lf 123709890961617) (lf 3178821)) (node (lf 2617548835) (lf 99135754527527676485877828) (lf 16980484331) (lf 3441021)))) (node (node (node (node (lf 1597603) (lf 12885426183) (lf 1597603) (lf 1597603)) (lf 94569074278532) (lf 1925315) (lf 13503584176538449985582)) (node (node (lf 5435957261) (lf 138550008840236) (lf 5435957261) (lf 5435957261)) (lf 16040468655) (lf 119311307415701) (lf 17114816731)) (node (node (lf 10330573015638421454868) (lf 15033172047) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 138001528610971) (lf 121510733455517) (lf 3424537)) (node (lf 10805829787) (lf 175926222913568) (lf 128108474179749) (lf 3424597))) (node (node (node (lf 11074183301) (lf 15435874311) (lf 11074183301) (lf 11074183301)) (lf 3288637449) (lf 14027432077) (lf 130857723297968)) (node (node (lf 3422724115) (lf 12482797626) (lf 3422724115) (lf 3422724115)) (lf 11879686289) (lf 6510288921) (lf 139104060407996)) (node (node (lf 7969822186296669536392) (lf 139653010145376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139101174472877) (lf 69825498701915) (lf 3424553)) (node (lf 53328528777241) (lf 1630403) (lf 1044962122311188646) (lf 3440993))) (node (node (node (lf 4899020805) (lf 116558433779736) (lf 4899020805) (lf 4899020805)) (lf 102816082649251) (lf 1712209) (lf 2056403)) (node (node (lf 5704458261) (lf 116561118134336) (lf 5704458261) (lf 5704458261)) (lf 409620) (lf 6241869851) (lf 140203706269886)) (node (lf 981886983952621714) (lf 34638576148527) (lf 53332690051105) (lf 3359035)) (node (lf 88521223381137) (lf 7822338331541218279556) (lf 7449976939) (lf 3482023))) (node (node (node (lf 112710479126669) (lf 15302098972) (lf 112710479126669) (lf 112710479126669)) (lf 130303739076749) (lf 6107603027) (lf 15571026104)) (node (node (lf 30238247673875) (lf 15435874371) (lf 30238247673875) (lf 30238247673875)) (lf 828762948696850582) (lf 68725718605909) (lf 3178765)) (node (lf 8117414157133615939732) (lf 105015911309487) (lf 1013431976714764448) (lf 3375433)) (node (lf 11476967587) (lf 99135754527527676485861384) (lf 139104127639725) (lf 3359103)))) (node (node (node (node (lf 1409359877) (lf 1597575) (lf 1409359877) (lf 1409359877)) (lf 6912532515) (lf 5436448837) (lf 17114718439)) (node (node (lf 82209907429036952849055752) (lf 12214362166) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226791) (lf 990909030104334484) (lf 2072701)) (node (node (lf 119307280507029) (lf 16912449615) (lf 119307280507029) (lf 119307280507029)) (lf 9224227824150620029098) (lf 123709890928797) (lf 3195163)) (node (lf 12819095707) (lf 106115557171361) (lf 1062975421309026468) (lf 3359063))) (node (node (node (lf 1105927) (lf 17046683655) (lf 1105927) (lf 1105927)) (lf 1333122667527847972) (lf 15906611405) (lf 129757943038128)) (node (node (lf 14161191059) (lf 13893058618) (lf 14161191059) (lf 14161191059)) (lf 450611) (lf 48933972287513) (lf 14093884496544902529086)) (node (node (lf 10404368998033204142098) (lf 138553901154406) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1135012671898730668) (lf 8523604059) (lf 3195179)) (node (lf 35736342700049) (lf 46734412161093) (lf 7047274569) (lf 3539297))) (node (node (node (lf 4899151881) (lf 138548666662936) (lf 4899151881) (lf 4899151881)) (lf 1053944579064422562) (lf 12396576851988690042896) (lf 1728691)) (node (node (lf 83418980732527781374738436) (lf 138551351017536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1499191) (lf 16846135515) (lf 3227907)) (node (lf 51129505521685) (lf 69823216672815) (lf 12986944728738600517664) (lf 3350935)) (node (lf 123705863938193) (lf 1630279) (lf 16040960235) (lf 3539315))) (node (node (node (lf 9961593105864873607174) (lf 100067101294636) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486540) (lf 14698586323) (lf 8523849851)) (node (node (lf 3691192343) (lf 17046683715) (lf 3691192343) (lf 3691192343)) (lf 12953526455) (lf 53332555767837) (lf 3244303)) (node (lf 1302559) (lf 140200551866527) (lf 1859683) (lf 3490121)) (node (lf 15235080355) (lf 8560262142083443769540) (lf 16980484301) (lf 3473791))))) (node (node (node (node (node (lf 1204357) (lf 10470088732) (lf 1204357) (lf 1204357)) (lf 303139) (lf 876611) (lf 130307497500845)) (node (node (lf 1302663) (lf 109962706092076) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 12544200349672429731908) (lf 8523833435)) (node (node (lf 100615582834835) (lf 123158724870216) (lf 100615582834835) (lf 100615582834835)) (lf 11585104751532957909034) (lf 68725718556701) (lf 3490065)) (node (lf 2080595991) (lf 9371806279240076607646) (lf 15369789603) (lf 3260747))) (node (node (node (lf 4630683653) (lf 1695879) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 7315497029) (lf 9372022478413690945710)) (node (node (lf 11879587985) (lf 116560447045686) (lf 11879587985) (lf 11879587985)) (lf 4362477613) (lf 12618104419557378146326) (lf 208915598770268)) (node (node (lf 101715631349909) (lf 15302557780) (lf 101715631349909) (lf 101715631349909)) (lf 106115557187757) (lf 121510330736797) (lf 3440925)) (node (lf 8191210140627843104918) (lf 869298094524989600) (lf 108203214782563847118798886) (lf 3539287))) (node (node (node (lf 1122439) (lf 102264782405656) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 647239) (lf 1007699)) (node (node (lf 1677893651) (lf 138550948364346) (lf 1677893651) (lf 1677893651)) (lf 12550856883) (lf 14564368537) (lf 140204578824415)) (node (lf 102814874558611) (lf 35738356244511) (lf 140202833862815) (lf 3522861)) (node (lf 87046200935750735069642768) (lf 125908377215173) (lf 15638257865) (lf 3506535))) (node (node (node (lf 24740957921293) (lf 105563585773596) (lf 24740957921293) (lf 24740957921293)) (lf 97318390292645) (lf 15101206729) (lf 974951)) (node (node (lf 117108525703317) (lf 1597519) (lf 117108525703317) (lf 117108525703317)) (lf 11437512784544503480342) (lf 14698569883) (lf 3350935)) (node (lf 88521223397517) (lf 106115691405471) (lf 123710025212113) (lf 3506497)) (node (lf 123708011454609) (lf 1646665) (lf 68726792478765) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 12214919222) (lf 1335431) (lf 1335431)) (lf 3020201989) (lf 1794253) (lf 69826438324327)) (node (node (lf 927837191354318982) (lf 123156845821996) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 119311307530437) (lf 16980599003)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 138001528627387) (lf 139103322218715) (lf 3277079)) (node (lf 6375596055) (lf 175926223028272) (lf 8634112179769926238370) (lf 3244369))) (node (node (node (lf 13221568645) (lf 15033491552) (lf 13221568645) (lf 13221568645)) (lf 2617548809) (lf 14027432133) (lf 15906709713)) (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 12953460911) (lf 5973385289) (lf 139105000063164)) (node (node (lf 6789122479188201341064) (lf 15302656096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139100906021037) (lf 9298154428528259072156) (lf 3424547)) (node (lf 53328528793625) (lf 680003) (lf 131407143526567) (lf 3342687))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (lf 129204361732267) (lf 1695943) (lf 679987)) (node (node (lf 46731190542357) (lf 109964048269376) (lf 46731190542357) (lf 46731190542357)) (lf 12550824083) (lf 1008925627771322520) (lf 140204511707358)) (node (lf 120407194820755) (lf 69823350956087) (lf 1144036915530023070) (lf 3473719)) (node (lf 106113677910169) (lf 117111747289221) (lf 15638241481) (lf 3244399))) (node (node (node (lf 9887797121271134789636) (lf 13892812828) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 130303739125925) (lf 8265082710607389065360) (lf 1900760)) (node (node (lf 954846693886673028) (lf 15033983072) (lf 954846693886673028) (lf 954846693886673028)) (lf 101717107859607) (lf 53332555817045) (lf 3514795)) (node (lf 121506840682637) (lf 140200686117047) (lf 123709890961569) (lf 3195205)) (node (lf 2885984291) (lf 99135164195684672269221896) (lf 15906726061) (lf 3473789)))) (node (node (node (node (lf 873787397950718084) (lf 12886007872) (lf 873787397950718084) (lf 873787397950718084)) (lf 125355399856260) (lf 1925339) (lf 16040943847)) (node (node (lf 2214731785) (lf 139649520484396) (lf 2214731785) (lf 2214731785)) (lf 11745452199) (lf 990910679573217476) (lf 17114816699)) (node (node (lf 10330573011789929414664) (lf 1867855) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 102816351084699) (lf 139103053766813) (lf 3473689)) (node (lf 10805829783) (lf 106115691421881) (lf 1062977070778040516) (lf 3473749))) (node (node (node (lf 13221666949) (lf 15436144742) (lf 13221666949) (lf 13221666949)) (lf 7046832165) (lf 14832738501) (lf 1071986469257216176)) (node (node (lf 1812127763) (lf 13087752250) (lf 1812127763) (lf 1812127763)) (lf 12953460881) (lf 5973286937) (lf 2089087)) (node (node (lf 7969822190145161576584) (lf 15436906598) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139101174472861) (lf 8523620447) (lf 3457321)) (node (lf 35736342732817) (lf 1728707) (lf 1071984270166769830) (lf 3473761))) (node (node (node (lf 1677860873) (lf 123155503644696) (lf 1677860873) (lf 1677860873)) (lf 129205167055019) (lf 53331750395977) (lf 2056371)) (node (node (lf 1946329093) (lf 123158187999296) (lf 1946329093) (lf 1946329093)) (lf 3355738132) (lf 6376087579) (lf 3162371)) (node (lf 1286173) (lf 34638576148511) (lf 53332689952801) (lf 3391803)) (node (lf 106113677893785) (lf 8412634141899923931268) (lf 7315742819) (lf 3359091))) (node (node (node (lf 95118293049477) (lf 126454307012636) (lf 95118293049477) (lf 95118293049477)) (lf 6936768500368374268044) (lf 5704933395) (lf 15571026104)) (node (node (lf 1677910035) (lf 15436636262) (lf 1677910035) (lf 1677910035)) (lf 855785096552431766) (lf 68725718605853) (lf 3244301)) (node (lf 8117414157133615939724) (lf 105015911309471) (lf 1013431976714698912) (lf 3408201)) (node (lf 15235063971) (lf 119310502125765) (lf 16980484325) (lf 3383707)))) (node (node (node (node (lf 2483101701) (lf 13422362631) (lf 2483101701) (lf 2483101701)) (lf 3691372583) (lf 6241787981) (lf 16040911023)) (node (node (lf 10805715085) (lf 13087719478) (lf 10805715085) (lf 10805715085)) (lf 16040452263) (lf 990910679573102740) (lf 1711436586065690716)) (node (node (lf 101715631349911) (lf 16913129596) (lf 101715631349911) (lf 101715631349911)) (lf 9224227824150620029082) (lf 139103322218701) (lf 3244315)) (node (lf 14966579355) (lf 869299194305118384) (lf 1062977070777794724) (lf 3408215))) (node (node (node (lf 73735) (lf 17046757502) (lf 73735) (lf 73735)) (lf 1333122666856742920) (lf 14832738445) (lf 1007735)) (node (node (lf 10403111059) (lf 116560715481146) (lf 10403111059) (lf 10403111059)) (lf 483379) (lf 53332287234073) (lf 14093884496544902398014)) (node (node (lf 10404369013426501148690) (lf 139653412798566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1135012671898615964) (lf 8523603999) (lf 3244331)) (node (lf 53328528744465) (lf 46734143692805) (lf 15638257893) (lf 3359079))) (node (node (node (lf 84122371432581) (lf 139648178307096) (lf 84122371432581) (lf 84122371432581)) (lf 1417261) (lf 12396644407632502292496) (lf 137454121795762)) (node (node (lf 86321931657363) (lf 139650862661696) (lf 86321931657363) (lf 86321931657363)) (lf 11437260579116744491030) (lf 14832853147) (lf 3252619)) (node (lf 10478164982626875818004) (lf 69823216672799) (lf 12986944728738600452128) (lf 3375425)) (node (lf 123708011454621) (lf 6912811079) (lf 15906726059) (lf 3252619))) (node (node (node (lf 1187975) (lf 102266124582956) (lf 1187975) (lf 1187975)) (lf 8707709974640019669132) (lf 14295916691) (lf 8389615723)) (node (node (lf 3691175955) (lf 17047249022) (lf 3691175955) (lf 3691175955)) (lf 12416639129) (lf 68725987057741) (lf 3260687)) (node (lf 2214846491) (lf 140200551833775) (lf 7181492323) (lf 3539273)) (node (lf 12013887651) (lf 8560226109437932765320) (lf 16980484269) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p1724043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bb439b4a7988ba01f43c687e30df129de4b882428e6b1f8439a4a758b7e1662539c34105e525c64b8873494c325c43bc47858f0a102a4c9c9930f25282634588ff124628242fe8a6094e312ec0e0811494c31a2c530893a94df263c4644a6d8b8a24fa535c0d905a929a6231857a94cf0cdc35a4a6194c21a2c34889691191296e0da8a5a94cb1324531c5cf0cdd2986329820514bf172c2cc4a5d897a296e02e811a94b30bfc52bc4cb0ce5295619a86b494a703542454a51879a16723c3c7ab0dc3102c3708786949f01e414047198f761c624aac6530b0a25543564a4d92e21c52525c32f04a609fa524c2bf1205291e334822305c1266632486431331291611185bd047d281e50386af086e2822521c5cb0ce129062a38a32936f07044db86a08f3b146c260849e8eb7035416d47098fee1e721b0c07d06c21bfc3e8875a81bb000c06e86d70fc61c2251fc6190bda18ca51ec6170b1216c251dc1a9072128e62f58a378b0a165a51ac6530da127ce34589f294670adc157808e8f03029c14a808e8db31b643c0840a946319f43504a2f857e0b62503c6b50d6217b42fe8a06945b11cc25246c381aa12f44ee46c18d8618fc3604a2b8d120c1a514c6430c921afa513c7ed0f2b1f843ca4a258cca0d641714a238c921a8a510ca19011e287e0a18377063d28661268a18943b0f1c2cb4a1b8f06102a50cc3750639285e1bd837d011d28562fb88d894270944191436786ca0d9a508c5370d7d27fe18f8323033227fa507c3310d61098e1bc82f28497098c13285d9049528362e8866e94171a2c3584a098d1a281e3478418940b14a419b86b094070dc41b9808e826b131c073813494030b3c166801693ff0a6404749fd8b06165a392c7eb0e4927ee1c082f293f310e421b86ac93ef132433749f5899619e24f9c61d0da127c634586ac93df1a5c19249ed8d061a8a33ac4c30ce91d1613287450d4127ae0f284cb026d27a61b786d088030ecc1da840086cf0d9c04749e78f761fc24f2c2930fdf066404747298de21ca23a2c7ef0faa1d124f1c5ff0d5d278623e849893bf100c200842f07b51bae37587b482c7140c0b149db899a276a4eec47309151c763f2871c8e871fac3a149db860219e24ecc6050d5d1cf63f2873c91d723ac00b49d79056244c04749d588fe030a45bc8b71026005a4e9c68b0d9d26664cc838e93a3170433749cf868625da4e6c9ab0f61272e4ba87309393067c0a949c78e921fdc38849c580fa102c37d87e50f05270e32c848f0b35270628e8498937f172c33749bd8a521ac24ddc68b0d5d26e62e08670936f260c1ca49b58aba26ce3b387b98f761ee24d8c4c70ce926be2ae87e98fd21fac3d949998d7a1fd64cc87f48f871f843e147538de21d4a4d6c4fd037615724d5c7f70fe926a63e187e10ff5269e29b855c934b1fec3a6c7e10e99268e25289a18ff6267e3f087a0933b11f432f499b8446169a4ccc7f70ebd265e2fd82b50502028431e49958c5615da4c9c7eb0e251f5e32886a30fae1fdc3f340e181c211fc24c49918a0e1a8a00dc6cf0c3a006c4c888cf0b76242c369867106820bfc45082bd0cd2088c17087490de61d7c1698237071d26462dd898d860219c24b5c7d70ca11c0e03982808dcf01f4373870292bf140c2ae490384160b4a00dc01b11421b3c30e890b0c1a240c36946e98b961ba24a3c3bb0915240e1a0866912d60af411182e10e9e1bb43e282d30b4e0814105857d1212221c374c5fb0b31056e15e82e08037251c48686cf1042240c30c86210da60d041b783790702233c45c808f0d06056c00d89070d461fa4374876104c2213c17f872792d619c2130c1c10721006e48688cf11721a0c4af8905012220844818901103e11b44c9884f132225f42b981a9129212ac43580cf131a1e4c3ca86e90dd61c4c3b087270fda045408d838d02c61a9407d801b04c210b403686f50db21be4152807c9323233c2368993109e243445c868312be241448188e3132a106428889908ddf1bbc3cc49958a4226424c9c1e3099615e24c8c86b1172033c4c7c2bf05a92636255895a93170a0413e81f504b9261e15f898581aa0b524afc90311c62614483895f0a1a146420c4985930e0bfc4c2498993060e424c3c97f130b213c0e083910d46260e3b0897b8fd61fa20adc98302b5257e260895e82b71a0c1c8875f0ec21bcc37487550fd20afc16982d50d420c2418382050416056c2f28245110e21ac15a897a930713b40d4897d120e070427d884f120a260617f897f898e19ca4bec46d0aed25ee039827a92f3120432f47bf8fee1efa4bbc669054e088c1c682e10ebe25d63fb874892e70ae431e49718fc21d8a4b7c00300fa1b6c3f286fa928f251c4b5c5cb1211258e15f82bd11720de445046df80061b7636f86dc92bf11b42b949478d9e240c47186190ce219bc4b586ad128e25544af886b120a03644b1896d85fe133a4b5c5f7121125a615f82d292cf0af4169496581b225824b1c8a112c30af416a47698de21da24afc5130a4a10624aec0d905b5256e239848892b31d844abc7eb0f252556287851f0831254e001840b0dba1f7c3c249518a361ab24a7c4170a5d253634186a092970cb4189827c929307740e6808e882b105400b49478a2e14ac20c4945820214e41a684a50c9e0b8a4a1c3c7092d) (q (ReplayFast.packedGroup 6 0x176e2ff86b48007176c001874104912c8635886b50d1a1a3c304800a963f17143384b1d802600543c44b1b854e0e3a58cc01500261f7245bc015002622da58bc01500261eea58ac3030ce5207600a881c843f087c10d8a8e9627045c4e389ea9623088c1724b0f8b82160c2cd8599161b10e41ea4b09949a046a579c5c50cdd2b7633282e09593066c05f810c9573195424c4a21865a1c0a50dc6230b12178a500c2510f9a00524f7c2cf15e6004a4e7c2cf15ca149c0a380130d320c7a47fc69b09d523ee2c2865e91ef0b1c1bc89ee91e70b3c166841291df0b0416186de91d710ec24e48e7887a10e424e48e382860ddc18d42ab864e0aac158889e919b0b3c4ea489f86ce023c0a1831a904f137c34d8827110b0b3419148698caa126a426c65d093920ae15e82e2904f1a6c2098151059e0c8a0a8c1510825207600987d490330ecc24e480784fa09dc2f785fb002a002c10b47eb865a28023f2c32d14411f8e16289ce8fc319ac55c4017905e005a3efc83b0fbd1f7640287dc8fb7203c3ed47d9902e1f623eac82b11d51f1641b87d48f77201c3e247ad90661eea3d2c83f0f591e2640587a48efb20843c44419904e10623aec8250ef9113e01e875c8753206c1d443b5889e0ed21f0c44f07c10f8e22783e28833207420c4015802a1062005c00b0831004e0098418802f23bc00b47df91f6005a3eec84d002d1f6e44f80168fb3233400b47d591ee005a3e2c869002d1eee47980168f5b23fc00b47a5910a005a3c4c8e3002d1df647380168ebb206400b44138826005a1d4c3a9002d0ede1db8016881b103400b43b38766005a1dcc3b9002d1b963ae86e48e471d74391440b8f5a102a03ec7ad00f9000e3d680028e1b1f7c386476f8fca286a36dc7e50db51dae3f2876e8df31f8c37c41938ed6064a39dc76b0e751d1e3b5874683e31f840f847798fc21de2380c7eb0e011d5e3f587568dfb1eec37e477b8f761e92397c7bb0ef902763ea809c8e571f543e247078faa1dea328c7db0ca11c163ee86508e031f64328440b8f12102a0f8c72f03e1064e3958192813b1c1404e46fd8e0e027203ec70100f91be637c807c8dc71bf403e40038dc6000a372c6e500050fa625983e89403104c5004a4b94962b7254bc9e715912a3e0208a8e94430b1c51049458cd62512309c44b0c25281e1d88a9693bf0ecc50344018802277a55cc4b1161129ee28c8a7a92ab0ee44aa4a4b85662b7a512c5f5149528661638a1893d70b145124781860227aa081c04102051856225861488bb111422e43c187560f022a0c4490a810f0e1d583c288bf111422f458f88a62ae22a7c4530f010f561d983d480cb011c0324063808e018a237c44d08dd042e024810a821b0124086422b809608aa114c04b0451120e1db848287af0ecc1eb43d987660f622a6c3b90b1d1146228854e8a9711442a543e588a215321dac3b507c90f861da83e08c4f114c31343e3876a0f8a2f0c29b0bc12c2e1b783a4961311cc07e84a48dff1bfc03e4b0785860b0410686de8db71b6c0014b058bca09e211fc223047d1fde2a281a68eb31dac3ac47558fee1d524f2c0a713c925ae3fb896a96070ad4156808e9603032c4b74aff84a20c723e6c69906391e0e09e86dd80061b7438f46138816184c3c187e50f990c4e189827695fb137426c86d295f710f421f827c95f3012402582f895032a043514abb917a2aea57bc2c7065a2bca57ac2c715e71a64129831c95e318643684aef886210f431c4aed87762a82575c2b708da18e256ec32915ba1a5c1b48329055e28cc0a1831b063e0b342f086d08e5b1cb403e43e98ab20fa425141c580fa0714396c6f90fc61cb21c3c08301020e1a51ac6230da11f4633e86a2809f013c09846ff8fa21bfa190c61d146a2ac218dc3210cae0c6a574c43d0a592b9e15e8a469403137c572817100ee2802572c4dd09be0c7a571c8c10a6e2322570c07302e12b5e300863895932b2456b43db87660f6a56fc32715bb0da41d14adb8b8e187431d4ad98776167a56bc63b0c7a10f42ee841895ab0d0430686bc95a703cc2524ad1886e10c41fe4acf86da0dac0474acd8652218a565c2bd12052b261d983b507f92b1e1bf8381011d253e208894e93cf114c226863a8f331e644f386a6958b1a8c3238486958711cc2534ac18b9a165a55fc64305a92af62c18ab09577204c0474ab98b06161431345e18bc2096a55bc4790a66128a55ac67d0d7d2ace03981d502f51b5e3f186d700051dc63ef87708f271fac1dd8793090d2ac630e85b08f43162c32f46eb8dd61e82557c17502e2136c21f852c955b19ac4584aab8f7e1f9a554c7bf0e612a9e3418aa58a061a8a551c0cd05a91e2e3c5840a954317ec2cf4a9f84320be254ec119149a0e5254dc2bd05c92a6622d83f28fdf0bd4179829d0fdd289e54a8a270d452a5e2bf858112a52a5627d84889527174426486769523191c2444a8f81f203d44b74a8d857a0b5a545c79307e21fac3bb4a8984320bd2543c2d70c9e1222542c7090e612a0e3528a81944e122253fc0fd0cd60b8a53ec2b10556023a52dc4c10ce51c6e25f8a5a8e2b1f8438a46f18de21c6a37dc6fb00f91d26062898e8de70b141a180fd0cd60b8c3a486f30ebe0e424bfc30112fd29ee32a857b085e125a2e4c5c90cdd1cde26686728ddb) (ReplayFast.packedGroup 6 0x88c02e855696df0b944e381168aaf12fc33483df01fa0b943a787510e0e1c643bd83f30232155c2544b2f89fa296e239848914b6128a53dca7b0cf223142de88b894f72ccc44c82bd13b6211c33784c3130a22fa52dc9570f3d19e646188bd13720c044238a5b019a19e252dc8c30c5e2ccc54688988cf3219419b89de8c5f08141058a750c0a21fa2cac8c30b96296c31788bf0b2a2ccc33c889909960af45974a5b8c5e22fc2ca8301108e2dbc60f4a518bfa1ad2317c595117a130428d8a5b0c5e1a3c3468c31116e29441ce8a7a8c5f130433785950a36296c35686b1073a18ba61ac4c10cdd1bbe3778750983f307c46145958b2a17dc4614c2d8416240c3ad8c2c9867031416a4c31917a1954347868d092e10e445b4c2f819a0b6a317c62f0af516562ca88c2985b211c15e82ff1131264e0d9848913260452528c8bd0d5e1ad4347868d0a3e22da2cac595185a22fa2cac8bd12aa130428d86ad0caa294424b85950cdd30b645e89550b9616641028671185a0bfc3ad8846985b0c0c615c4cb0cdd30a6347868d116d306e2528b550229294645e868f0d1a306c52888b6982b22f42898c14984f1a2c32f4c25836a04525fbc3df17ed277e2fb86af13be194c2cb4c23886e167a610c77b0f8d307e45e8c1f0d1e1a3460d88b70a3e1ad260fc6b10d5e143c60d47b78e0e1eda5f8cbf10d9d307610882130829306e45e85f10c0622da60cc5830b6929de53b8394982723042558c12982f28245b54c158a4a22da609cae30ab9304644c8683115d303e1a68b0983620e4214fc29d053e1b4200fc0d105b60e5400f8b0898170a5c6054aff981a1f7c1668afe981b0b3c0a3831e981707e412d43e38cde17142e883e298130bf43394c07857a0d3c17146c392ae1b0a5e3c20d178d30161118a470b56300e395874e980300dc1eb4bff8a3229a2434c869086e2ae25fec24307e60a8c22a863697f70b2416583b297f303ec07b896e97ef19a42de8bf70c9a192c5238be309452fde33482230b521f243e387530ef6291c32784a295af0ad42328ad697eb196424d4bf38b7a0f7c33383f107e60eec22a85970c6615f45f8c60d0b492fbe159833307452d362c18b4d15792fb633185370d752d9e33187091356128c5b386ba97af165c2cc803907aa10442318bd697d716d42d8829f0451122e2458be99326045a3c5c467099215ea05bc309016e1c8e18383090bb204f4391878a97cf033c0d98a5c97cb11d427a8bd50d452f8e3bd8750961b160c2da85b10c4a08a400481f314ea2c342cd4be181aa12225efc88f066621ca4eec4b113b92a2e25e83ad075e0eac5458a5297bb1c1c3cb4bdb8962256a1abc359058a2d3c4d28a7e86ab0d5c1aa86e297b32a8443f4bd78c7a18cc157862697ab1fb43ca84868e070ac43814bcd97822f325e9c347072205fc18442898512184a5e8c64b0b512f3e30c86930d9d2f365e589c5035a0d4c1c84bcb854a0d441c74bc98b1608942d94bc78df61f2e10386da8bd30b14523440b8bd2102c3e54bc588ea121a5e1c83d11fa27125e0c2a9037a0e523c3c7870a112efe1b782f2977b061c1844bbb80ba0fca5dcc3af0756121a5dbc91711e220c44e2421f85c2087c1714bb5837a1b8a5d9c91f02312ec62c383b8807701dc01d4b7d848607b41204b1980f2110a48fcb7d0481244e48f80150016004c3ef481d92262072429c68f0d1a214c0058b18975f1a3434788d2975b1a343478b378bee2cda5d5c4630aed2a260798a88966f24642fe801500162cda5d4c5f711212e9e2fb8874974b0d043684ba386be0d7437d4b6f866a2dba5d0c2c1058608345cf4a9f86822a7a5cfc6df16c52e7602b81bd02352c66429868d0d1e2c62285c1bb0721109623b8489084a142a5cdc34916352e66020803f02312e5e1db83b90cbd1eae22284490ac11b8602880290485109624484250915142e37087ab0a152e561d783ab09152e4e0d6834707212e461528345071d11de23a84d309110f0637c86fb0eda1b6c23b8489091610941e04b8f8896112435d496b875e0ec44b54b8d877600ea5c5c7fd17131cac2d24b878aa2133a5c2c90d170717445994b818ec20e3a560c3c51581170e1e285c30b2d2076005881c96ff10ec0b9436d85fa0e9c1d0836d14f92df610c80f305f12dee4408b3310f92de646788a116670bf433848d391a62cca5bbc60514aa2dd64c388b2962f002c58b4b73841622425b8c4630c792dbe43f8b6d84161d6a5b5c5f70d592da6020803f022d2d9e1ee860d0b612d9610582da96c70d441a986e28db30f7c1f8445d88ba1b643c64b618d6217b42fe868f16b12d7e344834914212d7605c810a96b707040d9887296b3229400a800b00261f6a5a9c95716a52d5e23984bb14e212945aac7090e212d4e25d80cf09fa12225a8c29d04552d3e3448a1094eb160c53a4b4d87ee165a5a5c0db12a52d2635d89a1094513e627784f90f152c060e18207041a2c025a3c4550aed28463318a10968b17ec5a1c5cb0c692d063bc87fa967f082c16b48b7801622da2edc3350bb52cf602b81bf02352cee57989309673222c2fe8b1d80162c7259bc0130f592cd623b848896670054009800b0fb12cc64d286bc965f26144234b2d857a2612595c90311192ca65358840964f2c7c42d4b258e0e1c5a591c70707e1))) (q (ReplayFast.packedGroup 6 0x70c4e246e18552070c1ca467988e612cc1ef866b0fce1fb438487bf0f2a129c55b85a9090e03fc1df83bd140d04be0d4812e885725ec3cf428d8dc215620f8c5390a662712014c53117e1009e11a88c718d622cc01488c90cfa0a3445f8981108e204445a88bb004e171433784c1118207043f484f109fe2f3437a845503e2179431e8633054618341ca87f517d907c633e89b714620a8c3f3863b135618345f64027851a22fc4c088470dfa22e402e8235118e31ac45980291192204445a88bb118a16f4330842b1182070425f8c430fd22b8c27884ff07be2f3463286f50232046c013845b01ee03446338a0703e22aac2d4442b851a22fc2608c42805319e414688bf1302211c37e88b900ba31ac4598813102222d445d866f095613041f088c1005210ac1a082a50552304c6278c70805319e40144c73818a13b424c402998d622cc14688bf0dfa22e402e842b05520a944098811116a22ec1f08c4f064223140148c7181f631be3718c5f85b60b4c06888ee989f204445a88bb040e08344618bf9157a00a446246fd89862832215cc6b116607041ca87670f721d8c39a8715051a22fc4098811116a22ec33c8c5f0cde12ac261801f023604641f088b9018e03346278a7716fa082c5fc86df08b61bf437b8563085601ba62fcc6b11660a3445f88130cf219bc26183e11172317c627c5bd189d317e1ca87630e6a09041108c4f91862af44624c2d8df61b8c36d88ef018e0b525ecc36f146618b42abc9e90daa195c0d189fa8917076c0e58acf189d0a36146884705fe155a146cc43095608d44638811116a22ec06a867918d622cc63684fb1182230c26488b90ce211cc02e8bd907761b0c24587610f822f0461682db05aa21fc10282070c8619342fd828d18bd2f6633c80d5185a2f6416d4c6d81aa31b43f6879512b531b6511898498d719e45994bd9840a2f62146c3df0b7a08342d285a9051a2fe2633c76f18ce1d8c1c88c6986a20d4c4e24c678cc6267c3e184a30952192c07d85ad0c221bea0f8c235118e19f40e08811116a22ec2ea85d70bb22fb440087fb0ed20e445e080c701a22d8c36f88ef040e07c25e6c67d0f621ef43d989ab0ed225ec5e68bec944f11cc27d8a2698cb19f438887130e2a26ac4bd87630d762f3651885d51799318e23980d5152926be4d786a298270704526c391149a04623f4c235118e232433e8c130fd21a8a630c1b512bd122624487b298bf29d44624c5d85aa2c1c16d49a9935216aa555caab14612ff605881028dd711cc46084fb11922b8c33e86630d461f9c3f687f10e121e543dc83e9090d1b8637584a287d71c34081421d8baa1852014c05d0b7a0f7c2598667102222d445d81c102321c4438987170e121efc4bd8707156e129c25483f30c8e192c29c855308ae116c2d289c5046a175434f88c6804f087411085bd08b60f7c2598811116a22ec01481c100ba2fe401383f10efe1bc4068811a805303cc11188990432211c17f82f50cb600a4102820b10fe1ba4461402985fe0bd415d82d2804f087411083eb0b7a116c22b83df0966199c40888b51176070407d8bf9004e00a408d88c30e221c5c38487bf0dda1c1c55b86e1138a0a9c2bf887f0b9616942fd860d17f927de2e889f698a30b2411282f8989f29f41cf4c4b8b0e166c2cc860307a931263a8874d0ef61fec62549b3936615824d1c2f105ea0d0407989a30d81310662085968deb12ac46084c7108e2b8c0e0856080d71be437a806a987f0eec2cb4c158d0a3052614c4730945305634389c4957f128c538c64b0b4918be2c4865e8b4f144c24c459581fa12d453f864f094908d611a85578cf219c211acc3f108e30a45048c151172174433784ab098622fc62780d50aae22cc2ca88c10382204445a88bb09da2f6c55f87910f361efc3b486f118a20b54538811b173a081c106864d046a08e41178bf911860e34147862f0b4e231260acc291412232433c866f07ce30fc2ca84cf1892186460a8c4e989b1efc2d24c498b2a1b4436781a50a96144c6274c29989230fc42388bd1026313446285c515e6230c2fb862f0b0629d42cb803917f61d6c45f83cd091e30a432f4c4d8d6e22f42d08c4d0ca61a3c34688b70bfa31644614c5b818a0b6a62cc5cb0b2e10bc62bc63d0c660a543134c55819a1c6a629c63d0c660a542c74c5185b61d6c06688bf0a522192626c5571166165446086b7187e211c0e08ae3096a31341ca87670f7215742768c4f96d6230a626c557116616544608c3f108e0704153887f0bfe1abc356833909da21942ae80cd0f7a1bc416d82350235312e2528647142131262ab8c3f0605311e45c8c398ba230e2622c5b503e62faa61fcc3f117e131c621c6790cdd30fe46185cb0ce222f461f89de988300e41ea4c3f85fe226415e8c2d05aa21fc06c833910c930f61ef85a494f714c4367477394f622fa372c6e50ee530ee26185c898731334337448992ae122261bc0cd16c9155e33c855681e316943e387c30ef61fec251864717d903b6076800701e130c634686ae8cf3172c46145578aae19e44624c1f857a2dbc5bbc2190b6a160c46145578aae276c42383891666226453d88bf01aa088c33482bd01fa0b9416b874b0416230c4ab887f17b613b45bb4a7b898619ba2abcb3311320af453d8595118222e43388301108e) (q (ReplayFast.packedGroup 6 0x1abc34885fd0bda2d6466ac5170d61334e3578ae319a3145c2f68b58999f17b435749438986250a666c93b069e22aa665c3910ebe26ac35e8cc98c860b4a663c4c11811331610682070dbd18962db85b10ca6162c4f4862504511cb62fc85eb1225071e39681c69987051c290807902ed33061a083430da61a5c0134cbf9452291a65ec119138e0b9a65dc32d063d301e3328c069943188431a4c59829605e25fac2530bde185c2f148ff829623fa5cac6590b2d13165fa8596878f28741e384c517e929e650485130d5910965ca84249327033c4c943e98bf2316204dc4fb0cfa1a8c3f389ab17da12b438484730cc614dc3f68795090e1fc43dc83e914220a3c516818d089601042ae85590136107453c43c1972a0f024d1c6631345109622484248f9719ac3e5453388f214ca631c6631941122e199848a83e311240f845958cd616525fcc04117f130163348c049693198c5a44a718cce29c2513c4ad144d312e0048c4a95ff0cb457f4b4d8b7e2d325e1c9211785227e194889e94030b3450047ef99221fba5f2c4bb18c5018e2e8806287c701341f14ba98d022f925a2c2b31689170e2c185c2958317e4560470386661c0a59cc5ff16712dde2fb8b76963b17fc5d44a1b8d26286a45ec88b163922de45e88b698e71a6463943b5809a0ed2491c32d02f605d403b81470f4901c6491800b00e132e60fc822a996f0af465ac0d505ad264e2838992996713642284c258f921cec11e4b25964a0462609c2530645007600e80dc980717d43574bd181fa12d461247cb85ca304c3a784a70e562f42137c2d505a6035c3e5426d8446300a038c923002a004c3d2402d80e2001c01c802d04da099c137831f015a110c0b5815294e31c243df8a71094d251e2be864b128e166a658c25d04f532be2da83e1809a0f82656c2c7004d32ae19b852b0d6932a622d81c30ac5329e22d8560994b0cb40a381789947116c1fa4ca18a6e284432384a2993f19f435d4c9d8c6a18ec21980a908dd326e34b83790da132662548a7b8c1a29ea64bc863066621f264ac1a50a95324e2518c210b492b164ab897b158923360a388cc9923012402582f48c8b199c32286470b5230842534c8f97a2129a0cdc3bb12ae294a05fc0bf0335323633083510c221af221cc4390c790a0e0dd84fd0505322e3418026991313b43584c878e1228b2642c371190718843684ad38a622b4a244c66517461bec29d86be850712242ae41ef83860e2c18381ef050625ba63ac1c118e9066e0cd810a80a70344029811a9903150c34a86d28b73162430b85b884cb019409b4133826600ac09b4095812a09921edc02f07b531fe2838bda98fb001c008821698f70364066885498f306ec29b8b1698ef06ec58bc67d0a0626ba552c67d15491a964bd82d30c921a92437c86f162d03c61ef8663096614dc07886450c962d2263ac05d097e046a639c6910d36244a14ec299053a080a575c01515d531c6105887c95d7004c005841905a22e5a520c5eb0c322bac50183a314821b52633cc6705c92c36548869e89e713cc29a855c8dbb135c36e813e89ef13dc58645338a660fa2312c62506e21b42635c34b0dc5310e06482d4983f17fc19d4b778b7e27f2571c52b0bfa1aca54ac1db15292af630b85890b652a560e5808e804300841e148c38b7e2af245ccbd1094505160a284ea916b1d7c13048138cfe179c350481183820e523b9c4fb0ddf12ec636467994621a8c55a86bd09a610a42ea8786846b2ad40dfc7f504c1009e3b988c50b8a009c3b988c5102608d445f8c3518760f840df8ab115c506fe33c8027113219ac07e8773118a204c11a88bf18760f8461a88c1096a22e402e8c1f018e03446218811116a22ec37782e50ea21d3438c877b0ff6046425281bf0c8e028c4648a1117461b6c10382d28ddf1dcc4628813046a22fc61d83e116ed08d601388990cf203f43358c430ee6231411a88c7102612c406a88c30dde230453288b907c2017460f46ef81aa12c423980fd0cd62a54377879b05ae1bc4633c22f022d319616a8c730d45313e27d8c6c988f0acc2fd85970b3218f4109842f07a91bbe07e82bd18c61bbc1724773804e226415e8c47044619a42d08679021e08d446388130ba20ed407e806305ca23043a584b512ae318c3b94c47804e226411186791172300e2de8c029887009c15e8898980719a407e84b707be304c253864f0c960b9460185a8982719a43d387a30ea61cac172864d0b51028e2e28ab080c7132423383fd080600bc03180a3014a1e2c2bc84d9152d2fc61818670956318741908ab10b6e162c14e8228939b1afc4e6855c979b0d3c332867d057a1fa43f988010d421a8c35e8ab5120610a430784d308151fa615e87690ea61fa41c74b318cca16d42d882190c1a2cc40ad4679908e19e4623442b8d022adc21586a2961b1a043514aab8d461a8421484f10f09155633282bd0aaa1fa6170822d05a5155633e874b0e9a25ec3fd86a30aaa2ad2375c5e514e919e642388c30b96230c37588c50b7a1fa410280271132088c3378027113219a411a88c7102222ec25584cb098e230445f83df09f611cc33c86a70d461794322859f0b520eec3e08957090d1bae1f38027046a231c40989d10b820f8425584cb098e2c3437588be8fd3009c4b388988deb0e3c1ca8c0f0696) (ReplayFast.packedGroup 6 0x125c01b84989803125c24c89f9180100c644d803110c51bae10286ea99eb174433b4bf5963a17ec44a45898d3224f444a858917e9107e2ae841f0ac133ce49588790a4e14544894cef93c62232674c5290a2614944374c498d221ac25c0c691163a1aca5b0c20718592c1e1a4839095bb0b1c17a4a3b8a6e3122500c3bd090d27fe19586ae93cf0f7c251496f868228ea48cc1ed12dd072e0e582da88a7031c6624085810a2462226c69707050216042844d08a6172c319488b960e1d6a13fc2a7102109d611182de811b0b144ff4085923217ec44582750b9602340428b3304fd229611582f8910b0af41a78adc84ff0ae44f3427595962292128c4c907c105be196825104fe003c13a816f11c60c52173c92701aa216213fc16f065a003c128827504fe0aac173431596060b9a13fc251065a003c18a827f0636050c581431582de0cb4128827505cf180413e427f82de0cb4128827505ce180413f42e7801e2794151834114020cb413a820519d20c540bb817109da03141738a8d11350b9e30d8b8082df0cb4007800902de094413a8015110a050c5b0800f001205bc2f7801485bf0b9c32182de99bf09d4128800f001205bc1968ce919be1a6400a860104fe07cc677411f844a004462882f1023e042a678c301074d2a1e06a84fb09761a7c3f68795150d33be128800f055607dc19685c5160616d447186710cde2d1418146418c9a19041704c319772032c36d4a01865a003c004816f04a209d461889390d2233a213ac00f001205bc196807904ea2802676c691137930c61088c3104fd33ae0ce89e50526023c052813102720bb45644ce9859a0944196831d0646067413a800f001205bc674429d84a2003c004816f065a0a74500831b00f2050c674cb0319bd0a760078275053a2794674819d160533a6128800f001205bc1968177110a149c00a4c318be630c2673c89b057a29fa14ec27504a2003c004816f065a337a13ac251001e00240b7832d059a01e4039801506ce285c2c688850d3206743f28385053a0a8413a85e299c714dc11a4ce18c1217d400a4cdf84fa18044034c318c0e00525ebc91711e222ac49b8bcd11b12d86581827c87930f24074849a968b13341f04b058d162906357843d0d61284e02d8a9893ff0d6456e461b92f6288c16a42558a2614945ac41cb81ae23ba0b7c32d02961a6c4798a1280f70d9418d4031914a00c40ed880f00f60d9c44c8a0311621a2454a82a10682077c45481cb146605bc52085e516c222bc35087e703eb26ac508407b80f607d4102825483eb01ec44c82bf03ea31c416942578b96167c31e866f085e0fec237425592d222620fac031114a203c0e58a33152a22ac5a285fb053609e203dc80f114a00c454a889f116200c440788a5152a072c0fa81db04ae077c0b786b700f62d6434d89ff0cba0f9447f407b8062229440781cb14662a5403d81f5063609542f0861b11552af631d84330c69186e2e585f90c6907d6018880f114a2a540e58a33029607d444f861b14832f5c31a461b8c360a6c30f8b5911560fa4329865b0639227e34b8c8483eb052c0fa8b590bf222aa0fac5eb115501ee126831b0296059c0fa827c806300c45f7807b00620acc0b7880f114a0d9c03981771296052c0fac6010bde2d6203dc16f00f605d4018817b00e622642ed88af18220acc40788a517de04ec15f8341033a0c24047875505321f9c16986a1040a2c1203dc749113100c640788a510fa00c44588a4b14922262018c03102de337c0bd807502ea0adc35b807b115e29041d18b5902960e1a03dc6b7006205bc66f8175010201ec4be84e508a101ee33e86b7006205bc66f817b00ea05d415b887d1146203444e88a907460e9c1a083870602052c4228b590ba633943fc807b12f6034448188ef155501ee3fc897b05b60b54555820f11dd00c601888990e922af2018cabd02de203c452836711560e8c51982af0286227c0bb803100f6104421d844104b6161c0fa859c957b203c4528c3114660e8c1b38abc986305bc0ba8143157b2264524887c948317b435a428f8d7e0a3c35d47d380fa1f4a4fac05d11411bbe1d383a1056e280a0b7cabd02de30c427688a714822f5c4fa884519c21bbc4544cdd8ca61b4a4fac80f114a0c044fa83a7074222a45198373013622c2520c16f186229045ebc5cb11552906208869d082e14b45208a651155290640788a5115629042c28bd707c2185c2d849f5860227d25ebc5eb17ad2af661884ed19b6338c67387d119ba1fcc15182b30e7631c437e897f1142211402e823b048608642dd85bd157a22b2673c80f114a22c45018af18d262bc2671c2b719bb05bc1d183411862336c28e88a90d3a13b440788a519ba1f9c4d58ce3149622c4672c67d1421338e3f387551132304415f8a49060e0b4c43e8245040a17bc13c4cdd901e22944f687d119ba22620b7c80f114a2a540e58a3302d605bc0ed8ce304ae226415f82d319ca093c6384ce5840a09dc638425786ce095c18d4b0d92ae25ec5864ce39862336c45381d7108a077c45484bb09da31b266fc0c519bd3386288852116b130c661888ae910b1a644424cdf98e20b6a66eca4b116133462f585989863145c2958cd118622d6266dc5270a2a2d62668c43d19a1336612682768f9b1a6c0a5831e8bbf177c3e64cd78d22)))) (q (q (ReplayFast.packedGroup 6 0x3943ea4aaf858e041c0a380c31a6e2aba6a9c50b0fea2d7a06bc1bb054e082c1ca82db0ebe1d9c06b89ab0f72240c2b08a2911de116c5b14d5188e60a0a5cfc47d11fd02d610582a70ebe240c16d838f016a0b0406d8b9e9a9f19341694d4d80aa23ba6a5c0d90cfa29ac3278a809a9319f427d86a30fce26ac16982db016a0b0406d86db0dbe1bec5b1853b156934de09687ef83aa1fba5dec969004d02de5de80b68c5f1a34317458b8b1634da141c0d90505351e05981ee9a8b149469fc00b002a34fa56dc0a102e52ab63498695002927be20c89ee946b11ac56d45b78d2628d22d9c1e1039e023a0b7c5b3155a05bc2db8d438602290a0b7c16f169a2ab62e2898d0b8a05bc5998aac9a83198c4a0403b81ca00ea69fc0130fb92c9e0ea808e955b19ac42245b38b662c9c5564d3d8be222f269dc00b002600543d64d1b865e1aba2fac88f0bea347266fc8751122145c66f85f51a3530662e08c18964f342469d8b271a7a17246844d3d9a122d140514d3b87c2028a635ccc518d52c9e0b78845060619a45934d398d161b42055c633015618d269bc2250b6934d62e289f707c22f2619086708b6716cc5e44cb185fe19ca5e4c16f169a0bfc6588670969b199c42d45b38b8a2ab42d9816f0ce20bfc42c45b38c3a2f245218583118627442d983e107ee2d341758ac10b3617ec2f586d1042a1a5400541ef836207ba600c2ff0ce12ab66008663155934ce42f866510892a7e1c78a9f047530066998c011372198c49d4d3382de0bfc331885e9a6306b46164d2f801a00143e24d2d8ee620ea695c5170a562d62694c5f10b39349e2928d1c9a4b0de416382f89a4712146748cf29a4305d40bc8197013e07a268fc331063d343e28f8d0e9a3b004c0058015002d346e009800b0f59346600582149a2f0f4c1e68419002600541d94d158026005400587c49a271494687c60313e134362c3865e8c0f0f34303859e99fb149c67e4263858e098a2e3c61d0b8e18ca683c6971a0d342e00a877c9a0f0b1c32f4d058bca08142ce448b8c42023a1b6c48b06d9340635885f50a2e207254ec6af0d6218a42f68b3909b21b3a0b7ca9d02de16da600c6631a0905be0b78a4293b324344ec8886953b05bc58f46eb831a0462321c33913c505be321898502dd124635883970da505be0b784910cd6229a114c1f3045105be321898502de1244493416f82de190c4c28491180105be32189851a1e19b4248816f153a344c17e88d50cda132449286eb0642187415183f90c752a76248816f0c8634044818a9c999318742d94cb18b9616da600c66712512a76495888d10e21a2c2d1c33913b11246248816f1802168c54e84c307c2230a600c49115e62a7654e82fd1a112a7633388da937b19a4450463f8a3630022d1c8d905fa341a250c8d705fa22a2248cd0f098619b40b78d150b6e05bc2488d0f095619b426084c31a2a26f43218d0d05aa0334688863f199208141058d0b0bf62a842cc83bb0b0a161c25082a30c6a095c3108073144232c2250c1c11a1a017440884a10ec61cd43bc82410b460fc231fc1c10956190c02e82d5019a3444062863f0b7a332410282370416270c4db8a9d1a1617940798aa10b320f341e9865b0b0a161c3e280130292030a68ac389021e0c0c689c3e10641344633388769a1f2bcc4df85b69a1b199c48546eb8c7e26dc3758cc889430e543b187791216017454e84a107e1341e33588aa9a07124c2cf859703ee196c2c280130832002c5cb49bd8cce24c22dbc667126d12461c4816f021e0c0c24886fd137a19b41f08667127a0c86190861d05d616da4dec66f0b8a341a248c16f0c86124468182d505a603344de4d0b8cce224a681c66d0cc6190c1698205182e17dc68144918712043c181816f0c8619bc16a82d3018a033410284911379342633586671159341e333893c937b2dcc43a85938d160ce44de44918d16164c2948ce90be212442c288fb0b3a0b2416583d30f75124632c84910b39164e24f85930d59340e249859e995f0b3c00b416f8cc605bc44b820b199105be331816f05fa2ab20b7c663021e0c0c0b78caf0cc624ec3318a09128224d43b9892d0b96195432b86530cc6190c33784c307c2199c49f82d50b6a16c406285fb044a0bbc30b85990b2e084c1e687a500e213a4061416f8cc6043c1818d031282198c0b78caf9a0a198c3218af309822614496416f8cc6341433189350ee624b461d893b0b0617040b782e9195d05be2c185c113a2197c24785fb17290216042816e862b021418a4cdf810a337a670c08519c133ae0428cea8ddf0214377429d810a0a72575c08515d5122e042848a97b302145ec4a95810a2a521b6c08506d9277e04289de801702140054013810a004a590c0851641273e04289ce94fb021453e42ab810a0aaa403c085100d00560428014959f021456749e5810a2792563c085158d285e0428a16940702145014a4b810a292a581c08516051fbe04287ee946702145194955810a25523f2c0850fc90d9e0428366811f02140474949810a252250ec5830bf62872682c667127d340e33189e3067221ec680c64315450f4630383d099ff01e413b8afb006a05ea67dc60719f533f607483cf093d33ee10983d187a2167a4f7c08515ea27bc0058b9699f314a4674825310c133b61988cec99ef) (q (ReplayFast.packedGroup 6 0x139c241424b954a1fcc033c7690395008e39f8743054e082c322890306a22d8c16080670495000610582a71ae6070c37d873d00021fcc40985cc800300043a3802305b5280649e8a01143d1c3e1a4870e943324ac50c8a1f8fe62a9250cc769122220a447481ca94031da441a88f51236072a4cfc1431af5072e0d581b783960b0c62141ab979606ac1c881b707292066281861a8edf14a419c8ab90d65008e011824a8b9b35ac5e5867d0fa21a8427f84f1081627140e18d7280d312cc03443c78b9a0f1a00ec2a70416240c12182db05820b0c01f801c8e3b0aa437141f9858e07e2387c2bf0ed21d646ac83908e172d7c4008769160e2f2c6b58b0112d114064ad876089e7036459743eb81ca037c00b410393561c2455a8819121901a60dd853707be01a440087ff0ed21dec3dc83911ad612a42518ca707d501a60dd853707be13cc2548ab70946318c323847b06a60d445f681030c1e1c2c387871d0ede1bfc09f850100d2107c0b087290f7913ce0dd85370f4e1c243b487b1072235ac2798ca7083e0d444e28c150c1e2fb240cc3df18c50dd61db881883930724593412f818a04ba022c04505fe0bd652188d8808b011411e42f38a0e352a11ec2ff0247290c49741218672278c2ff868d0d1e1ad42958d1c820f0cbc4f140459aae12ac0228121107a24844a0893f05fe1334263890f125a11cc1ef85bd09f624ec215811d10f6041c0138683057e27b451387d70fda036c06587951402281a083c4ab047a041c44b411d81b229ac3248a26820f12ac04282f301e6041c08e812315861e943cf807704262e3456242f3858e2b745a882f2847b0b1c153820b06ea2c6c1a082f305e203cc10c823d1585048617a84cd09560bfc26389291256244441488e9120a14dc1ef85bd18ee03c4438860f0c22267c44689a309da04840138b5f10021da43ac8d4682430b1c0908aae934719f429b87d1135e10ac3f881b103861ee44e284570ab1267e29b867d054e082c4cf84a30c9e0b4a4cfc20b0f4e1e7c39d897b1206090c6a68aaa847b2a1411e42f5899a1f044cf82f5013624324cfc485004e026c6ad47c1813624f217ac2c7095611cc17f848507be16f46b480f10f4e1e7c3d1844b0c1e18443b489570e0e284c04d8a731ad623e441c8d63112a1b9c6ae84f91272268c2438bf50b96194c61f40459aae011417f84cd098e243c49682f5004e292415f8a6b10f62824321c643112d0bd649f85bd07be12ac16382f510f613f406c8a6b12b619343e0879f0b522a2456142f5941224fc2de83df09560cc45c0834105ea225c153820b16360dd63af87630e121cd4561823d01e6086456e42f5907e28241988b8106ea0b1c50f808f010a01cc11582f5020e047455985170a5601c449d8c1d144901162558045133e133450c81bb098e244441488e9120a358444685ff0fea28b63488d1a8feb009c5af87f5160d28662638870933f12ac17f853708e60a0c521887492b7255c4ad47ef93c62182022cd57008a1fbc0138b5f10021da43ac84c71a8d1fbe29b869106620bfc6778b8106821912022cd57099a0112322c2a71aa9011625582ff008a009c1a4864500822d3a322c2bf06921a245af847310021fe438087690eb20ec45218b07071e263c4b489170fdd011617f84ab0d220cc45c08341143201040228043106a359c40f899f0b7a1fec3228a1094330bfc1638c9106621a4450f8b8106ea023c0488341145a23d448d8a190a6e321c05a4a2d85fe0cc43488b81068228b4153838f0ebe26ac481864914212e06163831d05e20a5e14b8cb8945b0cc45c088e1120228b25c0c331095616f41ef80f11ad2112c3cf8a2d12ae2ee42768b8099df131c3488cee943312141638691143e224c17f808514323244115808f05ea041c08e8b971566145c29584830016197c2c28936945b1a4417f8d7f134711cc29b82c7192212ac0428a190fca08ac04882f105ea268c1a080f3023a18445168ab30f3e1c244cf84ed12ae1ec43fd85590aba121c508841d036230526bfca431121071e1c783910552071a1f5c47b07d62d8a6bec3ad075e14dc2514aaf865a2aba6bdc1c902e1025e04b81c69aeb14ac03841f983f235d26bcc87707be21aa6bbc041008a12a222ec393083e1584154845c95c300340a38ae1011d07e617c81f9063935d617c831d052e08aa6b9c2a7072935c61c78391054e06ec4304d6f89fa03644ad4d6d81620372653c1b9194d06de1548b62835706ac0db86e2839733140e54b4b8416240c40982db05820b0c5a544ef8aba107c277876e9ad70d4c5844d698a6e30a26b3c041008a2b0a0e5c1cb05a518be2898525091a18bc32f84190016005400983b89a6f2d7c4634aaf810a34dc557817b00ee1f526a3c91111d220a445f82bf0d120d245838969131e0c241c7820d1a8d2c06580898e9acb2ddc2fb83d5007229d25a7c537169e26845164d639256357c43c4d618a6e035a6afc5371aa135761638331065a29cc44a428f851e184c35d4d5b86920afc34488f9107224744958b5f10021da43ac8b071ab30e3c4c789690fdf032c06d81ee824304843f74d5785fe2c7a6aac38f0ebe321e4d58a29120529ce29b88f9107224744958c870ebe1c244d58a2d120603cc5398a28990f0a9c29b838f072a0d040e182f3016a03cc6434d3781be) (ReplayFast.packedGroup 6 0x1a8c35084ff09e217944558613078e16f4450402f901e039c196829d0386126424d8cdb139e094c1d9831b005e2b240b5813083870a74196865d0caa11f423f83b7063a33f4129800a80c300ec0738157004612140e28045021e127c15e80610ebe25d40208c07110a086c03e813d857a0b4c4b0820d1ad901f647c867d12d5018615e815716360f2441c891d064614dc0138d370d1201845c88b07071e35ac400821b045a070c3a9875905b61bfc03e8c07060e0c2405887210e8204f4204824887930e3c2aa83908647117414e832d1636039c0ab8485107614dc19184990936149c28a8cf318e61a141d983c9121a12cc5fb8588864720ec14e832d01ce197432a847d08fe0edc67e80770016094c18e832319d6201a24fc89d114622bc33e8ce50a6e1fe4322897b0d461a8427684ff09e2126424f840b115611f42e98d168003228c44e880d10fa31c4481800115520b6a22ecb1b071e0e442aa8894804700ec0e28023178e33b40d8845c82a70cbc348865d08fa11fc0a98cf904a61acc304886e82a70c740a9832288bb0af41a789031ae21d7c29b8add08b9008e01d81c5008a1cf45578b5110c614dc55781bb134a1d8434883491146227440681b7004625e24d2c6911ae625e6083887c8e7b14dc322887d0362009c6a9873d10c500ee01d86c1838a170e33782df8b9623620cec0cb166900ee0e2803b033a14dc1a789650a161d7c56e89cc833b00ec02282df114d054e0ce815285bf0114451889d101a0b7c12588ae85bf03644c78b65004e06c443e403b838a00ec4df887483631a44083403b85be0d3c3608c1d0a6e1b0401d82de80c31a2404689a50d7d00ee1a78045057a240c4ec88f91072247444a8061004e06c449e8589127202142fd870f0b0600ec2e187df18e6244c1678978836312b41a78bf715ce2b743a6875f0f221ec43fd81b093b30d3c3f48801156927365798928935b0cc434886b114821abc28b85ed10391b0629b82df069e1b040138689171a1afa360c6c105bd1c3e1f08b008d830d3c322869106621ac435785170d0f17b459c4685859e051c609801289f3052c005445d95e6224a16fc045114e218c29b84ad008a0b7c22e8b51155d117645784fb0cfa0d441a988a3113a203435189af0fda070c3ca8b630df63524103820d11de30c416a42df85be22bc27d8ab50ff225ec3e842df91462274406864510fa0ce40308c15004d018634486bf0e1e200201dc061007506c635f86c10c8e1a14343861108ba06c427c41c5898e0712144c5131a4d07160e2804505120b7c439470b8b96277a16fc8a912ca2492144c1c5095601141448867099a2d1429b82de87270eec2be859685bf233c46a84f307be236c58088d8851307140228b45099a12ac16f8289069e357c453428985120e4c482853717ee24a458089268727142c3b387b90a6e26b2144c1bb113a229c45084fd0a6e11cc2ae89cd0f621ef43d986850d0e1c244d5876912ae35a43608393090e0f7c1de828885bf2d1426684ab10c621ac1a7853717ee21dc5808874808726243e840418082010c16f41c5898e0712277c03307ad071602284ef038a1c2c46b47c18b8a2f8a385c8a90f822c7c49841c5899a0114277870b1136043c46788d5102a232c468815709562c7c46d81c5161d1c2e5a284cd09561c2c4ec8c3f069e026c4868b0f127a0914580c5c11601276638584cd069e12ac4ec89050a6e2fdc58f892893b30d3c25589d90662009c5af88010ffe1da43bd8b1b1afa2d3a4ecc34f13b219ec5c68a1093b312ac4ec82bd1206278c44849d9857a240c34e8b1f13b20d3c15e89030a6e2fdc4f188928e17229c385809b115d1c2e3858aaf06621a4466685f70d5d1c2e29b88a711462274406870b0c8a009c43e8b4f182b1a444f1419983320e1227cc1c30dce305427c8559083a121a277c04509de235c2668b450cda22a43e08931160224ba5f1c2bd069e19f459887e90afa1c123e0c34f11da24545738bcd12ea24cc3af8b1b0242223a277c1570956011408784cd168a19b43e088d11196205444d88d5119e310c5f181c586ba0d7c29b822307be16f46b487a30e121c1c39587b1142616ac0e28ba30c1e13ba621c8d5119e226c5878be391b62c0446c4b0f87be2b9c5f18d688f831f04453834f0a6e19144468bc7187e0cb45874c3f869e307649587e9100233925e3c34f004e2d7c5c6c7e910012c3e51686910c1234023e0c7c1161e0d3c557809b115e2d461988cd6965f334c3584b0f960222ac5878b2f1afa1fa43d34b4f86620ce4013880911121c2a597c917106209143858331004d2c3e47881570a6e245c41882450e16009c34886b114821abc3228cde9603160c5f585b5001207cc58747c18f820d3c58047c196021f04484853717ee24da3e0c5370f822fdc56e881f11c224043af809b16361c2c4868887004e2c9e3028a2c8f8320d447a891b0f821c2c013833113bd2c06406889d1146026c38588af004e0cc44ef88aa95bb25d44d58cbe955f0d3c1a4889895530b0416180dc95131ddc1f84a8597222f1a01dc3cb042600ea539c00b07a928964398a1f8a0e019c3f987d08edf2aa42d547479272245c41888f1049621d239ec5ff0e791cfe1c8875f135628a4169473d81ce1dba122c09b1271011617f80450ce5080e122820289cf))) (q (q (ReplayFast.packedGroup 6 0x329406180790caa120434243858f721eaa019c5fb0b96167c527828100660f52124c9a11451034e0698248864717ec31e429b95f610fc577819b8536262a0ccc9571521027607088530a56294202dc05b0485006602280191092235c46a84bb013a313c46e41058d36052c479831e813b011400c88d71092235404e810509da13f4433802f16e9041625d80d512b61c4c102820b11b22854440870b0b960ce42cf85990cde219c629871b07f6233a04ec019008a01be424875b11a900be3488a0e80330114082801910aa2494495819900de08141a788a70692009c1a08a19041621c4493888d0b960cb42fd8a750b32194c017804903f101be42a892512560664495891111d220a450c80578cfa070462f82db0dee2d8c0688bc10552015c3af87610eca26dc4d5897b0fa22aac27f88130baa01bc35d85530139066633e891111d220a413082350ebe1d8429a89ab12f61af451887d10baa10a43c28c5f0087082c2054019820a066400c893300860d3c1a488a9004e066c3ad429d8c361c4a0cdc205105e20b44768915041624bc44785cb0bf61664329802f144904c633e875f0ec226ac4bd861b0d7a28c427a85050c1e102a021c043105e03545b2888f130e1d6c4b08027040a22a449780518b9617ec2cc8653005d010e4398b5b0a0e010a017c7e5056a288200cc105033234b40988773003200bc43c40198ee603540e08b65112a0d044c38027123a20e425d832d00a20aa45b18019130901461a08987004e1dcc1a788af15ea0b1c028820512722fd42e585990ca62bfc18f83d109f101463b9834f115e261c01384bb01aa01440488b3d00ae1f9438987170ca631cc4ab86ed0c020b5c121864f0b76294c1dd8597127101463b983410382261c013891d107212ec5b18cb5003320e447c80d50c9e23bc49c8bf5003201442e58aff0236194c389819b0b2d0926028811a8333011442b809b10b902664b0809912cd0416022810510aa24940e087f5135a21c40668199065e2d94446422d92c2229a0ccc70b124d0416022810510ae0664116832f03e908b642b8b6d111d0666082819883eb261c46041998e1624ba0b0cb2d1151041608280d5130e009c0b0832f066200bc5b2886082c304140e08987004e1a4425d80d51912256c3d989a6827f1a445978691058e04fc68f814b15c6333c45e413f8d22032404282c715ee347c0a589ee8263070406a839105aa1d7c32481f4820b0414022813106720cbc420813f108d04c608280450262211c09f884113c617fc35a852b10a504fe63d898e827b14ac28b8d3e82633054082c045108604144208131066229244234131808a1c2c42c410598f62d92070cae30d621abc28b80e081cf16142cc40e18bda34fa064c52b0c121aca01dc2c3007501f61d783ab11d2294c4254045808a000445888df049224d449088fd107a0af403e87f30ed21fa4607896112060d041a58343018a225c46480c910f606ec09840c9898e20fc0e1829d065a126c24c89cf0f4a0f4c49d407d827a00041248941008a22c449a8acb00fa140c070887a80fb237c4588acb112e248447e883d13da1a8c35388c90cf619fc34085e501ce1084216810510f606ec03e87610ece1c9430d87b902c206dc064855f03161c7c09f407d8376303c2858395069601f2073c92111fa20f43c280e70ebe1d844ba861b12ce0814191893b14ea24fa082c1051275039e607892111fa20f41e340e18002225c09e8941008a22c446f82bd0492131c49a892111fa055c073838509da13fc27880e1093208b43af89750eaa259c102819911920d0c341882b016e1a820ccc83f053a0cb40e189230f4a06644f2807719b108b607384c7093211c415e8c0f079223241a18683071e1a8411687e90bae1c121e4c83f053a070c4b78922870b25044f686a30d4e232433d867f0d020e121e3c22d0de90e1644b892111fa24ec082840a86470af466280b116210416196829d0bca039c263883f0836172c26283d30f4a0b3c07081050d090926000892d126a12b412442858b9e167c2cc83cb176108b6154822c8493011400088b1027a2504496893509f60a143b08248850b0af401d892111fa20f44bd8ac512ce1a8c35384270cfe1a0466287848493000449a88df008a22c409e892d15960af401d892111fa20f414287f312ce303c3708248850b24d44a08c0f112e0af449684fb107e248447e883d13da1a8c35388c90cfe1a0416a80c501b221ec042840b0836109c2108ac50e961ecc2b181a912ce248c04c852d06821faa124cc6b0fd10266012882b01620262116c2a51785041626f84db104e2b94061824d020a0e1209ec001027a131c0e2c9bf127504f6000804511620af44968a6b10f62824565864281330e3c1c8815b01320a1448c41318ed20e5403ec1b70e3901862c28d28808311f42d3403b81960b52017c537095a3542000c001125e07144df40238ffe1ff43bd872b003b12cc2de83df117100063608023008a000400e834f008a008c000801d057a00ec24281c5021e00bc3af89750082301c442821b15ce1d1c03e813d13a22802017c50b079221e200ec80d113a228c457824b10c50006011803b090a0714022810f02ae039c0308341069e0d241a98351155e2274457867d0a6e00bc43e80010ebe1d843b189ab12f61cd464f801d1026) (ReplayFast.packedGroup 6 0x1ffc3b4877b0dc235ac5e586e30e1a31745fe84a50c9e11ec66282d289cf290c42c43c7878e149c28a845c8183030427342e3801600545cb4187935625d40c5818714520b8a33fc331065e2182322c4b30c8900b6207802c8cc71a2c54e44f382de13ca256c4ad1add154e25685528c8b198c4d1402d810200b2215c4f108550076333801c8c8705bc3f443cb8cce0f2a09fc331027d008e333802289e712b42794613865a2b822ebc0851245174e67689ac8b4f0d246a945538cc635a208fc2c9023d0506165814081930ce406443d18cce0f4222ec32d08b914d63488d1e89df16fc50e415b82de056a144c51b0511131634889fe88e317dc39643e384a20f8a21dc43b09dd04ee16182d4812f04ec18f403f807e025a212c20505b50f2659688ac87630afc013418581b2263a035c10f0b4d013e1e4804f14ca0f2402784c9090a01ac2d3404f830a0f2402780d5090a1adc0e583b107d3263c01343b18d22016c0e383af90ea0cbc5b98c2e85e7180c45e42758026002c68541858792013c35b8485039609d452c88ab057a259c4b0890316e6036458e818510e909d624286b70792013c42c81cb8e16172c2fb895507c216642cb803907aa104423183e90c7a1c3c138858b0429071e35786b1148217b42878d3a830b148c095c3390d69016e291802e809f0f2402785a700b6013c42e8485121a24e409588af0e1e09b449e41318d862a22095c9390b96035425884731076247447c883916ca22544c3875b004e08140288aa110f20eec033879b14a5013e1e4804f0ba230aa027c3c900b6132c239891d11f220e42a8890d095e04ac457834f057a24e42e589d1127a16f4573822307be2fdc3a5874f12ea30143e589570e0e1cac3af860f01e6072c481842510f22fd406281d9009e2fca095c2ff0227290c49c407d88220fa202dc05b13ee0f22035c3e308ce13242e88a9307fa100c09583db15a21e2a02dc05b01aa01ac2e2807d1202238440f8909030a154a03ec06b0b8a043c33e83c9071212f463684ed026201f40898bf080fb017425e85c501aa043c24283ad075e0eac478807d0d86160c3c887130eee2d9c52e83ef0a6206a45a34113897a01ac2e280d50cfa0f8408985830b6218340e386bd10021fe43b486f10d860e445e5898516d20efc4778554838f160c3ad8205041629d437485e5101228c413a87f2822712f463684f50a0a19f41e4883108e6044c4c284710f0a071c51885d50d7a266440082a50ed215541c841c78fce1fcc4d58769156a2f045e5853f0dc5044e25e82f310ea20c463684ed06820d2413a80270f361fcc1638a5314620eec2f2875b16e60cb457b87cd1a76118c58c406b80d6242c41088e1103e240408988a1143e21ac06a890916ca261c3ad8887004e02d6102805080d70e2425e805d030202d45eb806b0b962cb4456880d0b1206163b4827507222f2c2388554816b060425e867d026202d20c0c05d11ea16f4545413188e6060205ac4bd05e6035405a813110ee2d944c3875b1126009c10280851a5e0142098c5cb097a0354098805d16d21bc42c440b581aa24dc418813080d71124262405b87920f8402d884f1202238452c847311422f343e0890a80b70f841e4848500b601ac2e2870f0cde132c42c406b8cfa11cc257818107920e245eb806b016a0ec444e82bd0fd21c120c0c447089611245a440b5816a20345e68834816b12bc179867d0792154429a8a310fa2141427a8b4b0816175435e88010ffe1da43f4877b030a0f44456406b8b960d3c615884480b719f41e4855114b2200c4258851143e11cc257884100b617142c5867110b2160c2d885b50c1a187c30b804b05de252403586bd10021ffc3b4877b07222f2c0c281c703021292035ca5910a2200c4258a1f108215441a08349004e0b1c0358843065a1ba43e682131a7e330c3ee4093828e05da035c35306a2287c153820b00d6024c3b087331ae6025c54f4093975225ec56285051695016e42888031096287c420867d0792154442d85bd07be216402d853514621f4428284f51696102c307857f17161af202dc5cb10b62144425880307921adc1a08349004e0b1c02d8843065a17ec57a87cd18ae118c69f405b8b7a0a9c10580930f4e1c2439d805b0169024e1a083df0b7a12bc23983d1094e1ae407982f9043230942d5406b84160a9c1a983510cfa0eec1df83bd0b2e179451887450fe601ac3b480931ae5169e26483e300c516263bf87c90fe62fcc2f28a308abf09b44554555835a2ed22a9c79b0fe628c42f289fd0776277213ac76904e914d63f387f313561da40c28ab48a17261c01344f9929205da262c9d91145127e34d8c0c89030174120447191162612098c47116ca26143ad82c1041a04c41c88bcb178234c2238c35106a611c4154848088e30d4c1a88471037a12063ad820d16c111c61a9835101aa0e5416d8763041a081c38a8c2d09622e7213acbc1130a2e843ad4113869e19f424f8bcb07222f040d6811309021f9c51886a30a0a27142ea86bd10021d4c238411389ea11d435187e712ea09d408981111501127e3af848192ea11c607e827488bb1a1434c8012830b2f2c1c88185038d10b64c18990828304240a080c28813147c35643d188e612bc4f343cb895e0f7c5618c210b550f2635b8485071200621e3c1471a42)) (q (ReplayFast.packedGroup 6 0x30bc4354215821e0d0412f816f096e070c10a828f858e1a4429483310a6a1acc18e80bf0bbe302c17c4215986e21d20e1c04f0d6e0e24414891111d201740d5801900b621c2081c69911f5035e378873b123e045a049c6f90f1a117a019c03f0066024c49981c301ae009c69b8349037d035e35b8d41009e24ac49983e1121a017425f81c101ae24f42e085830b6a086408188af069e03f465e41038b0617044e882c7020627f4093847082070f342478c730cbd035e29b86b71a82243402e84bf038220e447c891d07be16f413685a701e222bc22a845708b6183430785cb058e035c08188b481af07041a08c6909a22adc23887a70c6e1bc439d82a31765024e01980d7012624aa06bc6b71a82013a02bc5f90b2d00ce10a8033038600fc06b89d100ad092e68b81278d36267202bc23b090a015c093423b896e12d448340d7842a00cc0e1803f0956035c013834907c219f411d85c10b0616c4306816f04961af4400876904c22f2c1c8898f12d220b447684530aa908ee1a48126844f17042c185b1188a2fac2cc859b13860b341134235920e22a41368930844f177432f869b1a2d035e1f084ab0cfa05bc12580d7024e17042c185b10c1a1af4400876904c22f2c1c8882d11da08ea093c23502de092c33e882d11da241c49883df0b7a089c11d86110442049a11dc3530aa9089e2de805d08b213da06bc4ab044e121402b83e10b82160c2d886170c1a12ac0b7824b0cfa035c0e085370bce2fb440087ff070a1dec6be40d7895605bc125867d105a23b443983850fe6200451887d10d761794276853113fa123c47f8d1680af05bc113824b0cfa08ec0e085370bce26bc27f84f101ae238448583850fe620045188bed0c1e010c02b40d78cfa070429b89af09e213fc0b785e700ba035c1d683ab1afa23d43d185bd1645035e29b816f0cfa0e1406b87f310020a3a11dc16f049620b4476890712620e1402e85bd07be1dfc3d387c90fe60fc451887d1084e08ec3c384d38baa15fc2d2422782de092c2698c79105a241c02e81aa842b00cc049c1c300cf13044df40338d6e0e24019803982de0062019c1c3007e00cc013816f009e24140b7804f11d224444148a49111a17ec2e58039125229d41028968807312dc02e85890ed2263c4b48bcb17822e4c0688b60806705bc027855100660d3c01c88a6806705bc02788e9122220a433e806710e200cc3f988010cf100ce0b7804f11d22444414876916362f2c1c8838f111a1554151832d18be0814019403982de013c482805d11d22444414867d07c6172c4df84ab035621c41c287f30b1228c435189290bca13b42c1858b14ea27f42da803907aa012c1138215081a01e44a4832d01250e163b48bc116c60d4e62f8cc5018e31720d5c1b3019a30bc16a811b041a06aa0e1c1c312710d46300863c849719f45c789150ffe07041c2423582de338a0e1c03f02de129441888f1122e242425b81c3125e07041258537046a0d4c1a88057041a081c61686e108b626ca147cbed051e175451841c3921200fc25b891711e220c426081c300ce21d428e86450d0a12dc02e816f0b7a0f7c29f84598cfa0f7c2de8207041a12dc02e816f072229343af87610ec603ec4d5897b0ef21af435f8c8d185a28c41f9860f0a7a1164021464591e220c448b806710ea147426089090c8a1a1612389368c8b12dc02e891711e220c40b785bd07be13dc29fc1a90aea15ec2988455156a2d041f944f78cfa1cfc6658a770a7e18441548c6e8387130401f805d1066245c478883106820d241a8802709ee08345b981c310ea06cc066811b05aa06ae38a88ef0ec606aa27bc4c100ba20cc48b88f1106230bc43a81c311220a9c27b85bb0cdd13de53b8c5f0aa9070e0e184f68bcf2e645aa8d768b9b0a9c53b44f7810a13da2d3c5610f6e0fca27bc51d1382125c67b80e30765134e63c88ec848f130457940d78cc2035c671423b89a611e425141c788c6180458c417f8b0a3342033c67d02de019c3f9880114621a8c27b86bd085217540db878480d300e41d9403f80d200fc35b838902b311ec4df412793521af201fc0690d6e0e2423d85e700d2169c0b786b7071201142e68939130222ac15e8ccd0a36154423d8ae70e961d5c0e380270d120c24183803f0bfe2544346868f1572295c0938d3a807f2b9c3a786ed04460af448b889116e60a9c4bb824705b608ec0bf8159007d071e34881c712a20cbc2f68b73166e0b6c0628040824f049c5ff462f96e6259a2e6c0690b4e1adc1c4847b0b9a179e57989368b9b0e242d0898117ad169e1c486b700d211ec4df84a582de013c493447b899605bc022406980d2027206bc4b3094902764df885880d305bc0278855071213042618857109e139c181866d08f6217403485a716be210440087691736210c19c809c80d30b7429b84ab02de21444258803108e0b1c3488ced108201a442d862f0d620cbc06b884288f70b740b7804f10aa130442b853709562144425880308f605bc02788550982130c427885910ae200c42588510496210433e83e109560d041a48847094a216c2c185b10c1a2fb440087f90ed225ec35085cd0bca179c4fe8843079a1a12252c3510b7a0f7c07884a50c1e13fc3224685858e0cb457b87cd1a7d12961ef80f10856183c6348a1314c21b8223dcab51002) (ReplayFast.packedGroup 6 0xf7c25e880f0eb626144c382050576009c34b80d70a62150c614879f0d860eec45585cb02fe167c2fc81f481af1a5c06b43af8ba219c21c5c1a908e6199c1ef83d1094e0fcc298811108aa2f6c276857681af1b3c3698621142e252406b432f964a0fc2141c37905e106364c486a081af035c288897c81af1b3c30c81f5012f14845d54009831a055c019800901ae25041c48283012e0cbc1828c1e865f025c01980d7031a033c004894111920cbc5b28896812f035c019818d019e12c42398009128228241a086b109da2f8416a879b05760afc39488c9012e057a141c18d019e00cc00480d712820b5415f88c90eb628b41058896831b035c019887b050600244a0834101aa0e2c198803301ae06321c5ca090d62290428b82d500e20aec15f85df11910a0e019800901ae250450486af066206364c388c882bf06cc067815e81af0d040198485021e035c504818d038e142a0c6c50b00660d0406b8a090da614c40b780d5031a2d5c07e84b108e634e41c585dd03fa0a0a1c5c03314121b4c298816f01aa2d5c07e84b108e61abc19882838506218a0fecd2b005d0636019834101ae282406a8485021e06341f481c78da634e416381c7079a02fc0d1832f11ee042c00885e0831b035c0c68b2d036622a4431805b0a15063624284b100660d0406b8a090da614c423980d502de306c079818d0a16071e3698d39058e34941e681fd065e0a7c2f085af038d063606a847302de12c4019834101ae28243698531183603f469c88a919020eba0aac9f90c0627f206bc00901ae261c0c640d782aa03541a08009165a22bc22981a9036607041c588791266320436986d10a6212c430c861d122624f4290878b121a0f442de805d01ae1e9a229c0d5068200242588473165a22bc242816f0da61b44298861d183603cc14f43d991820d0c45443d78bfa14ac4f8429f8da60a7c17c43cd8da21ac457e8a410d5e17740fa43af8c320ebc5ac41f5883207d214fc29f045607f600881fd0cbe138424143af8bfa147c4f842e38c521ab20fac01305c506363458697118d00264c38008816b035453285cb121e29743ad8713040a082c3618aed112d0026019800911922cb445884b1107e31b4283887b16da225c49d80b50eb50026004818d0d2e1dcc0fa418d930e06321d5c19f09ca152a0c6c0090ee60d040c684b111821b4c163882f18da141c4398b6d111e1f9419680810f9a152a1a8c465056a0d42004c0090d2e142a1c2c449069d0d262588d6716aa2da20e3c8f70182341a004c18d0682043c64086d30da214c42a386210c3a18641da84b118da141c03181c7001221dc435805d07a221d41c287a2838f043c0098015021608ac692850a80130d04368861d076a043c03186d30a8e118c00489091042172c2fc863d16062db44434009868206340048af902ab0aec4c2400988c60d040c684b118da13b4368861d076a043c03186210da6151c2988c81090a0d244a48075075600240e38b730eb500261ec8007001200dc085822b02e634940aa43ab896231b428284f509da03540b785cb0bf218f42218b0307761b0c4ee879f0f2a0f446b3834f0fda23d45a58892870b1c1c3958384831b261c0c68361965a1dcc454418d8712043c0c6834b02a622aa0c6c4b1004e1a5c1a086d30da214c430e8d0906c2060c0c680d508e6306a1b0c0270d2e0d040198b2d11462034407836101220d221c2c5f90b962fca1a7c44718510d2636986d10a8e122a147c70707e509ce23184510aed092627289c8842b1a5c3e68c0d0da20c7424185e10402197a104c5e10da107de3478012839709cc15684f8837f2dc409fcc410b3104ae36f88ef04120b4a090c68d1a75041e27a8bc48207003400287dc808303f425a8537008100fe449808508ba1f12019c033007e130c33785d1006501ae2618a62807f00fc35b8389007100fe01f806b0065010651d8a7f04921652019c103006600fc0208107004e0f8435b838902de04fc09581c3024206fa0e1c5cb15e62ddc51e84931a2e1a3c5b541bf8bee172c4df81bf0d5a0a242498a36837f194c346868f00fa347209fc6b700ce072a083c107090a04fc2e98b27037d04fe09f823b090a1a4402e8b6b0ba613b45ad83910ec61d9c38a87b9023603344d38872827f1a4402d813f12a106fe4358c37110d04fe34e8ba7186e2fd2020c103006600fc09f802700822422090c1bf16bd010602081c303822d6c0908a49111d070e583875f13562d7c497412b8d6e0062020c05d02de013c34489270982146c25b8041035206cc2ba85310d7e20043b48b9b10ea224458e812a80831a2402083908357218c13688768083146c260875f0ec626ac38a86bf023614c406285730f3a010455c846307ae25442f6800a827f129424285d30d220ebc35786b113c617b45b98c2f19d1041e0b7813e820700fc0198349004e041c08783890206054e1818a428207041c0b7813f0d220b1c2e589bf0bee2dac59385250a26124c246859f0b2e040c0fb8d18827f013c35b83890032016c5938871186e2232083c691069e0d0410a813f020e221a09fc1c3027e054c25f8691035619fc3f74153896e054c0d5c05d0355054e348886110e6054c260863e835720c447889170355070e0b784b7038508561a788ab04be05bc0278341021e08544828b73051e))))) (q (q (q (ReplayFast.packedGroup 6 0xf0a10ec16f0eea1ddc38487bf0d4a128c2d485a50a6e088410e43e380ba25a4459848507be16f40b78815119613fc16982db0c9e0b0416180d10dae1db41e183f10eea25d438484a30a6214dc1f188de881719bc26184cd00dd0f6e102820b0dd22202134c31f04d20c920cfc32d017a0754559835100e614b40a58170817b285c02986d3033e0c7a01bc3db119e174433783db119e00dc06284ab0986133426488d5109203bc0768039017a02ec2058531085a1e4438487e11136263c4598697040110b601c88d508e6235c5f28be111ba13b450a89f0881700e446a847311ae2f3c2058be517c22374276801907ae13ac469440b8f2225d45ba83e38d2e1b4c1a0837919cd0f6e46c83e307b603144df849508150f8e46c85cb07c626fc094867087c70f8c44d88d5165a21221f1c3e311b2172c1f38a4312da19ba1f1c8d90b960f8c61a88d487c712141f183e7085a226c58088db04da212426589be885b12140628a5901da316c1058881040a205c028898f116510962988c28806f00dc01a80c511b2102e2048b65110100e601c88de8813172c55042e18b0e1ba2125c1b5162d049e2e582c7024e160c51e824a858b1a84351842909a6102a101c2c50eb21d4c17083070432080a14cc5131a89082612982ab04f901ee1968a95049a01ea100c2c711ee0de4683831f04020cb4104429791ee0a5c692401982de28243458018822301ac16d829916d604441f08653175e070c03e40cf819e2f42186c033125a002442f429981aa033446a852910cd0966186829904b10d6e1ad830705161af21edc0c508490f1e35a86b10d1e33820dfc40f082e182a0c7c8131555049e2e5858313fa17ac2fc812711a5060e07181be82bf07040c18119031e057a1c6c3430bd10d8614f8aad0cbe027c2c681f48693204c448410b832e042a174c08b0702065c452429f810e05041d9418383061baa147c44b0fa61852107c0110402092419240b5816a083c62f42098d2e082447b4241891e2e520e5c7a70f922afa0dfc32d059e0f1a0dec20512cd06ce28a8c5881cf17cc07341ad8ee20f0a02bcd1700ad0666689868b0d6e17dc0888a791a0506066bc84a8828b19a43d387a30ea61cac172864d0b5904ae3c28681155502d647780b482231a2c5b540b585aa031c095409f8a92051204bc179013e05d2004c0090066025c49a80d50ee62d944a088970bfe28b45374097801200cc0c08485071227dc1f1890f1276172c52189bf016a06a40d9887b022224fc2c18a3d0b6216d430f82e905d60bbc0cc865f035a02040de897d012e144403841bd89c611420d6c5cb07c6160c2d8861f147a20fc04781ad012e069c2748070835b172c1f185830b62187c41f808f147a26fc4fb85450aca067c03885f914ea06fc15c82710395066641f8199011e06b44be809709b601c20d6c4e108a1066606081a70fee159403884830bf202f45bf8596822306f40d6805d096215440198921107a16f41ef828f054a0d845ee8110830300240198b2d1161035e21c83da80b72df4120822117f1014e0478a1719050026019805b019e06cc0048485021e014c14f84b101ae0604004819912650a7e029805b019e06cc00484b102c213f42808390833312b44ac826082bf26d41c840538962014c69a805300661214087815f030328240e3850a82bf060449c89f700a611cc02d899302be03cc3cd86f117ce0a7a0c0c9f700a612142e581990bee343c0c041998b9611cc02d8199121a264c079829e833306cc0048be700ba1c4438987170e2a1efc4ab87070ec60e34153815f127a2fd45f9415f819e31fa029c03300a6282424289f70812057c2fb85cb0303255409f415f965a22aa029c10f0712114c02d84590302342406781b30a0e11cc1a4842d07922f6c4c9889d11421e6c07d80f7131e0b541ef86f10e520b0452d80530dba057a06bc5070722035c0cc8760881317f4204442d88e603f44c940d7885a0e4202dc0d700b603540198a0916ca21844f1867f131e21921e6c5170be9016e06b80331412016c285833106f20b1c1e641c786f2071a02dc05b165a218a02dc03301ae28241c4805b097a14ac28b848b091912f606b802f0a1512365968b5880b7148c4f8805b07ae17b42468aeb039a150c64083830c42274a252c2bd057e2262246c52313e2016c1eb85ed15d6150c4ca89d2891718645e78c950da111de31589490aed0e2e2f68b3681af035c43c8b2d115e03545b2889510761d6c4c38205004e014449c4181965a22ba06bc0d703021dcc4398773105e1d6c4c382050416009c4978051111d0e162a486d28303060406b429f930a258c2428985130e0aec0138697053d0a3e1ef85bd00ba12f42a88033035a0a3c4ab81110442090439887390e121cbc1c541118cce0f7c23984bd06c21b9c3ba87af0e120f442538541022211da147c5bd0e661ddc120822106c106061f1847113ee12140b78473096206043af8709130a261c15d80270d2e0de43698ad3053d06060b780d5069200241c8838f03022384480848a830312c40b78181091a1114223891b070a16f43d1805d051d12360048391071e05bc06a834909170a9462e855488e317145e4436187e20fcc1de809281af035c1b0845987c6028a06bc389021e035c1b0845389922c5206bc3611a122cb443188a1115a) (q (ReplayFast.packedGroup 6 0x5ce18089b0807f00cc49f803f10ee06ec0b989290dfa242c49b89bf029e12ac263893d10b6140c02e80cd053a046a0b9c9370012216c01f887714860bfc04cc965115900fe01f88c502e624f404c892909f627b43f987690fce1d5434182bf123623d441a8bd300760b4c0bac6e1150905ce0b980991252002442d8033127e1a2c1eb866f099a24dc5b585f7027e145c2c28d1482e7172c49b40998132224c01f8a49118902662a88033127e00fc46282bf071220dc0b982d5018a0b4c102893705c2290c2e589bf0bf61ba420480e704820c0c303865b07a6124c1b08d1707722c0c0a482570c7a02a456d403f813200fc0b9c4c7025b26fc49b403f8aa200cc49f809919da24f41c4891b11ea20d442d803f112609fc3b0897b12060d4c324818e807f1a5c41b825f010a0cb40c1803f0f8a03a40d9812d09163452096c0e9065a1a5c2938601079e05ec4268443015202f204cc9290012216c04c8937148626fc17f8129115a04b45658893065a2aca096c9290012216c019893f013224dc52189bf025a04a40e48697106e285c02986d30da2050c2a4861902e605d468a832d088207a20e4c9290012216c0e48c391215072622a8929013200bc49e84fb0012216c48d88f5106a12e449b8a4305fe00ec45681c90a6215643d887bd12ea1c243b48643128a1b846358966839324a4004885b006624fc49b8a4305fe22b415e89bf025a026434b88370da62f3c50b8465014234540a58c3302e502662a88033127e1a5c0ec81c9065a224c04c84310a5a07b457e409983920cb44498033127e1a5c0ec809903da2bf40f441ed86f22b2c45641e9806624fc34b86d10c421b4c1c4821d126e02042e5897283931544019893f0d2e076404c89290012216c0f4852d086210fc0f688ad057a0944494800910b620dc1bd8a170392240c4498085056a0d444a58a4f015a172c0b8802b042d094641b8033127e002442d8697181a1b4c10e8081133e02f407282cd0f8908762a8854a83db1a5c1bc82ff170107a6019893f1252002442d883709be2bf41bc837b115a072415e8961018a05c4481803e813324f4276855102de246c47a88350bca2ba43538afd0fce1fcc1a0837912ea1da44568c0f0131076619885170a560764357410586a61b8a01fc893065a20dc03b807300f200fc50b810483b317b468a41a7855e0e7a0ccc32d00f605da09dc0c7027505fe07e80d5057a05bc3c8879b12ea1bc463382d682f30c044bf81699486249a099c13304c905062e2861d0c49049e67287f912f62a9208fc537003b1d3c3a8872b0ef60072058c39f074e16cc1508c9c814f0cd44f1400386b600941ac89eb011a28ac35e80b103da000a03ac60d189901be25282d28073106400a800b00260ecc1db8496806f0f7c3e54001806e00044b488b280030bd401b800110ce029c17f8c2f109100de46c85cb07b601bc2c188da80030bd440b80a7058e00042e1866d00de236c098807507c228f4469869b11b2160c093865f0b6200e409f84db09c2187c23b40018b86029c17a866d00de236c098807507c2000401b85b080eb27dc261803880030bd4336806f11b6029c00082eb07c216d401bc58311b1000617a866d00de236c30f8817006e029c0008179011e01d40a0813102fe104416382ff023e05a432f85af017e0be20b4c037014e104400082f50cda01bc46d813102fe205c0a08179011e01d408f840f058e19641f0858b04b60c740b482730072015c46c411f858e0c940b9811f04b505e640b814108220b1c1bb8143064a096c1f0858a82830d443f241318c3a326a053c2f506060b7c337813108f500060b782f50d2e237c0bf80a70606000423d81d914d1029e2e182f505fe205c01b869702fe05e432a840f0cda01bc46d81a7061e0c440a080a704e606640b9414182fe022c04082b9028205cc22084350c7905060a0817f039a065c01c8c51093a0f3c3ec41a785ea0bfc40b80370d2e05fc0bc86570822069c1bb814311c605d4605819705f1069e0bf8655081e00dc053827302f606664758038814f0bd4336806f11b6195401b88170332029c23281dd0c7a239c01c41998ca6023c0f4861f04a216c20bcc32d00f205e418c8143062905fe2908527007104c617a866d168a01bc0984153819a2f420a7c5cb033226fa098cab111b5041e4ab8475020e0e4c38040cf88e6033c5a987128223118462b41098b7a1202037c06f11b20f6c32d82050416220420483bb02fe0b842fd85a10cde205c0888131119e130c266828507f60f1401c81530c7a234c15a8b03158e0ba40848549029e069a098c66f00de081446c820b110210241dd811107b615f42fd816f09560f9c2de83df026223542638607109201741f887750f7e169430686350c660ad4237413187be16f41f3866f00de081446c820b110210241dd811111ae0f6c32d86530afa19c40b784ab006e205c40a88d11196121401d84cf0072331417f889b04460af42d48a6b0f921f1c43387530e5e168c0cf8a4714260d5445941118956132426584c1119e212446a85bd07be0174098406f8cde044426584c100dd044608889671802226a088c8d7081619bc42484cf11b2102c467866f090a12ac40a88cb022223741f1805d07be16f416982db0c9a193c16082c301a223bc36b87cf0eda08741f983f108ae) (ReplayFast.packedGroup 6 0x34002807f008e1f7c01e87a5029e1eb201ec00f001a001403f80330fb200f44bf87dc807b00f4136803e808f0034007800500fe0224088801700fa00f4043804d009604b435b853707ca011c3ee826d06ae0d84013841904961eec0938b9e808f003c006800500661f6408880170a6e011c02484c7060204d409b87bb03522c5a096c00d001e001403f803d05ba01343d280a304da1f7426389bf0f5902260078005001a0444259801680ff0134023800f000a003403f87dd025a1df42668a63011104b60068005001e00f415e807d07ce0f543d689030f1206f420440898ba2100203fc07f0112021c4eb8b2d007904460078005001a08fc26084c909961df43ee81110f5900fe419812d007d05ee2d0817a826304c401f42978b420a5a0a0c141007d110e664803e82ab055401f444188e200fa0c0c5a1030108d62d08234835716840d54227844e00fa0e1c1c3007d10fe51e803e8873172401f41f98b4207e221acc45007d10b6387803e88532c0401f440b9aca00fa1f1cb1f007d0f6e2d08b4c879328d401f43b58b4234421c9c5b7007d0dde2e3803e86430c8401f436d89de00fa1b0c5b9007d0d6e2d08c5686ab2cc401f4345956200fa192c9fd007d0c6e61d803e862727cc01f431196ee00fa051c0a3007d0c3e461803e86172fac01f42f594ea00fa175ca1b007d0ba6579803e85bf1e8401f42c393a200fa112c225007d0ad630f803e8563188c01f422b8b4208aa157c5b5007d0ab62d8803e853b187401f42858b421532139c583007d09962d083b484b7168431342478b7e00fa10bc5c5007d04be4dc803e825b01340258c1882230f9c01e82dd009a09b4580883680fb01f42fc883282070da434b86d281270da4096407d809a011c03e85bb012604bc41040938b76013402585bd022220da03ec089010e01fc049807d13ae085c0818821107e00cc40b897f04b600fa10bc04d0096085a03ec04d009601f441b82178b8a04462da8583106501f6049883f0066205c20880890b42189c08188210222035403e8804822309945a18832820710442e8811080fb20fc0198817007a088c2d0800d001e0014332804700921e0400b83df0aa61e8c39588330b5215f403e40938206085c1808092842f003c10b8821007a013416e80a3048e00fa132c03d057a0acc59f880a842f013402385d1025f11841ff83c51065040e0078005001a1f6409788210dfa118410b87d5099a0024081412f809a00f416e80a3007e04bc207803d001e003400287d905ba0224043854b057a0f7c6608c050c1a1b3c22686d484b700f4007824784da040a097c12f047f26fc4194217809a011c2e88402825f00f400784cb0992040c410812f04da00fa097c03d05ba013405141278a2a149c20c40b780ba08fa01ec03d101e0bf4049403d801e001400687d9006600f40078005001a1e943ec880f01260bfc419807f0112021c00781030012053c4eb4093948620ca01ec217107600f440b880f0096011c007800500920034049865d025e0bdc1b7883f048e02dc3ea809b105e1e044c38102816f205c407804900960bdc1b7883f0682085c15f816f0d06011c40d8825001e00140068cc7002e049c50885370f7620043fc87ff026a1d644bd877b02060c2435086a3096a135421480b709da12a424c84c310420f7c58f8836848f1d2410b412f85fa203a049c03d102e203c17e8c90807b003c03f8089010e04bc081800913ae20ec10b8683101e012c40d803d00920afc12d882f098209943f986a10d4610a4049875f0eaa263c1a98c65019a1ea432e850905f213541a083088127085c341800f020609943f986a10d4610a43bf825b105e01fc04480870012275c61a85bb17262f045c8882f001e040c0268825007a024c0318247104200fc1ef84b71775099640d8825007a1da45c98bc11722041212dc217101e206c412803d04b60d041a2834715f2196c13287f30ed22f0408242658d06206c412803d001e0014006818312d21e2410286e91065096e15f86831036209401e82610ebe1d843aa897b060e0d4c35085d9155504be41d8217101e012c00780050092003417f82f70682296400b825b025e1fca12dc089010e01fc023800f000a01240068aa701da1eec09a89d6825f011c0248769072204bc4c74217901e0224043807f0096003c0028049001a2aec1638d25107e0be41b180330fb104b634b86d0807f085c01f8931099604b212bc6970da21b4c12b85e1063a0c6c167824884af00441668249063d09461568ca082f70a8431340bb82f602ec0cc4217842e216c1288929126e172c59983c884a3085c128803f1262331c4b088ac842f00fc498885b11b6002410b892884a3216c06a8929007e24c410bc4c1025905b6345836f0da503be19a8c0281db13ec4f640bb81da059405d814302da03bc53e803506260e8a0b2c16500f507b61d383a105620d9a0f4c2fd06d90766348832b0d61075e0eb8cf0834f0ca40ec81db152a0d9c0d341d987420e9c15b836683930c0439b41b38b962cca04cca9500f609340b3827c807f026443b8937007e236c2a885cb166622b415e82d3040a240c44985fb05660ccc4cb8256831f0afc1854183816a063a0b9c5290bee299a04cc937007e236c0b989290b962ccc04c4173807e236c2e58b33115a0af40b98aa310b5))) (q (ReplayFast.packedGroup 6 0x137443d899d019a25844c78cad1161025e00b816f008a0004019885f061a11f40af81d704e6070c12381910d3a07044a183e1055a0abc15a82c305aa0314066849d10f60f4c1018225053e00fc1f2804b02922e7c04b8027067a25a410286e8840700cc45882270de6009a0ebc001006624ea0e1c2bb057e197c34d8026833f052c65d419182be0004019816f008a0c344a0831b07c2070c49d416188ae13fc2b1415f800200cc0b78045061a005c42f86fd121e24ec2e581c111fa20f449085bd00ba048c2fd889704161732091c05d0b7a0f7c25f81c106a6048c370881104c20a8c143863d0dc611540c885a682471d7c3b187bf0ef22fca04ac9bf182e172c2928513092628e4038407586420d1200bc017125d00661ac8202802f01d400b80950bf6091c1928019092a26fa00cc123012a01d42fd82f5040a084c00c815e8247058400b80950bf601d41238325024622a417a821100d209cc1b683e1055e10fc68b84e913aa0bbc0974161802e025403a85fb05ea0844123832500d211fc1684123812a01d400b836d05ba0f8404a80750bf60bd41088273048e0c2a03ac92f002e01ac49785cb0cce005c04a85fb120e16f41ef83a90956131c42b805d046a2ccc46b8033126a048c10284090dd20eec2be865307e202ac03a8774824725a461788c1024621ca0afc9691181048e1bc8697058e025465d83ab0da5041e193815f04ed02c6133815e802f24bc11e887302c2025449280b1118202141f5816f03ae011434b80170d3a172c0cf865b0032084c37440b182de075c46b8017012a23b441683050d060afc058812305fe22a41ec83cd04461d2c49787570bf6172c4df898f12d200ec18484ab099a036c1038107120e1e0c2de8101006d075e439809504be0acc5ef81d68163025412f821705e20acc5ef8301039202c2178c16f008a2cec1e38b450881058611e8873124a025412f88570012235c5ef81e902c108f62098925047a215c00488d716660bc211ec23d05e3259445442918d2a0daa001c2bf0d0605bc4f6898f05a61f9c4ba87551356000a11dc89f081a095a114c22b05e107861b8839f03c203aa05ac2910451025604a8401047a22a204ac401111e215c476882d041608ec209892f148612840198009054e24d4492806b120e0f8402e830f0b7a0f7c12187310e661ce43df87430e5e2fcc05a83f107e617943c7841d012a117a209c5cb125d08ee255866f0ba208ea206c361011d1006565888e8773091c139844287430a7436842d184e6197a135c15f05a209ac0a18198870b069c01342cd859a073c03f4383853a1b3a1b5c0eb070a012a055c6d10d9e18d405581a502220a4c08a838285b3013418f42cd81920e7c1b5837481930bec1d083a7056e04b2027c0eb0da500661668cae802f005c492893302de0b641c4804f003224d41dc888f019221cc06c892f164e0fa21e6c8a907b22b9a064c88f0672032450583cd0d5d0ee600b82d9077224ba1eac4cd08710f1e1748b4501450ee6492800910ae290c17f8acb11510ede13982c3025e091c5a284cd05fe10d4625830a85b3235c16c830102450b6600b885711ae249459688a9094230241d784ce85130cac38541f781b20b6200bc933076e00cc46b83b90512005c447892f12fe215c5b5868f1a3a180c6558c3710e5005e19a83c71642295435880170c1207da1dcc03311ae1a34077888f140a21cc4bf8c3710ad0ede49a8933029e24ba1d9c3690656095a1d4c9bf125d016602c8a9884971c243df8c8e817714dc12540418cca0102002c00501750596002816483db00140f641e9800a07a20d3c005034d02660028098833300140cc4209800a082205ec005017901ee002807a833f00140cf4069800a01a2058c0050161014e002805280a300140284375800a16ca18ac00506290dc600286ee86cf00145ec4361800a2a5218cc00517f505460028150862f001447942d1800a29f2155c005076508fe00283b8837b00142094183800a0eda0afc005055504d6002840c825b00145674127800a279208ac005158d04460028a1681d70014501408f800a292a044c0051605021e002854e80ff0014519407d800a1f92026c00506cd012e002808e809309cc123859a808f0cdc2948a05175a1ad2016c005065a10c421e8077028605ac53e8cff0502252c1268319062e00b4047403f800a00243ea80490fbe0edc1dc83b30826105401987a5007e1f6c683804719d230bc102820b0f5a1a1c2ce403f809200243ea803f12c1012600280090faa0edc1dc840d0826105401987a5009613b41ba80c512c20b543ed82bf0091012e00280090faa0134260801709861df402583b90eba113c1d483b300fa25ec51186a70f5a3414169407d80ba1d843898bc11022057c1528104809b001402580330f4a00243ea810f076e0ee420683b30826105424d8039018a03ac276851d002e07044c7861b116e1c4c683811501fa1f6a025c00500121f5408783b7081a0ecc20984150956126c01c80eb0a3a12d400b40499a0e22da023c005021e1a741db83b9184e0b4402387d900121f5401f837501d6164c5b28788808f27c43458b330c5227a201fc005082a03140668d2306e900f633e8182801f18841b886d4801b141c06c82d90c92193c5414005801a0014007807f007a1bf43be403d801e) (q (ReplayFast.packedGroup 6 0x249c0738aa10bf60fec1ad408382d20bdc336832305de06241a282050416223449382b301ce311c55085fb18a618d4217825b01060c921a2c16905fa259c453432385de05a417e88a70602215417b806307310bde4df892685df05a417e88a7057a2cac15e82d3040a249c2fd82f483d30bdc164822a837f0ccc0f440b7816e2b9a0c4c2ef082a0da407588bf056e062414e8927148606fc4828a4908d60c8c4464189882a03ac15b82ef0c7611ac1a28189170e19ba20ac2ef082a1a5c34a8693117e207420c8abd056629244464419882a1a4c34a881d0ca605a414e81bf124e2b04482441582d20bf44538345190a0e840df8905124e0e7c438836117de2b2c446434585de26320dfc30105fa06fa117c367161508b634a821c837f215413688a683130bbc0df81890d2a1a4c40e8203166619c43378633114e0c040318415053906fe0c486950d2610620c4cc85068a06fc10d8189111a0bbc20e41bf990a0d1436986cf045e03ac31581bf03ce063c1168870868b0d14369838301d60dbc0bc82b7047a229c42a863d0ba20e621a2c22500fe012c0f3823d068a18e431e88a7053a1b342e883a5120a0c041368854883b321412f81bf045e089403f804b047a18ec30c8419903a17e4493422f8da62f3c36780eb103a18ac0f3843d064106fe11781bf043606cc52189bf0706229c1808063082b21541ccc26d120908be345822f0bfa17b440e82ef05a2086c248867085df172c493422f8d161abc4f881dd05a2207430c8bcf0da208bc1cc8638845b005c159814510aa03344c788bf03da0bf4116418f80ce0bbc19041898c0217bc40e4025804a081c02185d9031e0c1c0c480b30f05104e34b807c873f173c59988a718f625820f6c32703da0e7c0f3804c881b018c1f0406d884601b20f8c22103e11016047866e88031b7c1d543d587aa10b21b5c69106d608145de412b866a1c2a017c02f0255048e0178122820b00bc082403d805e00f20bac02f02e90b1601782c480b700bc02d43ef805e254a021c02f008507be01781ee87d700bc24443e5805e2aaa1ecc02f0e450f360178bf8843f00bc10f43c1805e0f021e3c02f17450f0e01789c4876b00bc37d43ab805e1b8a1d4c02f140d0dc60178a8e83e707cc11540b7939602da1b5c68f0d1a2cdc1b583710d1e1a34329859d0b321ad42e7843714e50dc632986a914bd0b9604682e501fa211a1b6c871130a21021b5c68d0d1e345c2e5868f0d1a194c2cb859b0c061814166c0151a31032616680c8800b00145f7807300990bee42180091101095e11a81e7002d0856118863c8397085412b4181876a060205bc5bd016d015e2078056830f199c0e5414f8cca061a04ac14f012908ee1b4823a859b0bec1664059897e01621a7c66713cd0d1617e8b0a867b154429643258aa211ba00bc579002d0c862bb8016863715d400b43058ae6005a178c57b002d078e0f1801683cf079c00b41cd839a005a0e8c1d1002d074e0e9801685df144400b42d18a1e005a15ac50d002d0a7e2b7801683cb079400b428d8ad6005a13bc569002d099e2b68016848f15c400b423d88da005a11ac469002d08c62338016845f159c00b42258a8e005a10dc543002d080e231801683bf146400b41dd8a3e005a0e1c51d002d06460ee801682bf148c00b415d8a36005a0a2c4cb002d023e260801680cf077c00b4047811e227c1b04045887a308a017c02f042e00bc022885100ce2344004891100662484023830302920c82033c04705fa011442880671202017445182bd11ca10144118449088e11140b784b701fa12a43d387a30de21d4c383811705ca0fbc06a80c701a2086c37283c280cf228c017831b12220114596885080c7132400b4045808a011e01783e2808b0c04468803312420bfc1e3802f808a00bc0b78917137e112422384450956131c2658911002e13ec239828c808b21440228017008e234400481c11222018c37e890080c711242238445097e16f402e85a6808f011400b88510896111c222816f008e240425f85bd00ba0fcc3ba87090f7e057c2d5864b044606444514047805e2144022801702de174403180471221018e42884b510a219d417e88a304461124225844701fa051425440478892111c0b784bb09f6035452d404590a205bc1328063120212dc022402f82ba019c480802f008e12bc488415d80ce240401784b3002d019e01784ab141900be48e802f122211242258447088a05bc1a787a30e0e1cac03389010b7a0fcc2d5815f045e353a033c16f08920d3c3d1872b0f3e255c239806711a205744288be109da07644c388ba82bb112c22389db099a16ec60485ab0446228a033c00910a213345318916808b1124223844500ba16f41f987750e121efc022402f805e005c023c067122d00be01787b10e121efc224844b088e05bc251864f0c960b4c0af82310b5901160af864b094500be48e8449088a15643d584ed008a0afc013802f03b221b40dd88d0808b112422285590f5605744368047008905760ae82d4808b15440228593120622220c8c449088e302425584a282bf111c22585a4812f26fc4484045800200cc0b7804502be29b404b830d087e052618d83e0812f0004019815f02de01141868097127601c4123827300ad025e000815f006605bc022885f061a075c13980970a2a) (ReplayFast.packedGroup 6 0x169212dc2a3054e093631e82338bf601820edc5bd07be1ec43de87b30f6a1efc3b4897b0ef20e5435382a30bca18d45f9860d046616aa0b3c11d10a905964cb8060820f2c9c08383b31091051e4b28844820f0e24338836b038e0c0a03dc52513e100b6042802d03b60d8403d8165049a051c0b3810700d2213424e865504b500861f9802107d90a7e159832707450a6616982c2842308440304293830a2102027c6950436013a13ec3e1028109660048858837b0d5c01340f581aa067407a8be8826b04d40de833c825f04bc17f83d484af19a44ba87bf0b5616a43068ba50c8100a633383df0e121efc01483d0845b0dbc04581a303d307a45df42218daa08b436841f183821a0c4d786a30a621fcc3698769068209820d6c2a5044209f45c841198812018202cc0590efe1da45e040b58afe07c202dc05d0cce0f7c2de81c1001202d42c085a50f921f1c39d872f0f72016c1f88161035902d633383cd016a08843b740f78cce04643888709193229c205ac0f70dbe016e07d83ab054a016a024c30f053a0ee41fb83f90c7602d40244253856601820e7c081039e068c099424b8bde0bba11ac35100c10736310863b05261b42027c257009d06be0478672834b0f7c1a784a908f203ec1e141938c3206945e74191839a064200cc6890031053e36786d106e6087207cc1af06be03e203cc0e706360bc4112807881f303e40a7853b0325069636881a5043907e607e831c80cf019c1d34155878e087a0a4c42708420fd2091c2c91a19028e00780e70641025e1bc81f880c3028c44a809700c21dcc091410f8976043a091c88d00c2052407e887d024606cc448412380c2052407e887d01f603cc37e88870146225404b888310122204019889701d222442e581230bca17e42f588bd02aa26dc15282a90209055603080a3112a192434182d5004e033414b814b10c1052603086fd110e0174051889502de025c25a88831122052444080330382225c08c80e90e221c4c1ef85bd0e121efc4bd842b094e191c16241498b961bf41f08887012e01841c48b3316f609b407482c3112e089c1ab887e821f05fc5f2410984460c72051c06101462204019810f05f6223404a889081d30f8c10b814900e9038e07180e90269028e4488061036621f40518861012e043c066810900d60e7c25d84fd02fe2f6a084c87d0b960184066836b012e220c4438c550e221c5c4ba86ed0e0e0424161815506d62dac20584930621042625f805d057a05bc2de822315ce29145b78109050e0814103820d06e2328c58e8ad881470dac19b86af0d62145c2f882f2812f028c1c480611122172c0d98b7b046a221c0318096846b0f9c13682c3011e10b2104c2fd03ff2c2c1b386708147018408782fb111a023c04b40618412223411a80a300c212ac25c866f0ba2221a051c259112e028c34e84ed03fd0186129887d049622040518209111a09645048897046a1a74239896510c20a6403081ff93e22fd4448406192ca19fc43f88610a56145c45e81ff12d20e3444882050e961e4c030429994162c143578517117a177469c86cf034a05aa125c2091086028c12c889704a621f411a88910392221c18083b704960cdc5058b051376145c69e424b8ce612ac33885bb111a218427e83df0446220c4048055077e0ef412587910959096642180331102350c448425384b2210a11ac843028a094c42181450469028e42180a310fa096617f8d7e8147210c12c84cd110e2254104888d028a13ec5a284ab1106202416e80a304460f7c2de889100aa0efc1de824b0ebe1e44521830100020bdc0ce8281998a259a125c66b0e121efc1258ab70b5203fc1d440558b7a0f7c111866b08e6121c3c887970e121efc1258707156e16a407f83ed07e216042bf845700aa0fba051c8430146225c019888104d70c041f14259908608d4129ccb110f908d64df862e8413210c10485cb11210826263866e83ff1aac346841707260ac417586cf034a09640ff801105be05ac0ae848283c70dbc4f4822d0da9074607383a48333163c09f4195853e0e9205dc4b50175060e30683ca82ef2f54076416b89b208720a1c1e303a2012a06fc47f030502c612f833a80f308d402540738d2e0cb406f8c0d02220dec1be81d50c2501c61958855098a31242f68298806b07941d2402d82d601ea015c0850056104420b845d0f4a01dc19385ef041100ae193802d04d602c40b2802b00e21a6c0a5819900e601dc18b82d88057021403c8177028e050c3d2803519fe00ac140824d086602b402540b1805a0c9c2eb807b032a0d840b3814b049a0c54038402d805a17ec49d402d864e00b4381804d0566094a016c02d00f60c9c10280b1009a0d8c03988b102e20314546402d829600b403840b1864e02c404c83a2805b02140a3802d0f4909e6293851500e1094e0428a4f050209e403b82530f4a127c038431d82de2a6a0e2c31d14121ab43578529066e237c186847b03890c762f6831d182e24ea18ec5171ae908c61188a9685ef303c37083ab054a0d2c1c742158ba20852177c619179e08940b441918322012a169c40d00c610a213ec9710211096e026831c83cf045436841d3868e2c220cdc19b04f906262e5899682d3022431c40e783a6079c025408382d20bf445382ef057a062417b866d01060b4c102820b111a)))) (q (q (ReplayFast.packedGroup 6 0x2ca2023c01500da0a7400582fd1142088c180884f0126321435b808b0ea21c640a9800f062226fc0238361170e009c04a890d012229241684093801601b414e860d190a039c10488a1137a088c0078a43137e172c18084ab011e213c15e8083011603f406a874f196e2dbc0bf872b040a08e44a3899a81170c040fc884e80db024c368837300fe009c03685cb0c6a2924119406d81661b4200aca43001d004e2af8858801b028c365828d0749002e1f3808b0602042c00789bf0b9609f4005840f0bf218f421782030b3e08145c3896701a5002e085800f0b9602dc30c800d0ca61a54556813d0016004c15582330b2d003605b86190216003c2e5800d03ea002c00980150cb60aac2cb859b059a08ca006c6210c320f9c04582fd0216003c13e85cb06020e24148800d0c7a02a411e80a102c61b4c57e89f103120acc0138969040a0b84036416385fa09f418083970e16058a006c3e701160bf4085800f04fa26fc18083890bca17dc119862b0416062436984ab061e0244047818f01060034188418984160f9c35b821b061e259c02440b787ce022c17e810b001e09f42e589bf060218ec31a85f70bd608cc10580b704ee04f4368816381220c3a09ec6530d2a2ab40058013059a0aac2cd40b78daa1b3c1a086951a7e02dc5ac410b81160bf4129839b047601be105806e81d718b4338408b9486003c129867106ce2b2c455400f82c6022c00789390d16029c105810b115603ac546410b8d16321418982fd166604f40e8400f801e042c60488aa8217022c007810b10b21bf460482e90abe2422007c08b10b20e2435b800f0dfa023c074890904da0122007c19b07121adc02488ab05fa08240c4828d001d066e045810b8216020a0c4c08b0106058c1c486b703a2042c024416381160dbc4558369004e03ac4c7408b811602ce1b781411155022e18080b3006a022c310822082832b2c4b0825301d625fc180808303c22594116887481d70b9c42c80e904da1bf448440b3860206ea048c6b70712012415e82dd06820da40758027012205043418ae704461d2c3ab8acb12c201bc1838309016608140b1818911e220c4484801d198a0f7c2de8539180a0a2c1d5418981d6290c1cb818882c703ac37e81c90ba211ac12682e6828305041e483e082172cb442c4103882e040a008c01118fa01b612e827a80930004024806d05fa24ec0f1810b0c422ccc1ba822e82172e0c1b782fd07c2078c0a0862102c6066c08581fe83370dbc0f4416380220b2c114414f8eb6020a036c8ab0093000452189bf0366172c18084ab11622114024806d01061bf445089f50b7a0f7c06984170d2a32141488081056e053c0b182330c7a115405480a107e60acc3bf819b0de2315464b4163841630bc0d5804700dd053e0008635044208cc1cb820b185e00c2069c0d302071a4c0c940d383661bf445083df0b7a290c18088450b9605bc68b8b590bf2015c2cf857d0ca608140a789690c1a009c2d280470f920c443788c548093172c0d9814100920f82036c1b314860c0442280d500da040c25282d480db06cc5218301108a035427d880d113a12ac2988bdb0f361e5437887290f6a263c59e8027008e218c0da81b716ca058c069855b0dee01b20f1c36f0aae078a18bc015062d0c8e4b587911771096612c8926863b217405a8840862f004c005803e862b1a544ce430f915e0c3c42e431190d606ac420403f807e1f720afc5bd02bd0c3e136890c84b3096446c42fb80c633d2077c68d01dd04ae07e8b1280c304ac030416d82da0182016c02d00c10a7e14f8060805700ac030416982d20182039c07300c1092e125806083db07b4030419b833601820dfc1bf00c106260c4806084bf104c0304005800a018211dc25f047509a61348060833f067c03042cd84be0b32077c0ef00c1094612880608133026403042e185c20182179c25f0691029e0538060836306c403041cb84be072a177cb2700c10146028806085d71ba403042e393c6018216fc5a300c10216042806085b333ec03042d3988e0182168cbef00c10b263818060858b097c5b942b98bb60182159cadf00c10226044806085632bdc03042a99566018203ec07d00c1093e127806080ef01dc03042a58672018214dc25f057109ee13d8060852717bc03042718c020182109c21300c1099e1388060845b0ccc03041dd865a018209cc25f067d04de3478cd4817304dc05c813883770dd41d241078376018408381db959621120ddc69110a61a340b6c609066a0acc14d85da81c30cdc0704107820e21240d98858827b1a2c0b689e9045a05ac171410790b200cc504885f07121c2c2e585f7012a305c05588550c3204f4083884706760ce4149415f895e0f7c5fb8a7b180905760ed885f006621240ae85db00c2057c19b832b1082211c273839d03760bc4101885910a62daa0ddc08f04cd057e0ae86b50bfa214c358415d837617b40ae815f1082077442981db10be00cc42484c5014e211c030826798f6082c51741db83b60a940dd8a3f04ce19ba152c68b16d621620edc5cb10b106ee16881dd1a7d059e56b806082c3282c667813c816b212428181bb0066217c401884b02ce26fc37e85cb0956213c1f0830f07b60f7c2de81db02c2158c4af8ca908aa096c1ca87610ec625ec35385e50c6618343e185ab016a) (q (ReplayFast.packedGroup 6 0x341c18a847f043a09240d18296809f0de434b81dd009d00be017890d097e01e2017c27f16ca1d8406880c712f6240c17982c1144620c447884ff0dbe00ba00fc00d0016000403e81c10d2e01ec1bc86d30a62326c30681310012003c4df85cb095605bc03a82a70416025413f8b65003e1d7c3b087630ece031c384897b0e2a1ee448188131732157420f864f058213c41f783ad09450256486805d0b7a0f7c121873b030d01d61bc81310d2e013c25581c10da614c464d8621058e08cc0ee8241024608ac69280f3017e068c134816b16ba18f424e8455077601d4486805d0b7a0f7c1974075838215843d887b30e1201d40c0407d8d2e01ec1bc86d30a62326c30681310012003c006800b109e21644df84ab063a013c03c81dc80f703a40058045801e0c0c521806c80131adc049809510b2002c000807d004e002404986b7012a003c03d847d082e06c434580e9041601141bc82c71a0e0054369407b80160004049809700f617f418b40978d16064c00640098d160cc42e9800902c1024e0058259001e024c006407d801e0034005807d04b2024e5c389be80fb002c000800d020601f403dc6b714f201ec18b407d94922c72036c013121101166178310801f002c0008c39001a003c230846b0ba2040c18b8695008a04545f8404595e21b4436983170c421524025400f808a011c00785d10dfa002c00086970222014c57886d30a9201b418b807d0c7a17e412c407d801e1a5c00585d1039a0a6c022406d8d2e003c08883a104ca17440e680450dfa002c266829b137e100c06b83fc808b30e4005804504661bf412c4045875e174431e80890dfa0114007800d001630e40be82a3000201b418181150126200c4258855012e009c34b82c704d201f4369814d0491025e076898f0fe6032c3b4817512d1024e0048811105223a43af87610eaa25ec03a887104be009c048c683057e25344c7896913da13fc278802480eb033440c4045801e174437e800b00021a2c3388a3f0cde133403a8b1d05c618f44f882670606045457e8317008a096203ac00f0ba21a2c0e6866f099a002c37e8075053618f203ac00b0bee0962007c6fd00162834266800f04b101b642e80091255003e007800d141a040c26680810ba21bf40058001148601b41bb863d04ca02241ff83c5062e1a54005830300ea1abc0e389f10a2e02c2036c00f141a002c000800d0206133425585d10dfa17942fc82330bee0c5c34a816f00da217442a809109f60eec35383ff0fce0f741328709185214c41c1406d8dfa002c0008a43099a17440068009060624ac12d806d191626da048c85d10aa13ec2398799090d003e506800b0002003408184cd0ba21bf4052863d001e290c2fc82330bee0c5c1818075808e01b634a82c706f2072c369813909ca1384100400f899a1bf40058258801b018c005800d001e0c0c03a806d06f204541bf8027047a0afc04889bf04b221640498aa310e9024e0e1819105e10246006800b001e0c0c03a806d022a08f41bc8027070219b40478a490112093412c40878b7a30f203ac00d042e0ba4206807480db2bc4007800b000201b434b8695004e0c5c15f8087137e09640ef8c331571021e0058001001e2bc434a83170406195c329800d060619b404782590bf2165c31e85990c6610dc14a81f30d8e0c8417c8197010d01b6578800f001a002c00086d10da6183431085310436089418b804b00da12ac336808f046a01e44278009120901e62de816f07be240c326864f192501b6101800f001626fc42c82591212017425b81df0b7a0f7c0c382f10de206a40c8811b019a21d2027c2c7063e02fc04b4015841e0a12007c00f15e2051417480150b7a26fc00682ff02de22ac111804f0da21b4c30686210a62086c1ef85ab028634ec3e382030ef60bc41e881df124d013e00682ff028a26fc45582bd001e2bc417480150b7a002c00086970d2a009c69d834312d2080c1ef820b180a09c430686d5044a05a2007c015028a0ba44df800d05fe003c34986950d961b2469d8203009e0c140938aee801f0d040a282e9002a26fc00682ff00f201b45e782250c3216f40b788ab07be0af41118ae70e9e1cac2d4857d1206092c149823d001e178a03cc34104361b3c31081430636005c15a823d02221294455815f124d01b60a289bf00da080c69d406d802a051417489bf001a0bfc0058001009e06a40a1812705420dec31c802715d609c43f188aa809f0d0417880170a6234ec4558bf703be12bc4934015828a26fc484400f849e012a006c673035e290c005814504b1002e007868b00160e2435b804f001a01245c28014801b003c34a869300160e24031827511422de410182fd06de30241b381950019018e0318a0c809f003c34a86930ca6002c027827500da213c59680830282172c02b406d80160c04393404f801e072437e80830d2a1a4c3298b2d1a7e2b040a040158d6e0124457400f801e094c00a839b0476011e1058bbc802b01b4075800f80f2011c642804f0dfa020c2e881c9012600541cb8091001e277c596885c81271bf40418b8307121adc02488af014e024c105823b006212940fb4079875e011a027c5d100c601e4027823081270cdc1958863011706140134015808e1bf404181c9190a005415e8b2d01160e74535884112060b42045c3a306c2) (ReplayFast.packedGroup 6 0x19da007c26b0017002c0048179000200cc45889811259002e00780091276002c1ef80330a6e0004279887511560cdc064400f9212003600481c90e6e000417f80331161002e122893a8013005400e801b004e002452182ff094a26fc2558011090a04bc0b7800f001a11cc00588a1101a22bc60883df09f6263c21581770fae00ec06d801e801700740058001001a003c0088009090a04bc52182ff0036009c03784a506862b9c4b4874b040a25ec17580ed0ca6057c486401d8022002452182ff0036009c037868b05be00740c28862803b00340088009148626fc00d8027001600040078485025e0bfc255806f0d160b7c5b584ed02de0e344b4874b0ea208144ab877b023225945dc8d6707760154435401b801a00240818a4305fe0044242812f001e1a5c00d88a1003a082c01288af03fa257443140258b7a13ec481864d144600a43f3401d8012290c17f801b0d2e172c008800d05de0084457811d10c601cc0ee801d0fb6196c10981650179006e34b800900221214097800f057a2b2c010801b00e600944b2815f10d500961678007004200244df8a4302520494006800b00020d0466080250cb2030c0a681510439009611986970b960044242800f0cbe165c09f80c1085e09a431e402184220b8200dc00b0b961a5c000800d001e002400889bf090a04bc56582330156040c255801d0afa196c11f82d903ea183415e869702de006c04383df02be1f1c660877b0849006e34b801b0d9a25940cf886a803b172c11982eb00d2165a00ac015001e24240088009003a0aec15e88ab05fe04c41318283193616f40798219030500760068011002a002400e8939120606c200ec697090a29ac481887500e6077404287ad01ca01dc00e899f0552014a00ec6970d3a240c0ee8085026a01dc4cf80530112075402f8171015a052c232833c802b009c4c78015127200440068103004e036443a83d71a7604dc52482a4802b0044004801508e62d140058001004e0afc006800f121212e4478883102de1a0c27d80ed003a1f5c51381770fce1fc445580db01960ef438487b9088214cc1d4401f877a0ea200ac015004d007627d80ed0fda1e540ce87f30ed21f9c3aa8683057e0d0c4b38961071e0e4406d81ee802b002c000801100120034658866f05d222ac4b4838d058a1d2c4bd896501da21d449c82a50cc50046004800f001a002c0008011098e26044df866f05d216ec0b788ab121220c415e801f004e0d0c1c6874f0e561c1c3a5875704461adc25983df006e007450985ab0b52040400a401f8022002426382e90cde26fc4c088ab04460af4007890902de16ec0068697003e291c00ec74f0e560f7c00e8a7b0b55007e0088009098e0ba433789bf130222ac11182bd11e220c400789090b760034005800106960d3425983df006e095c07f877514260a041d54011924e004401382bf001600040b78829001e2414004800d0d6e290c4df812f05fe12ac2de88a706860e3411183df0f9630145fb874b0e9e040430685310eae1c1c39586cf142616a400ac67b0afe0c1c145828e8023002c000800f120a00240068697124e290c4df812f05fe12ac2de88a7057a088c1ef87cb01fe088c12b875f11d220a44b38cc505ed002604980e90016011400a802700160024242800d057e0044401884b10ba240c4b4898f040a0834103885902320b8405a83d3055602bc06e4011802a009c15f8903001600040748015004e0024007800d002226fc2e582330956040c00f890d00ba008463a87110e2e1efc3838bf2804300344df81030b9608cc1208251090a0314066887919e6127468b83d30d2a027c18c865f02460224025859104ba18f4050827a803f070415f816f090a1a0c00f875512d600843b0897b131e27b44a684ff004900860e081d3178220445c8839104b6013c1a084550f6a158429886d319ba1a5402b8316803f0704388875f0eea1f9c5cc89690276074c5e08811172227b41da817504b608dc27f876b075a238422a80208023003400580010382005401382bf001e03a4004801f0a6200bc3108939121212fc16a80c700221c443af8b9912d2074c47881748023070448484bf057e017416a80c701a2033406285bd0d0614c45e7816f0eaa25ac0218341068e1b4c32a8695062e106c13880110ec225ec35089ed004b13c40124011921212fc0d681c117822044151804f0fda27b4276849d08760f3c00882ab106207ac200404f8e2a2e640824025819a0afc3b1871512d22e640124043897e1a0c0e08261031a0c243b184d703161de40a483d8805f2f3c36786d50d2a04540b38316803f0024006800b00020054074800f003e00bc49c40398e120692017c60d001a002c000800f002a009c08181c1057e1a0c48484bf135e0b5427684ff09e20314017803906821b5436882210cae195434a81a313f6127418b866d085e09c431940398d06070415f816f04c206343af85d512d6010c4b4402f93c200e4434816703cd007e0e08027057e24e43418909097e01742de801f135e0b5432a84ed018a034424e83bb106223c41ef805900b60cba00fc2bf097e06b40f882d509fe13c406885bd00ba12fc0e0816f07be179c02c80f701f6016c2038bb6802b0024007800d0016000434b807b06f2326c09882c715e21b4c306853100fa007c017804f002a))) (q (q (ReplayFast.packedGroup 6 0x24001800100660034003885f038223f441e800b04c20e541a0828704fe2f041818005004e2e4c08240058012000c0eb8021000e00041868033058e0ac402881dd0f9a001413c82131a2e038c06f849c800b0ac40ee87cd062d000e004800f1276001c0078859000a0044116800b001a0bf4001800f115601041ab8341004e00b414f401180160bf40028157002a240a007c00b05fa00140ab80150712003c0188903192d003e001800b000e01ac1f0800502e6172c17e8157002a05bc0068009001e217c427885d0cfa0044111811f05ca004c4b3400f8006002c03583e1000a172c17e8157002a0024007801b04e60c2c48180208027082c1198028802309cc008801706a9003e001800b000e01ac1f0800502e6172c0b782fd001a14dc007830f04e6004418582af055a10d401381fb0c1a1a241ac801910021b12007c0fd0006002c03583e10b9600140b782fd001a19f41ab8027002209b408488e1103e1d2c3a6897b0ff600f41198024800b000c00582fd001a001c004800500d60f84007884110c621ec18882c3044e06f2007c0050016001c17e800d0012003c42288b1017630dc03088ae801f00140068013001e00140098003001601ac1f085cb05fa09cc1858c370041004e001800b000e01ac1f085cb090a0bf4006800910be004c13989670616082c0104013909e12cc29b884b10060af40b785bd044600dc08f802301fe056c172835d00e20c3c33e8b1704de06e41f54005800621d437e8004801f03f40a989c702110016001800700160bf40068009000a211445880bb186e22bc15c80ef04a90016003800d0012216449d8909019a02ec25a805d186e04ac00789388007004c00288750026001400388410006003404182890ee621e2002c00700160bf40418013003a007c06a8003000a2a34014c329040a082c1648253009a02641d140058106003400f84bb00160354001800705fa004c00e80150bca0014239817f13ba2f8416b83bb09da081410581d9023224e2002c083001a007c25d800b01aa000c004800705fa004c00e801502de13ec565802b000a00a433e805d150e0c8c58680f51062081c106874b0e261b6c59e81548053003404184fb003e12ec00580d50006002400382fd0026007400a816f0056001433e8a8706461a7c5868207041a1f9c3f987ed0e961c4c41880f90f2a2cf410f835d078100961298329013218d456a829e800b094c0018329000e00242e58233013218f431a829f000a01341b2843108d6066200fc00d0012001c42f802910ba026c04140038012001c006800b05fa020c009801d002a009c00f802510be200c425802910ba13ec48180028053001c08380e0804b001c00582fd0106004c596801c803f001c00582fd002600541b6401d8712211401888630652142a00ac389057a129456680308027002c00682fd0106004c0038147002a1dcc457401581060034003800b05fa033c0a340138106022c0038c7b16ca06c2008c2270585003e0d88026801b018c00985cb080a0044005800f05fa004c2e5801504a608cc31a863d001a002404182d301aa16144df817b048e0a7c1f4401786b2009a009c009001a0044005800f05fa004c041816f01aa24ec23984b107c222ac48482bd04da03f40bf805d16de085c5ed8117043213b437882af057215f449c867d0e09004e48480070016003c17e8013002d003e00480010066003c49d401b916209b448740118022003410580170012001c186814f0001005e04782e8802300440058009002e0bf40eb40178022001c00b85d100d9005e003800b060600345b684050105005620282988023003c0088000801f001c004800f06190046105800d029e003e2e58404801b001c0068855011e0272006c00710b20024003885f006600040068253090a002c17e8845057a057442e8d330cfa172c14c8233042a18d442782d30c1a11cc1ef85bd0afa2e24328400d800e002c004885f0066000417e81da8017002c00384e680170f8c00b80150b7a01740058001036623c4418801b0cc20034007853701e21844307801110ea069c02381be80230f7c25f81b518c200442d34015802e001c52180128023115c22d80390f61003e0058001002a290c5b6800f002229ac43a401b8012290c49d4017801a002c000800700121c9c67a82fb0986020c00b885f021e012200bc7270016000467a84c301060bec04d800c802b06bc041401180160004129822d00cd003e005800104a607b41d8400d8226290c0058001001e21d40038859001a30dc58e400d800e21640078875098a0034346868f1a7630dc0b6400f866e04dc1c586af19560482006cc37014d002e00483891486075a003c00900160564003400b9a86001e61c800f12fe002c007830107c6001c00480831276242411183df023e002449d853709e602341c28874800f00240eb814500160b74004830103ca19dc10b8011006a0e9c4bf8007047a0e1c00b82f1034e0cac26c894f0a5e05ec57740078602051433b8011006a079400a800b05ba04cc086800700ca02e2005c00b028a003400783010cee004401a801b00160514006800f0602079433b8011006a0054004823d002e32cc178401b825a22aa00ac081034204ca008c1e500fe18c40e78016801f00240eb400b8012002c10b800f000200cc45882ff08f6) (ReplayFast.packedGroup 2 0x2400180010066001443d8007186e217a002c00f0ec225ec0048003000200cc0e28941001a001c42f88fd107a0d4c0028903102619241f24005801600340018001001200cc41e88fd02ae07144a0800f0ebe1d543b0897b0122009c003830303ae0c340108051000a081410982ed05b600fc06288cc801f)) (q (ReplayFast.packedGroup 1 0x4019800510f60034003885f0016003c48784bf18aa01746178717040a1c1c0eb823302320bd41dd85bd0db1003e00380030012000437e830c8017) (ReplayFast.packedGroup 0 0x90006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724043 : (runProg 6 (evenMask 217) (s1724043,get4 s1724043 0) p1724043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h20 h26 h28 h30 h43 h50 h56 h58 h64 h84 h90 h107 h120 h122 h123 h124 h128 h154
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := negOk (f:=f) (i:=154) (fun eq => h154 ((endpointIff z 25 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724043 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z856 65),Z1868,(R u120 Z2795 120)⟩,⟨⟨(R u71 Z320 71),Z4002,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1128,(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨⟨(R u43 Z512 43),Z4103,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u124 Z1439 124),Z2344,Z3388⟩,⟨(R u7 Z710 7),Z1598,(R u57 Z2503 57),Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3916,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u20 Z924 20),(R u37 Z1908 37),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z364 71),Z4038,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),(R u43 Z2190 43),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z579,Z4130,Z579,Z579⟩,Z1497,Z2370,Z3446⟩,⟨(R u71 Z748 71),(R Z1655 u128 128),Z2594,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3939,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u20 Z995 20) u28 28),(R u101 Z1941 101),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z431 65),Z4058,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 (R u26 Z1244 26) 57),(R u124 Z2261 124),(R Z3235 u64 64)⟩,⟨⟨Z626,Z4167,Z626,Z626⟩,Z1553,Z2406,Z3524⟩,⟨Z777,(R Z1735 u50 50),(R u124 Z2675 124),Z3786⟩⟩,⟨⟨⟨Z182,Z3961,Z182,Z182⟩,Z1092,(R u120 Z2049 120),(R u57 Z3010 57)⟩,⟨⟨Z470,Z4079,Z470,Z470⟩,(R Z1363 u28 28),(R u101 Z2313 101),Z3324⟩,⟨(R Z676 u30 30),Z1579,(R Z2460 u64 64),Z3615⟩,⟨Z801,(R Z1813 u107 107),(R u101 Z2742 101),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3901,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z869 26),(R u37 Z1885 37),Z2799⟩,⟨⟨(R u71 Z328 71),Z4006,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1139 7),(R Z2140 u58 58),(R u57 Z3118 57)⟩,⟨⟨Z531,(R Z4108 u50 50),Z531,Z531⟩,(R Z1470 u30 30),Z2351,Z3412⟩,⟨(R u7 Z719 7),Z1606,(R u121 Z2525 121),Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3921,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z964 u84 84),(R u37 Z1913 37),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z369 71),Z4043,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u20 Z1199 20),(R u43 Z2195 43),Z3193⟩,⟨⟨Z588,Z4135,Z588,Z588⟩,Z1529,Z2374,Z3458⟩,⟨Z758,Z1659,Z2618,Z3745⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3945,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),(R u57 Z2925 57)⟩,⟨⟨(R u26 Z446 26),Z4064,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u121 Z1276 121),(R u124 Z2266 124),Z3252⟩,⟨Z632,Z1557,Z2424,Z3572⟩,⟨Z785,Z1753,(R u124 Z2681 124),Z3792⟩⟩,⟨⟨⟨Z262,Z3967,Z262,Z262⟩,Z1104,Z2055,(R u57 Z3014 57)⟩,⟨⟨Z484,Z4085,Z484,Z484⟩,Z1369,(R u101 Z2322 101),Z3331⟩,⟨Z681,Z1583,Z2466,Z3619⟩,⟨Z809,Z1819,(R (R Z2776 u50 50) u56 56),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3907,(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,(R u101 Z1892 101),Z2824⟩,⟨⟨Z334,(R Z4011 u50 50),Z334,Z334⟩,(R u71 Z1161 71),Z2148,(R u121 Z3138 121)⟩,⟨⟨Z547,Z4114,Z547,Z547⟩,Z1483,Z2359,Z3432⟩,⟨(R u7 Z725 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2577,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3927 u50 50),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z974 20),(R u101 Z1933 101),(R u120 Z2904 120)⟩,⟨⟨(R u1 Z389 1),Z4049,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,(R u43 Z2227 43),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z594,Z4148,Z594,Z594⟩,Z1536,Z2382,Z3508⟩,⟨Z768,(R u37 (R u1 Z1678 1) 37),(R Z2641 u123 123),Z3758⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3949,(R u20 Z155 20),(R u20 Z155 20)⟩,Z1054,(R u101 (R u71 Z1999 71) 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u26 Z454 26),Z4068,(R u26 Z454 26),(R u26 Z454 26)⟩,(R Z1282 u90 90),Z2276,(R (R Z3259 u123 123) u128 128)⟩,⟨Z644,Z1562,Z2435,Z3578⟩,⟨Z791,Z1757,(R u124 (R u120 Z2690 120) 124),Z3823⟩⟩,⟨⟨⟨Z285,Z3971,Z285,Z285⟩,Z1113,Z2064,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R Z492 u90 90),(R Z4091 u50 50),(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1389 u123 123),Z2332,Z3339⟩,⟨Z699,Z1588,Z2479,Z3635⟩,⟨Z833,Z1842,Z2784,Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,Z3912,Z35,Z35⟩,Z917,(R u101 (R Z1904 u69 69) 101),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z342 7),Z4034,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1169 71),(R Z2166 u122 122),(R u121 Z3149 121)⟩,⟨⟨(R Z571 u28 28),(R Z4121 u50 50),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1493,Z2366,Z3437⟩,⟨(R u71 Z739 71),Z1634,(R Z2589 u122 122),Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3935,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z986 20),(R u101 Z1937 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u65 Z415 65),Z4053,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1229 u84 84),Z2234,Z3231⟩,⟨⟨Z598,(R Z4156 u50 50),Z598,Z598⟩,Z1546,(R u43 Z2389 43),Z3514⟩,⟨Z773,(R u101 (R u65 Z1704 65) 101),(R Z2646 u123 123),Z3762⟩⟩,⟨⟨⟨Z159,(R Z3954 u50 50),Z159,Z159⟩,(R Z1070 u69 69),Z2024,(R u121 Z2942 121)⟩,⟨⟨(R u26 Z459 26),(R Z4073 u50 50),(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u101 Z2304 101),Z3318⟩,⟨Z653,Z1566,(R Z2456 u64 64),Z3596⟩,⟨Z797,Z1762,(R u37 Z2710 37),Z3835⟩⟩,⟨⟨⟨Z293,Z3978,Z293,Z293⟩,Z1124,(R u57 (R u43 Z2076 43) 57),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨Z499,Z4099,Z499,Z499⟩,(R Z1393 u123 123),Z2340,Z3382⟩,⟨Z703,Z1592,(R Z2486 u128 128),Z3654⟩,⟨(R u65 Z849 65),Z1849,(R u120 Z2791 120),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z859,Z1869,Z2796⟩,⟨⟨(R u71 Z321 71),Z4003,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1132 7),(R Z2112 u107 107),(R u57 Z3112 57)⟩,⟨⟨Z514,Z4104,Z514,Z514⟩,(R (R Z1441 u84 84) u90 90),Z2345,Z3390⟩,⟨(R u7 Z713 7),Z1600,(R u121 Z2516 121),Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3917,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u20 Z926 20),(R u37 Z1909 37),Z2843⟩,⟨⟨(R u71 Z365 71),Z4039,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,(R u43 Z2191 43),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z581,Z4131,Z581,Z581⟩,Z1498,Z2371,Z3449⟩,⟨(R u71 Z749 71),(R Z1656 u128 128),Z2614,Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3941,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u20 Z996 20) u28 28),Z1957,(R u57 Z2922 57)⟩,⟨⟨Z436,(R Z4059 u50 50),Z436,Z436⟩,(R u57 (R u26 Z1245 26) 57),(R u124 Z2263 124),(R Z3236 u64 64)⟩,⟨Z628,Z1554,Z2411,Z3528⟩,⟨Z778,(R Z1737 u50 50),Z2676,Z3787⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3963,(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1097 u30 30),(R u120 Z2051 120),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z473,Z4080,Z473,Z473⟩,(R Z1364 u28 28),(R u101 Z2316 101),Z3325⟩,⟨(R Z678 u30 30),Z1580,(R Z2461 u64 64),Z3616⟩,⟨Z802,Z1814,Z2748,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 (R u20 Z875 20) 26),(R u37 (R Z1888 u5 5) 37),Z2804⟩,⟨⟨(R u71 Z330 71),Z4007,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1145 7),(R Z2141 u58 58),(R u121 Z3132 121)⟩,⟨⟨(R Z541 u107 107),Z4109,(R Z541 u107 107),(R Z541 u107 107)⟩,(R Z1472 u30 30),Z2353,Z3424⟩,⟨(R u7 Z720 7),Z1614,(R u121 Z2529 121),Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3922,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z966 u84 84),(R u37 Z1914 37),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z370 71),(R Z4044 u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1210,Z2223,Z3204⟩,⟨⟨Z589,Z4138,Z589,Z589⟩,Z1530,Z2375,Z3467⟩,⟨Z761,(R u37 (R u1 Z1666 1) 37),Z2619,Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3946,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57)⟩,⟨⟨(R u26 Z450 26),Z4065,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u121 Z1277 121),(R u124 Z2268 124),Z3253⟩,⟨Z635,Z1558,(R Z2430 u107 107),Z3574⟩,⟨Z787,Z1754,(R u124 (R u120 Z2684 120) 124),Z3816⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3968,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1105,(R u120 Z2056 120),(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R Z487 u90 90),Z4086,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1372,Z2325,Z3333⟩,⟨Z682,Z1584,Z2468,Z3620⟩,⟨Z811,Z1831,(R u120 Z2780 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,Z909,(R u101 Z1898 101),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z336 7),Z4012,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1163 71),Z2154,(R u121 Z3142 121)⟩,⟨⟨Z553,Z4115,Z553,Z553⟩,Z1487,Z2361,Z3433⟩,⟨Z728,(R (R Z1631 u28 28) u64 64),Z2579,Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3928 u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u20 Z976 20),(R u101 Z1934 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4050,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u120 Z1223 120),(R u43 Z2228 43),(R Z3209 u122 122)⟩,⟨⟨Z595,Z4151,Z595,Z595⟩,Z1540,(R u43 Z2383 43),Z3509⟩,⟨Z770,(R u101 (R u65 Z1692 65) 101),(R Z2642 u123 123),Z3759⟩⟩,⟨⟨⟨Z156,Z3950,Z156,Z156⟩,Z1058,(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121)⟩,⟨⟨Z455,Z4069,Z455,Z455⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2278 37),(R (R Z3260 u123 123) u128 128)⟩,⟨(R Z647 u69 69),Z1563,Z2437,Z3579⟩,⟨Z794,Z1758,Z2700,Z3824⟩⟩,⟨⟨⟨Z287,Z3973,Z287,Z287⟩,Z1114,(R u57 (R u43 Z2067 43) 57),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z493,(R Z4092 u50 50),Z493,Z493⟩,(R Z1390 u123 123),Z2333,Z3341⟩,⟨Z700,Z1589,(R Z2482 u128 128),Z3641⟩,⟨(R u65 Z840 65),Z1843,Z2786,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3913,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u20 Z919 20),Z1905,(R u120 Z2836 120)⟩,⟨⟨(R u7 Z343 7),Z4035,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1171 71),(R Z2167 u122 122),(R u121 Z3150 121)⟩,⟨⟨(R Z572 u28 28),Z4122,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1494,Z2367,Z3439⟩,⟨(R u71 Z742 71),Z1643,(R Z2591 u122 122),Z3715⟩⟩,⟨⟨⟨Z87,Z3936,Z87,Z87⟩,(R (R u20 Z991 20) u28 28),(R u101 Z1938 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u65 Z418 65),Z4054,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1235,Z2236,(R Z3232 u64 64)⟩,⟨⟨Z599,(R Z4157 u50 50),Z599,Z599⟩,(R Z1547 u90 90),Z2392,Z3515⟩,⟨Z774,Z1712,Z2647,Z3763⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3955,(R u20 Z160 20),(R u20 Z160 20)⟩,(R Z1072 u69 69),Z2029,(R u121 Z2943 121)⟩,⟨⟨(R u26 Z460 26),Z4074,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2307 101),Z3319⟩,⟨Z659,Z1568,Z2457,Z3610⟩,⟨Z798,Z1763,(R u37 Z2716 37),Z3839⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3979,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1125,(R u57 (R u43 Z2080 43) 57),Z3105⟩,⟨⟨(R u43 Z500 43),Z4100,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1426,Z2341,Z3384⟩,⟨Z704,Z1594,(R Z2487 u128 128),Z3656⟩,⟨(R u65 Z851 65),Z1855,(R u120 Z2792 120),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3896,(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,(R u37 Z1873 37),Z2797⟩,⟨⟨(R u71 Z322 71),Z4004,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1135 7),Z2117,(R u57 Z3116 57)⟩,⟨⟨Z520,Z4105,Z520,Z520⟩,Z1447,Z2346,Z3395⟩,⟨(R u7 Z714 7),Z1604,(R u121 Z2519 121),Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3919,(R u1 Z43 1),(R u1 Z43 1)⟩,Z958,(R u37 Z1910 37),Z2850⟩,⟨⟨(R u71 Z366 71),Z4040,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u20 Z1187 20),(R u43 Z2193 43),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z582,Z4133,Z582,Z582⟩,Z1499,Z2372,Z3452⟩,⟨(R u71 Z751 71),(R Z1657 u128 128),Z2615,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3943,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57)⟩,⟨⟨Z440,Z4060,Z440,Z440⟩,(R u57 Z1248 57),Z2264,Z3237⟩,⟨Z629,Z1555,Z2412,Z3531⟩,⟨Z779,Z1750,(R u124 (R u120 Z2678 120) 124),Z3789⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3964,(R Z190 u84 84),(R Z190 u84 84)⟩,(R Z1102 u30 30),(R u120 Z2053 120),(R u57 Z3012 57)⟩,⟨⟨Z477,Z4081,Z477,Z477⟩,(R Z1365 u28 28),(R u101 Z2317 101),Z3327⟩,⟨Z679,Z1581,Z2462,Z3617⟩,⟨Z803,(R Z1817 u107 107),Z2753,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 (R u20 Z878 20) 26),(R u101 Z1890 101),Z2806⟩,⟨⟨(R u71 Z332 71),Z4008,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1148 7),Z2144,(R u121 Z3136 121)⟩,⟨⟨(R Z545 u107 107),Z4112,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1475,Z2356,Z3425⟩,⟨(R u7 Z722 7),(R (R Z1627 u28 28) u30 30),(R u121 Z2532 121),Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3925,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z971 20),(R u37 Z1915 37),(R u120 Z2892 120)⟩,⟨⟨Z386,Z4045,Z386,Z386⟩,(R u120 Z1212 120),(R u43 Z2224 43),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z591,Z4139,Z591,Z591⟩,Z1534,Z2376,Z3469⟩,⟨Z764,(R u37 (R u1 Z1672 1) 37),Z2620,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3947,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,(R u101 (R u71 Z1988 71) 101),(R u57 Z2927 57)⟩,⟨⟨(R u26 Z452 26),Z4066,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u121 Z1279 121),(R u124 Z2269 124),Z3257⟩,⟨Z637,Z1559,(R Z2433 u107 107),Z3575⟩,⟨Z788,Z1755,(R u120 Z2685 120),Z3820⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3969,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1107,(R u120 Z2057 120),(R u124 Z3098 124)⟩,⟨⟨(R Z489 u90 90),Z4089,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1373,Z2329,Z3335⟩,⟨Z683,Z1585,Z2472,Z3632⟩,⟨(R u1 Z814 1),Z1839,(R u120 Z2781 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3909,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z911 u84 84) u90 90),(R u101 Z1899 101),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z338 7),Z4015,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1165 71),Z2158,(R u121 Z3143 121)⟩,⟨⟨(R Z569 u28 28),Z4118,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1489,Z2362,Z3434⟩,⟨(R u71 Z733 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2583,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3929,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z982 20),(R u101 Z1935 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u1 Z395 1),Z4051,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u120 Z1224 120),(R u43 Z2230 43),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z596,Z4152,Z596,Z596⟩,Z1541,Z2385,Z3510⟩,⟨Z771,(R u101 (R u65 Z1698 65) 101),(R Z2644 u123 123),Z3760⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3951,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1060,Z2011,(R u121 Z2940 121)⟩,⟨⟨(R u26 Z456 26),Z4070,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2285 37),(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z651 u69 69),Z1564,Z2439,Z3589⟩,⟨Z795,Z1760,(R u37 Z2703 37),Z3830⟩⟩,⟨⟨⟨Z288,(R Z3974 u50 50),Z288,Z288⟩,Z1121,(R u57 Z2070 57),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z496,Z4093,Z496,Z496⟩,(R Z1391 u123 123),Z2335,Z3372⟩,⟨Z701,Z1590,(R Z2484 u128 128),Z3652⟩,⟨(R u65 Z843 65),Z1844,Z2788,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3914,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u20 Z921 20),(R u37 Z1906 37),(R u120 Z2837 120)⟩,⟨⟨Z360,Z4036,Z360,Z360⟩,(R u71 Z1172 71),(R Z2168 u122 122),Z3158⟩,⟨⟨Z576,Z4128,Z576,Z576⟩,Z1495,Z2368,Z3443⟩,⟨(R u71 Z745 71),Z1644,(R Z2592 u122 122),Z3716⟩⟩,⟨⟨⟨Z88,Z3937,Z88,Z88⟩,(R (R u20 Z992 20) u28 28),(R u101 Z1939 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u65 Z422 65),Z4055,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 (R u26 Z1239 26) 57),Z2238,(R Z3233 u64 64)⟩,⟨⟨(R Z621 u5 5),Z4160,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1548 u90 90),(R u43 Z2394 43),Z3519⟩,⟨Z775,Z1723,(R u20 Z2657 20),Z3764⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3958,(R u20 Z161 20),(R u20 Z161 20)⟩,(R Z1075 u69 69),(R Z2034 u56 56),(R u121 Z2944 121)⟩,⟨⟨Z462,Z4077,Z462,Z462⟩,Z1341,(R u101 Z2310 101),Z3321⟩,⟨Z665,Z1571,(R Z2458 u64 64),Z3613⟩,⟨Z799,Z1765,(R u101 Z2729 101),Z3841⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4000,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1126,(R u121 Z2096 121),(R u57 Z3106 57)⟩,⟨⟨(R u43 Z503 43),Z4101,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u124 Z1427 124),Z2342,Z3385⟩,⟨Z705,Z1595,Z2488,Z3658⟩,⟨(R u65 Z853 65),Z1865,(R u120 Z2793 120),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3898,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 (R u20 Z866 20) 26),(R u37 Z1883 37),Z2798⟩,⟨⟨(R u71 Z327 71),Z4005,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1137 7),(R Z2138 u58 58),(R u57 Z3117 57)⟩,⟨⟨Z522,Z4107,Z522,Z522⟩,(R Z1469 u30 30),Z2348,Z3397⟩,⟨(R u7 Z716 7),Z1605,(R u121 Z2523 121),Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3920,(R u1 Z44 1),(R u1 Z44 1)⟩,Z961,(R u37 Z1911 37),Z2858⟩,⟨⟨(R u71 Z368 71),Z4041,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u20 Z1193 20),(R u43 Z2194 43),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z584,(R Z4134 u50 50),Z584,Z584⟩,Z1528,Z2373,Z3454⟩,⟨Z754,(R Z1658 u128 128),Z2616,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3944,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1025,(R u37 (R u7 Z1971 7) 37),(R u57 Z2924 57)⟩,⟨⟨(R u26 Z443 26),Z4063,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u121 Z1274 121),(R u124 Z2265 124),Z3251⟩,⟨Z631,Z1556,Z2418,Z3534⟩,⟨Z780,Z1752,(R u120 Z2679 120),Z3791⟩⟩,⟨⟨⟨Z261,Z3965,Z261,Z261⟩,Z1103,(R u120 Z2054 120),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z479,Z4083,Z479,Z479⟩,(R Z1366 u28 28),(R u101 Z2320 101),Z3328⟩,⟨Z680,Z1582,Z2463,Z3618⟩,⟨Z804,Z1818,Z2762,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3906,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z881 26),(R u101 Z1891 101),Z2817⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4010,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1149 7),Z2145,(R u121 Z3137 121)⟩,⟨⟨Z546,Z4113,Z546,Z546⟩,Z1477,Z2358,Z3427⟩,⟨(R u7 Z723 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2537,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3926,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z973 20),(R u101 Z1932 101),(R u120 Z2897 120)⟩,⟨⟨Z387,Z4048,Z387,Z387⟩,(R u120 Z1217 120),(R u43 Z2225 43),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z593,(R Z4147 u50 50),Z593,Z593⟩,Z1535,Z2380,Z3481⟩,⟨Z765,(R u37 (R u1 Z1677 1) 37),Z2633,Z3757⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,Z1053,(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z453,Z4067,Z453,Z453⟩,(R u121 Z1280 121),(R Z2271 u107 107),(R (R Z3258 u123 123) u128 128)⟩,⟨Z638,Z1560,(R Z2434 u107 107),Z3577⟩,⟨Z790,Z1756,(R u124 Z2687 124),Z3821⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3970,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1109,Z2059,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R Z490 u90 90),Z4090,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1375,Z2330,Z3337⟩,⟨Z693,Z1586,Z2474,Z3633⟩,⟨(R u1 Z817 1),Z1840,(R u120 Z2783 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3910,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z914 u84 84) u90 90),(R u101 Z1901 101),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z339 7),Z4016,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1167 71),(R Z2164 u122 122),(R u121 Z3144 121)⟩,⟨⟨(R Z570 u28 28),(R Z4120 u50 50),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1490,Z2365,Z3436⟩,⟨(R u71 Z736 71),Z1633,(R Z2588 u122 122),Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3930,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z983 20),(R u101 Z1936 101),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z398 1),Z4052,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1228 120),(R u43 Z2232 43),Z3211⟩,⟨⟨Z597,(R Z4153 u50 50),Z597,Z597⟩,Z1542,(R u43 Z2388 43),Z3512⟩,⟨Z772,(R u101 (R u65 Z1703 65) 101),(R Z2645 u123 123),Z3761⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3953,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1064,Z2022,(R u121 Z2941 121)⟩,⟨⟨(R u26 Z457 26),Z4072,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3317⟩,⟨Z652,Z1565,Z2444,Z3591⟩,⟨Z796,Z1761,(R u37 Z2706 37),Z3833⟩⟩,⟨⟨⟨Z290,Z3975,Z290,Z290⟩,Z1123,(R u57 Z2074 57),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨(R u43 Z497 43),Z4094,(R u43 Z497 43),(R u43 Z497 43)⟩,(R Z1392 u123 123),Z2339,Z3375⟩,⟨Z702,Z1591,(R Z2485 u128 128),Z3653⟩,⟨(R u65 Z847 65),Z1846,(R u120 Z2790 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3915,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u20 Z922 20),(R u37 Z1907 37),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z362 71),Z4037,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1174 71),(R Z2169 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z578,Z4129,Z578,Z578⟩,Z1496,Z2369,Z3445⟩,⟨(R u71 Z746 71),(R Z1654 u128 128),(R Z2593 u122 122),Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3938,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u20 Z994 20) u28 28),(R u101 Z1940 101),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z424 65),Z4056,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 (R u26 Z1242 26) 57),Z2241,(R Z3234 u64 64)⟩,⟨⟨(R Z625 u5 5),Z4161,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1552 u90 90),(R u43 Z2401 43),Z3521⟩,⟨Z776,Z1727,(R u120 Z2674 120),Z3784⟩⟩,⟨⟨⟨Z178,Z3959,Z178,Z178⟩,Z1076,(R Z2035 u56 56),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z467,Z4078,Z467,Z467⟩,(R Z1362 u28 28),(R u101 Z2311 101),Z3322⟩,⟨(R Z675 u30 30),Z1572,(R Z2459 u64 64),Z3614⟩,⟨Z800,(R u43 Z1773 43),(R u101 Z2736 101),Z3854⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4001,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1127,(R u121 Z2100 121),(R u57 Z3110 57)⟩,⟨⟨(R u43 Z509 43),Z4102,(R u43 Z509 43),(R u43 Z509 43)⟩,(R u124 Z1430 124),Z2343,Z3386⟩,⟨(R u7 Z707 7),Z1597,(R u57 Z2499 57),Z3660⟩,⟨(R u65 Z854 65),Z1867,(R u120 Z2794 120),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724043 ok1724043)
