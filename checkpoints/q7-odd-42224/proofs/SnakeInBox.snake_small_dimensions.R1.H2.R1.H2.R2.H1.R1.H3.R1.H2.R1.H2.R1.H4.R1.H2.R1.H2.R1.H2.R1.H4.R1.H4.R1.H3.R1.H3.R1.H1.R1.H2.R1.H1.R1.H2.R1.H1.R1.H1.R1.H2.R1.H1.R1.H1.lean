import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1597524) (lf 155653) (lf 155653)) (lf 99517413499013) (lf 43985364631560) (lf 8523595838)) (node (node (lf 112711552868493) (lf 15436071014) (lf 112711552868493) (lf 112711552868493)) (lf 792728653582860428) (lf 132506252353681) (lf 3195197)) (node (lf 810731505810817156) (lf 32988906012708) (lf 53332622835744) (lf 13422878792)) (node (lf 990878240020267148) (lf 106115691372703) (lf 7315742819) (lf 12081004596))) (node (node (node (lf 4630585349) (lf 13893173320) (lf 4630585349) (lf 4630585349)) (lf 10847144912193109426215) (lf 12175328519692063703106) (lf 3350935)) (node (lf 1433735) (lf 12819243183) (lf 1761367) (lf 3260743)) (node (lf 100615985504407) (lf 34088551858198) (lf 106993846205060452603936802) (lf 105563317338136)) (node (lf 14966841503) (lf 141300197695665) (lf 130307497500845) (lf 100067638165556))) (node (node (node (lf 1122439) (lf 15435874383) (lf 1122439) (lf 1122439)) (lf 26940786663461) (lf 14832738445) (lf 3162391)) (node (lf 14027202705) (lf 11215908654132681310224) (lf 123709622509769) (lf 3244383)) (node (lf 13745371906056) (lf 106115288703145) (lf 1062977070777794724) (lf 12215091254)) (node (lf 6644080675) (lf 55531042054213) (lf 131407076245678) (lf 12214362166))) (node (node (node (lf 92918464454789) (lf 125358687682646) (lf 92918464454789) (lf 92918464454789)) (lf 8560081976655523119240) (lf 53331750395921) (lf 3227941)) (node (lf 46730922074131) (lf 132504104607913) (lf 69825498701915) (lf 3260783)) (node (lf 972878684850667656) (lf 173731159212093) (lf 130857387475110) (lf 98967321215016)) (node (lf 55528894275589) (lf 56630687899719) (lf 9445818464107210014896) (lf 12885549120)))) (node (node (node (node (lf 1106053) (lf 15033983072) (lf 1106053) (lf 1106053)) (lf 8412490009117514285188) (lf 128107668906181) (lf 17248944320)) (node (lf 112711552966797) (lf 1062944631225090188) (lf 5839167571) (lf 3326269)) (node (lf 47830433718291) (lf 101716973625493) (lf 141302345474265) (lf 14362402902)) (node (lf 4228128799) (lf 1581121) (lf 62129722712165) (lf 1597612))) (node (node (node (lf 4630814725) (lf 126457259802696) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 1679437) (lf 3326217)) (node (lf 927837191354318982) (lf 12819226791) (lf 51682885648406) (lf 3195211)) (node (lf 118208171532435) (lf 101717107859607) (lf 55531981545509) (lf 10201194520)) (node (lf 53330676293663) (lf 1153027620231119024) (lf 69826572574827) (lf 109963242962996))) (node (node (node (lf 1122313) (lf 1015887) (lf 1122313) (lf 1122313)) (lf 26391030841380) (lf 663631) (lf 3326231)) (node (lf 1812111379) (lf 106114751783085) (lf 123159866687688) (lf 3195235)) (node (lf 101715094462613) (lf 864792845495992488) (lf 56631493189671) (lf 13423050824)) (node (lf 3615787041520735256611) (lf 55531042021381) (lf 62129856716849) (lf 13893025846))) (node (node (node (lf 92919001391241) (lf 14362329174) (lf 92919001391241) (lf 92919001391241)) (lf 163834346455083) (lf 62128917192721) (lf 3260711)) (node (lf 46732801155093) (lf 8855234388183685070992) (lf 69825364451415) (lf 3252619)) (node (lf 155037179559963) (lf 35738356211743) (lf 132506789404873) (lf 13087604776)) (node (lf 95119098552483) (lf 127008023060679) (lf 9445818463007429755056) (lf 123158187999296)))) (node (node (node (node (lf 1335431) (lf 15436636262) (lf 1335431) (lf 1335431)) (lf 56627600613411) (lf 7969930299079227113608) (lf 3195139)) (node (lf 385041) (lf 4228259887) (lf 5839151123) (lf 3326271)) (node (lf 47832446984211) (lf 12148048020) (lf 1153045214564942032) (lf 16107233392)) (node (lf 6375596055) (lf 35738221944865) (lf 62129722662989) (lf 1409108))) (node (node (node (lf 13221568645) (lf 688207) (lf 13221568645) (lf 13221568645)) (lf 127005338427555) (lf 14027432133) (lf 3244303)) (node (lf 5435957257) (lf 1450033) (lf 119311441649815) (lf 3342667)) (node (lf 7895918115861830975622) (lf 101167352037526) (lf 55531914428452) (lf 123155503644696)) (node (lf 53330676293649) (lf 581699) (lf 69826572574767) (lf 117659824472116))) (node (node (node (lf 40134925950981) (lf 14362001492) (lf 40134925950981) (lf 40134925950981)) (lf 101716168335525) (lf 1712335) (lf 3178785)) (node (lf 5570224147) (lf 132504104607919) (lf 6376087635) (lf 3178861)) (node (lf 119309428007063) (lf 864792845361676440) (lf 56631426072614) (lf 14362574934)) (node (lf 93469629776035) (lf 125907840344261) (lf 62129789599792) (lf 125356540198966))) (node (node (node (lf 6198790635083801870468) (lf 15033401440) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 95669055742114) (lf 123709085556937) (lf 3309867)) (node (lf 86321931657363) (lf 3557187603) (lf 105784551419033653416149022) (lf 1278087)) (node (lf 86871888846994) (lf 69823216672815) (lf 132506789388457) (lf 11274977320)) (node (lf 125905692565667) (lf 1646665) (lf 6577340466) (lf 12885917760)))) (node (node (node (node (lf 873787397950718084) (lf 1597564) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540137507) (lf 8560262142083443753096) (lf 3260675)) (node (lf 1302673) (lf 7449468967) (lf 5704925252) (lf 3227973)) (node (lf 10256777044239291965458) (lf 34638307680279) (lf 7181475939) (lf 92369177608216)) (node (lf 12819095707) (lf 35738154827808) (lf 13429788191944845590604) (lf 15436447846))) (node (node (node (lf 11074183301) (lf 15033172047) (lf 11074183301) (lf 11074183301)) (lf 8486285992611741450374) (lf 14832738501) (lf 3178773)) (node (lf 2951695242168969035784) (lf 35737416572945) (lf 122060287959190) (lf 3227987)) (node (lf 13745439023113) (lf 101717107974297) (lf 129757943210148) (lf 10201563160)) (node (lf 10625756967207516225552) (lf 1630403) (lf 110620845065368920025317422) (lf 131953475846196))) (node (node (node (lf 40134926082057) (lf 16107044948) (lf 40134926082057) (lf 40134926082057)) (lf 128105521160357) (lf 1712209) (lf 3293473)) (node (lf 10403111059) (lf 106114751766673) (lf 15034196124) (lf 3309933)) (node (lf 828746454143238280) (lf 1400987) (lf 130857454854310) (lf 16107405424)) (node (lf 55528894275619) (lf 918844288368394372) (lf 141303419347177) (lf 12214845494))) (node (node (node (lf 86321394720901) (lf 15301836900) (lf 86321394720901) (lf 86321394720901)) (lf 95119232770189) (lf 132505178579089) (lf 3260721)) (node (lf 99516339658901) (lf 1482805) (lf 1843297) (lf 12214919222)) (node (lf 121506572181645) (lf 12953575607) (lf 1049465172316979368) (lf 126455112319016)) (node (lf 125905692598437) (lf 44535120437257) (lf 8389492796) (lf 1695811))))) (node (node (node (node (node (lf 286725) (lf 14362001475) (lf 286725) (lf 286725)) (lf 125906229502117) (lf 43985364615176) (lf 69826371108926)) (node (node (lf 95118293049477) (lf 16107143280) (lf 95118293049477) (lf 95118293049477)) (lf 1062946280693907620) (lf 8265082710607389065360) (lf 3244349)) (node (lf 810733704834072708) (lf 32988906012692) (lf 6510215200) (lf 1105999)) (node (lf 120956816359564) (lf 12819292335) (lf 7315742763) (lf 12215222326))) (node (node (node (lf 1409392645) (lf 13422461000) (lf 1409392645) (lf 1409392645)) (lf 10847144912193109418018) (lf 1695949) (lf 3178761)) (node (lf 1433759) (lf 11745452199) (lf 47834326425623) (lf 3293511)) (node (lf 118208171548823) (lf 30239925518358) (lf 1876069) (lf 10201096216)) (node (lf 999903581552459926) (lf 106115624272048) (lf 131957302001868) (lf 105565196386356))) (node (node (node (lf 1237127) (lf 15436734566) (lf 1237127) (lf 1237127)) (lf 22542605918217) (lf 15906480269) (lf 3211543)) (node (lf 936845489248239752) (lf 11216124826914795094032) (lf 123709622509721) (lf 3277151)) (node (lf 17593863946248) (lf 106115288703129) (lf 1892455) (lf 12886179904)) (node (lf 3422871587) (lf 46734143692805) (lf 1974385) (lf 13087719478))) (node (node (node (lf 92919001325701) (lf 126458199326806) (lf 92919001325701) (lf 92919001325701)) (lf 8560118005452542083208) (lf 62128917192777) (lf 3309861)) (node (lf 46732801122323) (lf 132503030800529) (lf 69825498701911) (lf 3285391)) (node (lf 972878684850651272) (lf 173731159187508) (lf 132506789404901) (lf 100066832859176)) (node (lf 10773132748219717271556) (lf 12027664488512367419458) (lf 8892402629997261095088) (lf 13893107776)))) (node (node (node (node (lf 1335429) (lf 15301640259) (lf 1335429) (lf 1335429)) (lf 8412526037914533249156) (lf 128107668971721) (lf 17248813248)) (node (lf 918820095555379332) (lf 1062946280693858444) (lf 6107603027) (lf 3211583)) (node (lf 30238650343447) (lf 12349513892) (lf 141302345474257) (lf 15033491552)) (node (lf 6375612447) (lf 35738356260913) (lf 68727060930667) (lf 13423181896))) (node (node (node (lf 9463472261) (lf 131954818023496) (lf 9463472261) (lf 9463472261)) (lf 127005338443943) (lf 5436448837) (lf 3244301)) (node (lf 1187857) (lf 16040452263) (lf 47834259308566) (lf 3244363)) (node (lf 118209782145171) (lf 855785096552431766) (lf 59930162274341) (lf 13892780056)) (node (lf 35736342700049) (lf 140750441873584) (lf 62129856929839) (lf 12080242740))) (node (node (node (lf 22541129293829) (lf 1695868) (lf 22541129293829) (lf 22541129293829)) (lf 22542538801160) (lf 647239) (lf 3195163)) (node (lf 3422724115) (lf 132503030849709) (lf 123159866687640) (lf 3228003)) (node (lf 119307280507029) (lf 864792845495992472) (lf 61029808136231) (lf 1278031)) (node (lf 11208532131) (lf 97926090784102505085681668) (lf 62129722499121) (lf 12214501430))) (node (node (node (lf 110511187435657) (lf 125359358771296) (lf 110511187435657) (lf 110511187435657)) (lf 11745468587) (lf 101553310987325458780586000) (lf 3309863)) (node (lf 46732801122309) (lf 8855301943827497287824) (lf 52232909938719) (lf 3187075)) (node (lf 10671595675) (lf 69823350956087) (lf 132506789404841) (lf 109962437656616)) (node (lf 99517145063587) (lf 7896134315035445444742) (lf 811091) (lf 125357211287616)))) (node (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 8560226109437932765320) (lf 3219847)) (node (lf 385055) (lf 7449485359) (lf 6107586579) (lf 3350935)) (node (lf 47832447049751) (lf 101167217803412) (lf 1153045214564909264) (lf 1106044)) (node (lf 6375858207) (lf 35738289143856) (lf 68727060930637) (lf 14362706006))) (node (node (node (lf 10000375941) (lf 1695828) (lf 10000375941) (lf 10000375941)) (lf 127005875298467) (lf 14832771277) (lf 3260687)) (node (lf 3288604689) (lf 35737416622121) (lf 122609976533143) (lf 3178833)) (node (lf 7896026202252887867526) (lf 104465886920854) (lf 59380406452260) (lf 125354526933016)) (node (lf 10625612834976808763408) (lf 680003) (lf 69826438324327) (lf 123157382692916))) (node (node (node (lf 22541666230281) (lf 15033172052) (lf 22541666230281) (lf 22541666230281)) (lf 101716705222823) (lf 1695943) (lf 3211553)) (node (lf 3025491222364862709779) (lf 106114751766697) (lf 51683154083866) (lf 3195245)) (node (lf 101715094446217) (lf 12819194011) (lf 60480052314150) (lf 15033663584)) (node (lf 1351717) (lf 112713432342661) (lf 62129655382064) (lf 126456051843126))) (node (node (node (lf 7379454313395251101828) (lf 15033417824) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318390292645) (lf 132505178579145) (lf 3326251)) (node (lf 99516071190675) (lf 3691405347) (lf 123710025162911) (lf 11275395112)) (node (lf 86322065875085) (lf 69823216672799) (lf 128108474212521) (lf 117659019165736)) (node (lf 125906229436579) (lf 44535120453701) (lf 1024108) (lf 12885934144)))) (node (node (node (node (lf 1089541) (lf 1032259) (lf 1089541) (lf 1089541)) (lf 56628540203047) (lf 745549) (lf 3285391)) (node (lf 1433745) (lf 7449600047) (lf 5704925204) (lf 3342661)) (node (lf 87421443301523) (lf 30239992635415) (lf 6778806307) (lf 11543969816)) (node (lf 14966579355) (lf 106115691389105) (lf 132507057823949) (lf 16107536496))) (node (node (node (lf 13221666949) (lf 15034081376) (lf 13221666949) (lf 13221666949)) (lf 8486322024707362447494) (lf 15906480325) (lf 3195157)) (node (lf 9731940489) (lf 62126769446953) (lf 118761685827734) (lf 3277139)) (node (lf 18143619768329) (lf 106115288719529) (lf 1062977070777794724) (lf 11275567144)) (node (lf 1335331) (lf 1613893) (lf 132507192058031) (lf 12080611380))) (node (node (node (lf 9740205143287027277828) (lf 1015892) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 128105521160329) (lf 53331750395977) (lf 3326241)) (node (lf 84672462880915) (lf 132504104607917) (lf 14832730268) (lf 3342701)) (node (lf 972861642219094152) (lf 12752076954) (lf 1071984270166769830) (lf 1278076)) (node (lf 29139809902597) (lf 1026930679425286276) (lf 141303419314353) (lf 12885450816))) (node (node (node (lf 95117487743109) (lf 15301853284) (lf 95117487743109) (lf 95117487743109)) (lf 130303739125901) (lf 132506252353737) (lf 3309873)) (node (lf 99516071190661) (lf 33538661834789) (lf 53332689952801) (lf 12886007872)) (node (lf 86321998758028) (lf 12953575599) (lf 1080992019110232232) (lf 131952670539816)) (node (lf 99517145063557) (lf 43985364631620) (lf 69826438225983) (lf 1597519))))) (node (node (node (node (node (lf 286739) (lf 14362894422) (lf 286739) (lf 286739)) (lf 125905692565637) (lf 114912455614601) (lf 141303419248833)) (node (node (lf 112710479093893) (lf 16107159664) (lf 112710479093893) (lf 112710479093893)) (lf 8707655931444491223180) (lf 8855378520966094717072) (lf 3277117)) (node (lf 1237015) (lf 29140413874196) (lf 141302345490653) (lf 1695879)) (node (lf 1302559) (lf 12819292319) (lf 7449960547) (lf 12886310976))) (node (node (node (lf 2483200005) (lf 123158724870216) (lf 2483200005) (lf 2483200005)) (lf 100616656707747) (lf 1679555) (lf 3211529)) (node (lf 1695903) (lf 12819226795) (lf 52232641372183) (lf 3342663)) (node (lf 118209782161559) (lf 34088551759894) (lf 59930162520133) (lf 13087473688)) (node (lf 35736342749209) (lf 140750441922744) (lf 1957999) (lf 12080144436))) (node (node (node (lf 1368199) (lf 16107044943) (lf 1368199) (lf 1368199)) (lf 26940786663433) (lf 8707854109071898083468) (lf 3227927)) (node (lf 1204243) (lf 11216124835161333678096) (lf 119311441666201) (lf 3318163)) (node (lf 17593863929864) (lf 101716973658265) (lf 61029808365639) (lf 1278019)) (node (lf 6644097059) (lf 55530236715013) (lf 62129856946257) (lf 109963377180726))) (node (node (node (lf 110511187370117) (lf 131955757547606) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123400) (lf 53331750363153) (lf 3211559)) (node (lf 29138736029701) (lf 132504104607889) (lf 53332690001951) (lf 3309935)) (node (lf 1269787) (lf 1564735) (lf 128108608659657) (lf 105564391079976)) (node (lf 10773348921001831055364) (lf 12027736546106405347394) (lf 9445818464107209818288) (lf 12885590080)))) (node (node (node (node (lf 1597573) (lf 15302418532) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 128107668906121) (lf 3162371)) (node (lf 918828891648401540) (lf 1433647) (lf 5704933395) (lf 3277119)) (node (lf 47830836387863) (lf 12349513876) (lf 1013431976714764496) (lf 15301927012)) (node (lf 6375596059) (lf 35738356260897) (lf 68726792478821) (lf 1409103))) (node (node (node (lf 10000343173) (lf 13422788680) (lf 10000343173) (lf 10000343173)) (lf 127005875314855) (lf 7315529805) (lf 3162383)) (node (lf 2214731785) (lf 16040583343) (lf 51682885550102) (lf 3260747)) (node (lf 118209782210711) (lf 104465954168998) (lf 59380406698052) (lf 10201235480)) (node (lf 53328528744465) (lf 1597507) (lf 69826572574823) (lf 13893009460))) (node (node (node (lf 22541666164741) (lf 1032271) (lf 22541666164741) (lf 22541666164741)) (lf 26391030841352) (lf 778319) (lf 3244315)) (node (lf 5570207763) (lf 106114751783081) (lf 119311374549144) (lf 3309923)) (node (lf 101715094462601) (lf 833265998702641304) (lf 60480052543558) (lf 1695900)) (node (lf 11476967587) (lf 97926681079912863791333380) (lf 62129789829200) (lf 117659958689846))) (node (node (node (lf 110512261177481) (lf 126458870415456) (lf 110512261177481) (lf 110512261177481)) (lf 11611234467) (lf 101553901283135817486237712) (lf 3195179)) (node (lf 10182836929063844724740) (lf 3691421747) (lf 69825364451359) (lf 3219847)) (node (lf 10537361555) (lf 69823350956079) (lf 128108608430249) (lf 11274936360)) (node (lf 125905424130211) (lf 8486430125394151096454) (lf 811059) (lf 126456722931776)))) (node (node (node (node (lf 1597587) (lf 16107724912) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 8560262138234951729288) (lf 3227907)) (node (lf 1216014783430770704) (lf 4228243499) (lf 102157552558725185994768402) (lf 3178821)) (node (lf 10256632915856673923090) (lf 1499191) (lf 1153045214430691536) (lf 1106046)) (node (lf 3468267126628559306774) (lf 35738289143840) (lf 68726792429645) (lf 15033794656))) (node (node (node (lf 11074117765) (lf 14362001487) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 15906513101) (lf 3293455)) (node (lf 5436088337) (lf 62125695688745) (lf 122060287959238) (lf 3211601)) (node (lf 1253401) (lf 106115288719541) (lf 130307766132933) (lf 126454038577176)) (node (lf 10625756950164884619280) (lf 811075) (lf 69826438324271) (lf 125356405981236))) (node (node (node (lf 40133852274697) (lf 15301640276) (lf 40133852274697) (lf 40133852274697)) (lf 101716168335497) (lf 1827023) (lf 3244321)) (node (lf 10134659219) (lf 97318390276241) (lf 123709890863261) (lf 3244397)) (node (lf 119309428007061) (lf 1564843) (lf 131407143297191) (lf 15302099044)) (node (lf 29139809902627) (lf 125907571875973) (lf 132507192107185) (lf 131953610063926))) (node (node (node (lf 7379454317793297612932) (lf 126459138850916) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318390292621) (lf 132506252353741) (lf 3178801)) (node (lf 99516339626131) (lf 3691405331) (lf 123160269275294) (lf 1409159)) (node (lf 121506572230805) (lf 11732417495893667069982) (lf 132506789159081) (lf 123156577386536)) (node (lf 99517413531813) (lf 40136939708425) (lf 8389492796) (lf 13422362691)))) (node (node (node (node (lf 1409359877) (lf 1597566) (lf 1409359877) (lf 1409359877)) (lf 10846928735012546469922) (lf 876621) (lf 3293443)) (node (lf 1695889) (lf 11879702699) (lf 46734747664404) (lf 3211591)) (node (lf 100615582834835) (lf 34638307581975) (lf 7181492323) (lf 98966247473176)) (node (lf 12819095703) (lf 141300197744825) (lf 132507057823917) (lf 1409148))) (node (node (node (lf 13221798021) (lf 15301640271) (lf 13221798021) (lf 13221798021)) (lf 8486322024707295297670) (lf 13758931085) (lf 3227925)) (node (lf 11879456909) (lf 62125695639569) (lf 999917878962077846) (lf 3162463)) (node (lf 18143619751945) (lf 106115288719513) (lf 127558718357668) (lf 1409180)) (node (lf 2617548835) (lf 46734412161093) (lf 131957436235982) (lf 12080627764))) (node (node (node (lf 9740205152083120300036) (lf 1032276) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 6789194545579406164104) (lf 62127843418185) (lf 3178789)) (node (lf 1220629) (lf 132503030833297) (lf 1826911) (lf 3211631)) (node (lf 972878684850667668) (lf 68723839311925) (lf 127558852591782) (lf 1278078)) (node (lf 55528894308389) (lf 1026932878448541828) (lf 132506789224625) (lf 13087801408))) (node (node (node (lf 95118293082253) (lf 131956831289446) (lf 95118293082253) (lf 95118293082253)) (lf 97318390243469) (lf 123709085524113) (lf 3277107)) (node (lf 99516339626117) (lf 33538661834773) (lf 6510329936) (lf 1105987)) (node (lf 120956816408724) (lf 12953575583) (lf 1080992018976014504) (lf 11275305000)) (node (lf 125906229469349) (lf 360328107062231048) (lf 8523726942) (lf 1695939))))) (node (node (node (node (node (lf 1161964990027153412) (lf 15033172035) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 125906229436549) (lf 128106595147913) (lf 17248944352)) (node (node (lf 112711552835717) (lf 1032316) (lf 112711552835717) (lf 112711552835717)) (lf 1062946280693907596) (lf 8855446076609906966672) (lf 3309885)) (node (lf 30238247673875) (lf 32988905898004) (lf 123709890961617) (lf 1106004)) (node (lf 2214846487) (lf 864796144030826654) (lf 1941613) (lf 1409091))) (node (node (node (lf 4630683653) (lf 125357748158536) (lf 4630683653) (lf 4630683653)) (lf 127004935774371) (lf 13826097346) (lf 3227913)) (node (lf 1695919) (lf 16040452267) (lf 51682885648454) (lf 3162443)) (node (lf 100615985488019) (lf 105015777091735) (lf 59930162520101) (lf 109961363914776)) (node (lf 53328528793625) (lf 140750441922736) (lf 62129856929895) (lf 13087703092))) (node (node (node (lf 1630343) (lf 16107823216) (lf 1630343) (lf 1630343)) (lf 26940786647049) (lf 1695823) (lf 3277079)) (node (lf 1543675923) (lf 97318524526761) (lf 123709622395033) (lf 3342687)) (node (lf 84122774184073) (lf 106115288604825) (lf 61029808365607) (lf 1597596)) (node (lf 3422904355) (lf 55531042086981) (lf 62129856946225) (lf 12214460470))) (node (node (node (lf 110512261111941) (lf 14362312790) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034107016) (lf 62127843385361) (lf 3227943)) (node (lf 46730922074117) (lf 7084346957107568115856) (lf 69825498701855) (lf 3342703)) (node (lf 155033153003538) (lf 35738356211759) (lf 128108608659625) (lf 11274838056)) (node (lf 10773348927598900822020) (lf 12027736550504854511682) (lf 9445818464106941382832) (lf 117660629778496)))) (node (node (node (node (lf 1204359) (lf 15435874371) (lf 1204359) (lf 1204359)) (lf 30239321546787) (lf 8560262142083443769540) (lf 3187075)) (node (lf 253969) (lf 3288719399) (lf 6107619411) (lf 3309887)) (node (lf 47832447000599) (lf 101167217803412) (lf 1153045214564942040) (lf 15436144742)) (node (lf 4228112407) (lf 35738356162593) (lf 68727060930661) (lf 1695916))) (node (node (node (lf 11074084997) (lf 13422805064) (lf 11074084997) (lf 11074084997)) (lf 100617059360931) (lf 7315497029) (lf 3211535)) (node (lf 3288473609) (lf 8781505959783715651750) (lf 122610110881943) (lf 3293515)) (node (lf 6715326495144419672198) (lf 104465954168982) (lf 59380406698020) (lf 117657945423896)) (node (lf 53330676293657) (lf 565315) (lf 62129856897071) (lf 12080283700))) (node (node (node (lf 40133852209157) (lf 1695870) (lf 40133852209157) (lf 40133852209157)) (lf 26391030824968) (lf 909391) (lf 3326235)) (node (lf 3422740499) (lf 132503030849705) (lf 123159866572952) (lf 3342691)) (node (lf 119307280507017) (lf 864792845495894168) (lf 60480052543526) (lf 1278036)) (node (lf 11476983971) (lf 97926681115943859833552900) (lf 62129789829168) (lf 123157516910646))) (node (node (node (lf 110512261243017) (lf 131956428636256) (lf 110512261243017) (lf 110512261243017)) (lf 11745452195) (lf 101553901350691461298487312) (lf 3260715)) (node (lf 10182981044251920580612) (lf 3557187619) (lf 69825364418591) (lf 10201653272)) (node (lf 10671579283) (lf 69823350956063) (lf 132506789388489) (lf 13892911144)) (node (lf 99517413499043) (lf 8486466157489704943750) (lf 679987) (lf 131954281152576)))) (node (node (node (node (lf 1597603) (lf 1015875) (lf 1597603) (lf 1597603)) (lf 56628540153895) (lf 8560262142083443769480) (lf 3252619)) (node (lf 1187975) (lf 4228243495) (lf 46734814781461) (lf 3195205)) (node (lf 10256777031044749778962) (lf 34638307680295) (lf 6913040483) (lf 10470227992)) (node (lf 10671579287) (lf 35738289045536) (lf 13429734148749317144652) (lf 15302230116))) (node (node (node (lf 13221601413) (lf 14362992726) (lf 13221601413) (lf 13221601413)) (lf 6715398561535624495238) (lf 14027432077) (lf 3326223)) (node (lf 5436219409) (lf 62126769446959) (lf 999917878962077846) (lf 3342673)) (node (lf 18143619768341) (lf 101717107974313) (lf 129757943210180) (lf 131951596797976)) (node (lf 10625756967207516225560) (lf 1614019) (lf 69826438291503) (lf 126455917625396))) (node (node (node (lf 40134926016521) (lf 15435874388) (lf 40134926016521) (lf 40134926016521)) (lf 101716705222821) (lf 1958095) (lf 3277089)) (node (lf 10403094675) (lf 132503030833321) (lf 15034196172) (lf 3260781)) (node (lf 119309428007049) (lf 1564827) (lf 130857454854342) (lf 15436316774)) (node (lf 55528088969251) (lf 125907840311429) (lf 132507192074417) (lf 12214829110))) (node (node (node (lf 147339658502148) (lf 131956697071716) (lf 147339658502148) (lf 147339658502148)) (lf 130304007577771) (lf 123709085556881) (lf 3211569)) (node (lf 86321931657349) (lf 11289650596080848748562) (lf 122609909481630) (lf 12080701492)) (node (lf 121506572230797) (lf 11732696719620923834398) (lf 1080992019110461608) (lf 125355600674856)) (node (lf 95119098552453) (lf 44535120453641) (lf 1024060) (lf 13423370312)))) (node (node (node (node (lf 2483101701) (lf 13422420040) (lf 2483101701) (lf 2483101701)) (lf 10847144907794660253730) (lf 876635) (lf 3326211)) (node (lf 1302663) (lf 11879702695) (lf 5704810516) (lf 3227975)) (node (lf 118207768879251) (lf 34088551858214) (lf 6913024035) (lf 100065759117336)) (node (lf 14966579351) (lf 141300197744817) (lf 132507057627309) (lf 1409150))) (node (node (node (lf 7231862348606289805445) (lf 15302516836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 15906611405) (lf 3277077)) (node (lf 14026940557) (lf 62126769446929) (lf 122060220711062) (lf 3211615)) (node (lf 17593863946260) (lf 101717107875993) (lf 129757741613220) (lf 12080873524)) (node (lf 3422855203) (lf 55530505183301) (lf 131957436039342) (lf 105565330604086))) (node (node (node (lf 84122371432581) (lf 123159664394326) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123428) (lf 62128917192781) (lf 3195173)) (node (lf 29138736029715) (lf 106114751733905) (lf 53332690034775) (lf 3244399)) (node (lf 7969822186296669536392) (lf 173727132655668) (lf 1071984270166769830) (lf 11544100904)) (node (lf 55528088969221) (lf 1630279) (lf 9445818464107210014928) (lf 109964048269376))) (node (node (node (lf 112710479126669) (lf 15436054630) (lf 112710479126669) (lf 112710479126669)) (lf 130304007577741) (lf 132505178546321) (lf 3178813)) (node (lf 702645114753925252) (lf 33538661720085) (lf 6510329888) (lf 1597575)) (node (lf 120956816408716) (lf 106115691372719) (lf 7449976939) (lf 11275321384)) (node (lf 125905424130181) (lf 40136872591368) (lf 8523726910) (lf 688195))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba4312860d0daa001c2cb820f0492092c15e805a950b0bfc2fb4a818be6001c217861f079a1a4c34d4a6d94da2a02541c7e30fba109a540c7e30fba22a40e981dd0fd614fc21c842694ff1fac53ec58f0be529ee1dd854094f31efc536878514ea1fac4d2c1f9134929de3f187dd119d29d617685f714e622a424f852b0be529ce17f8a6f0be61264538c5250be129be2f584970a6129b63f187dd130129ae2c385f294d3161c2a0453b83f214ea533c439087e14ea499c32f065a04844994a658ae21502531c9810bd129861b28a5f8b4a17fa52ec4c507d2296426b4a5b820a12a252cc4390866103a1bfc38106fe02a252bc3bb081d29561b288be94a70114023855e94a31da4467873a949f0edc1dc840e92130b7c4844a4d80820562525c45708a2179a524c4890955291e21284d6948b118c2e94a438ade14da520c105147f137425c4a3d83d228ee1368280947309b40e84a3783a607a40fb88a90032037451ac16d02f928ce1718a3180da0992517c5690ab128b603e818294571bac306800694531ba434c4a2781d206ca512c10f0281288e03782649443118c2e84a1f820e0502313c6e90c4d287622084d691c7238c04a4a1b8cea0b0a4f9c9f3060528661a08312942f0d743f94a158d621082509c1dd049d28461068332941f0bb41914a0d88ca1002505c0dd028928260748144940f03dc0788018940b01bc20a4a03878628042a8854d0432169c4524a018a3a147c45249ff87d2155a4fec10b020e22ba4fdc1dd115126f61e089bc93f3118c20149f7893e17cc1dd85870a7d27d618289f38bde126a4f8c58f137127be108855093db083412649eb821e0c824f4c37d13cf05ac1ad49e587c215424f1c2d9059202a24f0c4a508012276160889d0129184e30989df8c5e02524eec3e113b7145c2a649d981120a224ebc0950d661bac31649d5845a0cb24e9c489093527460fe83410615273e1018310939b10f429f49cb8ac614e24e4c4630a05271e1ef8556938b04ac19849c38d5610824e0c3ed099e12ea4dfc489093126f628b852c9377049425d49b9878214ca4dbc20d049126d6024824e936706bc09f49b18a6217ac24e49af878224124d6c3c1093d26ae1b2832c93530eec24f49a780b205124d2c5730a71268e092833f065d268606e8182933f02240c1499d81d212724cdc0e9060926662ba85e88d5b0894196461b8842186c356499781120a2a4cac0590281264e1ea853c932317441fd85a507be15824c7c46308012636092833093170fa42b2855c9313159c12f4987842e09220b8c35b032e05c24c2c2170495260e0748306930310fc213497f81ae05c24bec343061525ee31986e30d1925e62c785f48c73001c077860d0dd618e24bbc20503e200624bac36b072525ce1ae85f692e30b3c05444b389661042168c2e505a202a2353c3cd0d4e1bac34a460f8c1e1a9c210496f8b5a138c301496d8a2e14ba4b5c6ed0c2125a61f7856d07d5259e1b585ad1121259622884570bc5258e1db853e92c302bc05683968b0b15fc2c2852c8337066c27a495f891212a24aec3ff01620fea4adc0e912b30c0c2f7849c92af131c0ad495584d6251a166c2cd07460aa413249538b5a17324a8c3e9097d253e136835a929b1aa4210494b83fa0c3a4a4c16b0345250e0b58173128602a2320c6410c1e19fc1b1494782d602a24a2c385065d250e163828092831084310c6210d61243e1bd890e927f138c300493d858e02a249dc22907060caa49cc47b098e145249bc2650396099a49ac379065d24ce11480a892630d7439c492f84da0a0a496c35d0f3924ae16b81f904cd24a60f68262924f07bc188492583de0c2a491c1f505ae099a490c22d04c5247e32386a18dc61a8248ec3e90975246e0fa830a9233089419849178a2e14c248ac01912270edc1dc84149223108c3fe845108a60f74209490f86fa02a2486c2250655242e2288453082d242616680a8920f07ac1854431882e105421883dc920b122424e49038b3a0b6c23d86050bd124061f4855c8c971bb432548ff81e60c3247ec2d303ea0d0412e48fb91f60b4c16b87ee91f71e14170879a91f307e42b982608cdb1bb433648f7868e0b4c12e48f583ea1e5a479c345068e1e8a400c801003123c623d841691df1c1c41980a88cdf1b8c33748ed898e0582475c7b50ade1ee2474c343068a1d92473c573068a07f413146698dc619a2472c0950842238e31786ed0d51238608280da91bf159c2ac48dd832e036409748db857623662d685ce91af138c27f48d589ba17f2469c22d0ab9234610b854e919f135421345d783fa0c2a2eac2b10bae175412481d30a71233604a805d0c5a1bac31148cb8a9e17b419148c98d4a231e04a86210c6d231603e80c29187073c11e48c185b60e9a45fc217063d22f61dd849c9177167410185389173077418048b7891217c245ac1af072922ce07c830c916301f414548af800e025430888ad8dda18ba30bc0070c2e1852455c2ed060522a61768304914f037418848a5800e228e21086150dd21aaa450c3470755227e04a82c3113b18b43758674913707d4101857891330d4c14348978ad608b4132489587821262449c62f0c62184c30b86110c8a001c10781149123085c2a7888f8bda0c7a446c10f0955222e10d85af0a9d222625485ef0641) (ReplayFast.packedGroup 6 0x9dc2f9858f1217258c40648ed898e0e7c1cd88ed121e1154228851291db010c02088ec8d4f1a9c48582cd07460e9c1a3850b0a0a2aa4263813507e21d643a0874514a21d7417685f70be6163c3aa8abf0ea22b4425b8105029a0c8c20b82170aca1d5a568c3df07d21d5c567c2170b5a154a563c6ff0e0a233a55fc2ed157d242e35383a70a160e8c1a38505059a242c561c7c30f92233a485caa7098e0bb45618453108e1dbc42785f30b1e20fc4858049029a2b1c1dd840f0aca210c10b85ad0496153c5428acd8bd6126a563c453137e12dc41b490b898e255c48581050aca0c8c10b884295870bb4263813507e22a8446783b7075a0ee43b484110bee05342f984b70b1e201455fc9bf13a603ac07182ff0c192a8640a88ce8d4f131c17c86a715422af4007804300120104081815a957b2aa44874aa189aa2a84558c6ff0e0a109a557c6650cbf1bb432f44bd87d212f2550c6a7098e243c3e482ed11f217cc06e81790b0e2a841824aa98846136a47cc36508aa11443e4851305da0c841ce88c5820a0572353c47d00d62a4a14ec699059a0fc414e88c50f0e1e343c1879b0e3603a4454849b093e122c01485f30a56162c2c986a70841231653382f9118a0b4c1a68ac4918b299c46282f907460d345548041008a1be447c8a750e19231626c82f905b201f455888c494cf2a5c1b28903121e1c0c37e870b0e221be4377871505da0c7c19080e913ea127c2ff8029037a17cc2e285b10a0606b44fe490389b20b64557429d89b21a6416683f1026a240c3c387830f2a1e6c1768a67157a0ac45618ac70ebe0ba455f829d14ea1e4c1ad8797098a2a940ba8323049a2b2e0828ac98092056a563c347158b181c1d24ac385621e1c09a83f105be1d7c55f8a750f261e5c552824903a62a144fb4abd8f2a1e6c1768a6715752a96106821713161e62546c5650a6d299e1b28aa5063e1e4c3cf820d0bfe17cc2d6858f0f32262c3cb49038d320b345338903157a0b4c1648a97148e1364546804115812a361588a97151a04d41f88ac300861bf402386f90de62afc38484c502b6104406e89a895872a5c52384d91583281c0544abf93a62afc542824e957f29d417689bf13a617cc01080e3150a1832503c16b06b609b413a8a0702f52af634c82cd14ce2aee30383a695730ad415e837712f725ec04a46338dc618ca55bc4a50aa12a36219848694cf240c533839b151a010c020816102b2131406e8ab393a61c22533c903151a010448184d9152e2a34021870b154e056c26287090e2a138c54a490389b20b64035807d118b030c21984d6859b0be448182cd14ce0b6c462804115662ac416d8aa8956301b45584ab392060b3453388c500822a5c559890e956b06f401489fc9567240c1668a6709b20b6c557c07d154e05ec551889894cf1e0c38d80e91152074c24f83bb0be6161c29587970ade1502462c903059a2a5c26c82f905b623145338aaf15630d341d14aaf89b2231416d8575155201143778261155b03a4555c1d313e92aa626c8a9f154f03740bc89f503a629ee535828a94cf0b6c533890f0df21bbc37980e91152074c0ee870d093e16742b78a7a94cf15d448780450df21bbc13080e9128f074c45448c585b62312166c903059a251c3c14a5d83ba1e5a4a3c4d7087e10e453a8a430f2d0b3648182cd008201ac54682db129d176653d849e859b240c1f882cd0bb21e0c3af82ed14ba251c3c94a1d943a05ea52ec2ed098a29743cc821714ea0c8c3cb81050ade056c06e88a903a6299c26b49478f0e170c4a34aa586ca24fc3cf45d992060b3426c82db0bb22a9402186f90de6056c06e81791152074c0ee828b0b3a1c32552c2db09b22314546894f948e136454f80f102ea03dc4a78018953f2a7c551c43f09ad2a860e9828a951b2a5c4874a5d8ad22972488c2ed117d176648184d905b6231454b85c307e2131448883a7074605542ec86fd0df21c241768947891217cc2f885811519176626c88c5128e176454fca9709b2135c220817b153b25541434947952e291c26c84d7086610e4462894707de104a4a3c59f0882178c0bd85bb128d2a5e21184d692232a5448787150e16138c38448c588fe2312166ca4709b20b842ba834704ca099c49b820d008a0b341d1836512221e0c495c2ed063d24462ba892b03ee244400c80f102b2067406c80a9151301f40bd490385f2181423d8a9105b62a244818a9f098e2a74289806b09ba2a5a54fc2f9069a0b6c30283aa953b0b6c23d8605098e144c26e8a93152f0e9c54ac3650c021c544874a9381861104549490385f2181454482db08f615d42f48a95120601043028a969537293c5314a97921e0e9a481c60508f60b6c17c8a890aea240c54b800d14c52a5e23d85750bd210fc1ee8a9708252a66074871687bb0edc1ee4a978772298a54ac43f00da030c549c07d09b52a463c78789119e1cf2547c365074d2a3624489bf0be2126c217852501d6165c1e68a290da92a2e0ee896c951311ec16d8455149615d41d58513098e0d32543c2ed117129e6074849a94db03a44e9469994f21d943df82f9069229d42f987eb14da03a439080e301d6037417687db07e22a14306849909121f9c2628699041a085c4c587ec8d330c8c12581050092057a306c497085e17c41e685810d2e1a5434c86ed0dd6)) (q (ReplayFast.packedGroup 6 0x9e411b8adb14cf15842bd48f98be61fe422382ed026a0d9447c8321063e17fc30084c3042617140c88837137e044425283c30802224c02b8094949f0e8c1d5850911f1228e55386a714d6293c1d383a31542142c2848505068e233c3b4881d0be6163c40688a302ee0d6c13c89629147164c2c587fb07720eb40bd8287051605ac13581d3015227d454980eb01c601240a6824b049e12dc10785c7100a001c2fe84e91145293e527890e8d4f1a9c37fc6ff0e0a233c37846a785b618141d383650d4e2af43ae84810bfe17cc2d285870bc91a9e16d8605154e29ac16d83a70d4e01f4487845708a2179250ec6210fba1f8c467874292071bec3ee81d313ea03740bd816d12ee1fac1e088e394de1262310c25b11c61e0c31087950f061c6c074849f077622a40e9878b14ea1e5c24d85f30b0e15042448793091612342f584cf0f3e240c3af8059132a299c082879b131e0f7c25d4903877a1e343c385710ace1e6c3cc8a030b5a153c1fa85ff063a0502310c7950f1629d43cb82ed0f1a1e1c3c2879f0be6188415889030f36118c4e485930b1613f42e8818b09c216942d685fb0b6210843cc831f0d52083437685610ab218bc1ef8567012a100402b875e9207136437a8a9705c20b443af816b14ce037450e46218f2a1e7c2f98785026a1e2c53a879705da1bd43c68787152e26443af89030c0e1e6c1d384631392164c2c5890f09fa062c05584e103661084310865a92071e2c3ca8ac10be6161c09a8a750f2e0bb42e18a6701c62a1456289030f32158c29b4903920622fa562c43909ad2b0624489bf09c60fca533c58714ea1e5c3c687871152126c24f81d303b607542f5848d09160eec1de80070a82187c2b186930f321ac410b854f0afe10824c8c34707560e8c3038365121e15c418f8069041a09924a7cae10129240e1b9837115bd194e07185f30bee162c17f84210d561aa437486ed0c2a194c0038a27041e015c12543f389fa0fcc25348e384b6238c17c894f05b60b4c4818a67069a0b6c562490385b60ac44818045008e1c2c380871108c617442d285610e1e16b438a490385b20b2426c8a97148e240c560494f84b6238c4a784cf1322010c02386ef01d2126c24484bb0e11264626c8aa7148e0be44818a9f00fa0e8c0bd834d09ae05b451e843f132e07dc00c494f91c6096c4a789910df1293610781c89323253c4c8834714ea1c3426c8aa7008601040ad84c90de60bb42f98587149a2aec023804506ca22fc38a870f15d317fc573c5a50ac12936250870105da04d426c8a470b861c5452685630e1e22fc1b9837109ae265c0e989f501c62b7a526c4a10e02011c022800905da29341b9837115b6074c4fa80e315be15743874adf842e0c8c4c2824900ae045c16286470dc619e256dc99707b21502526c047008a22fc2ff870f0b4a156a4a7c4d9154e291c481894f00fa135c0bd843302da2a4c02f843f003209b41434903952e240c487499189b22a9c1768a9707460d941be837b12060c8405481051499238e12d87db0fc21bec3df87df0fd2264439080e9135a22a424d849f0fd6074c2f5848909160eec1de83c30be61f9c2c3854115b60ac4471876500b226540ea8a09049a06b456ec21313f9238e3f087db11f6159c4e4858b0fda069c0d684211116238a56dc4d9152e291c553828b050601f40bb808304d609b400c80a90252036a4c8c7e905da1f843ed84d9152e291c56d87ef08c629d427e87eb15ba0ac42e985d10b16164c56f87650fe613842d685fb08421fb418f86ab041a083c37489910c2a1b2c1e180070a422b9624685f095c702540d98ae18c5a1bac3284adf8b4a1bec16382d50152281c1b287f3063e16b410688df0fd92b7626c86fb148e2a9c5358ad895b7136417686fb152e291c2e18adb11f60b7416587650152281c53a83650fd622fc18f87f30fda08342ff85630b4a156256dc4d9154e29d43f5859d09b21bec5238ad9953e01f456bc17b051605b44bb4ad38b3a14ea527c07d0d4f22640bd46998fe6182c2ff85a50bc10b362b8829d94ea1faa12dc699059a0a74353825b0f121e3c4678a4e84b7096c527ca4f0e2e1d643a2874b0e762afe074894193ea126c0ed81d5091a122c00385f30c3e162c2c98940949f1c5c3ac80e913ea127c0e983bb0be6161c2c78a4f0ea9096e561825b05a62afc56a82d3157e2b4617c8506957f1cac55f80e90982274c41b450785b20b24054890f02d60d6c13a88cf02f60054006810084b72b1c17c825b069a0eac1d185090a0e2afe176872b0ede03a453688a9106e0774569883e8a0f243c03e8506952329ac1434507954e05ec535889884b7141c12d4a4f8ae61502283c45108a6211c39580e90936127c24483bb0be620dc2c784c1107e15cc207425b9522141c48783a70746142c46783b70772293c12d8410952311f454845078a0e14241d3890f152301b454946a78d4e2a42476c78f0f12233a353c8ed059a04d426386a705a62b5c16c82c907e21d6437887410e8a1cec054875d0bee17cc2c78abf0ea2048c2798ad1096d23b61668135098e1a9c16988ed15af0fc43fc88470f921dbc17685f70be6163c41f8ad3157e20da569c45308aa12dc0828323041a085c4c5884291db0b3435382c905b223b45698ad58dfe233a569c0a9140e05ac40a835b04e6) (ReplayFast.packedGroup 6 0x2626106823f026a097412f804900de0b343ef8a750fde1fac23189c9131213f4200818b0fda1524445854b0ba202cc16081b30cf319e4371865689b70d943f187dd1552137426d4aa98a1e05544f0c183119f0224213450782061fa41b282ed0df61f7418f8321146e083412e804900de1f7c0a684db8c021fca0a6c4dd0a1e1444261845913c21f9a081c14d02061e1439e878f0f12233c26d8aa9156a141c3af82e10c0d2ad63c78789119e2aa426d86070dea1e3c1d082d102422512554c3790f1e1e2450e89c10ebe233c38d8a7303ba1e5c0e980e90f1e1bd43c4878d0f0e135c2148439087e15044e98793157a17cc2c5857f0f3615bc2b1879f153f133c1f68a518bfa291e26e84b493830cec1d144db86f2136c3af833b0749136e26d827b0f1e1e2446785078e3629cc0ee879703a603a43c786f50f121e343c384d7085210e421f854113a61e4c55e85f30b161e6c168856f0ac604b44e044db86f20e9a13dc379067a0e92081c14d04f6040c28344d9825a0cba081ca4702060b6c16984db08522aa426c87450e961d64528871701d22a7a081ca4705b20b2455482f9067a040c1bc80a902420cf41974a7b887e11041434a47943a136c21f84410516074c5398716943b0cf4310c3790745040e00780430012010408181588a0f1d0c13dc14d0c42287413d82db05a60de41588507108e1dbc52387f9088e0cf41d285090be6164c2c585f714f62af254bc125096d29ee06e82ff136a058a283cad504f6141c19e8ad08a0f09ec16482d906f20be41d285090a0a2a5c04f8a7b0a0d2a5e0548043008a0caa53dc121034605d40ae427b86f20e9c1d1860506760cf413d8a47888e1fe4423872b157e1dba13dca4701d227d40e9827b14f529de2c98abc84f705dc0e9835b119e294413d890b83ba242a523c725119d287653b8620934b25dc3f5498180de058a285c5e10a16178a310c14d134a28743108ab505920b6454b80a905a6291c0b589e9130209cc13a84d702f610a421c80dd0a7e29f43bb880b107a2a7e54f85f28c4326940a68621156b01140218379066518864d2862102992a9e0748302953f162c55e4a1d934a28740a64a93886610fc2f24a1d86f2135c21f8a1d00860114388832b05b60cf44cb8aad0ddd29ce07489f4943b135c220843f08722a5c31082db05a60b2416c877b015205ac4f4817b04e6037429f89f51407077443b462186f2135c21f82f9132e074c1d1833b0c4203744fa462189ae110421f8287132e07342198a47153e2b5c310820a934b1fcc50187e9148e287426b84390882240e15885f30b1e1fac2c585930b0e17dc37d87e10fb6240c3ef89a50eca2af406e82ff02f6093c0b6804912ee00fc1448a6384da0062481c2b10b861f843ed8463120613f42e882890a82139c27085ad0b6209ac21087ed0d52159c37682eb0c5e02ac04a4a1d94061bec2f9858f0fd6161c5238aa715b11886310828a9407053430587ef0df62a5c2fb85f30b0e280c3ef8a1d11f60b74165876501520e140b584d706b610e4139853f0fd607744fa82fd14e5287654b8a4709ae10cc2208a630bca0a1c2b482a70b81280e3f487f3029a1fbc37d8a97148e0be456087e7140623ec16e82cb015204b41c2832f140e0d42501c5f30b0e135c2208903132d1bfe2ce85408c4300bc549414d829a1cf40a6878f0f12233c3104637800e187c34986b10d9e1084290848b0be1096e1768365121e18dc190831f0bfe02ac074829913ea2ad424f414d8c421a9c0a6825b0c42287437f82f90e2e1d2407489f5093e074c1dd83c10be61d542c3854114061d6416d8ac2940703a44fa81d3093e0eec1e087550b0e15041de849b091612342f580290e961d1455482ed0b162af42108a510d561aa42b386e90dda1d5c30a868b1116280c00383f5043228240a0831f0a9e061c2d68376958718142b888a3869a0eaa37fc6ff10421fdc46746ff8dfe1154229872b01d227d424d849f03a61224246848b07760f042f98837107e161c2a088a312c7041425f48a3878220fc1de87f9088e26540a0876f07ea15c42b388471406210a37fc8cf0e4a03a4454849f03a60f042f9880d0b0e258a0a6c621029a1a9e5618740829b188412d814d10421fdc4678748829b2874310825b0dfe1a9c45187590eba1d2c3a28aa9026a17dc2f9858b0b26053415882d305920b6439d80a915422af43a880dd05fe130c0918ac9049d053609a8aa90e8a1d2c2f9858b0b2618dc2c787550b0e17dc3a383a70746142c2848505068e1cec5508751029a2b84143828b04d625dc054816f023e068a0a6c14d15c3110426d414d8186053425c4abd93ea126c0ed81d5091a122c4524aa1949e0ad415e85c70bfa23e627784e911c918de1768365121e0c842ff8601015616c40c880950c6e18c434986e90d621914210848b09d2126c07181169147228c16982b10d4e0bb409a88f908ae115422384530ff21dbc2fb8a4f106e130c25b810506462a16106821714cf15844214a4f891226fc4e983c301c60bfc127824900ae0fd410984ab0226224e449809491f30b6416482d314d602a4487816b140e0d6c1db80170772205413985bf046e17cc2c7880d14ce1502451caa70d4e228c22b87fd014e114c423884f0be6161c2c7883f149e0d1c3b788f915ae05dc041835b04da))) (q (q (ReplayFast.packedGroup 6 0xa7614e814d0182040c17c83790ca60e8c392833b01d21da44fa8a6b095d0a7614e87c9029a1cac08180e911521a660e984530ffa115424d84890be620dc2c38283051609b4041801902da05f406a84be8a8f1844003429d829a0304081829c89b7018412e429d85f2136c1d1829d0a8e0d3214ec2f90f861c7c556829c8a8f0be42a38015001a1c94080818302fa29cc03e816b03a602a41358a6b0505151e17c8a370539136e34c890e829b0304081814d09b628743e444db8ffa114422a84db0a22143430284c70986213c4238821106e25542a38365074605540c1817d010605b400c826d14d60a0c0e9897713e220fa2a3c76f09120bb42f888470ff2114c22b831f064222fc2ff820d041e210c2d4855b0afa148c29086cf0d26187c2a3495588aa114426d850d0a22181442384c71042213c261883705da1ff41a38a3707460d9418f83210c0217fc10684a50b5a097c12e88430ace012441f894787820ffa26dc2ed1076136c4a383470ede2aec229845706ca0c7c45f820d14cd251e30383aa89b70bb422987fd08aa136c3b78a75107e16744b2856f0ac62084421884f158222fc10b883706ca0c8c1d18105096e05540c1817d010605b400c8977125d136e17687fd068e28dc1d18365063e083412f857114ea20fa0a6c0c1143a053216ec5ad0bfd05360608103029a0e9c1d1834705ba181426d490b876a17c2467c3730642064430044db85f229ac4f0800d002e1f0c40e8769119e12bc45480dd02fa05ac054826b0506082c29182ed102a1da414688a901c603ac06e87fb075a04d418085f30b26162c26d860d093217ac24584210d561ac437486930c2a19cc003890384d2293226dc2ed0ed220543fd83ad001a109409a83f1154212140398805098614340ad84dd020a17f426d8322919f01f4516848305151b7608284ba85bb03040a683a3068e0e9c09a810305f2181c4a383b7001a005c40487c3103a1da417685f30b0e0b7425789f501ba038c0be816b015209ac141820b0dba0dcc4678a430fed233e14683b90b862b0456f88110b76158c2ab46dd863e17fc26dc20d0b4a0aba257c1d312150b7603e8a2d05160374555414d82060534060427782aa143a0a6c90f00fa28b40bf80dd01e222642c3807d1312074c26d83050f8617b44bb852f0fa103063a187dd029a1b743f181030df609dc467817f02d60b2c17c82dd12061fa42578609018112be05482c7053e0d4419640c185aa03041a885110a2a13dc257832e85bb1f8c37d827702061f74467817f02d60b2c3f7842702da0ac41ac860912061fa416e8459086a174c4ec858f1349240e3f981030fba1f8c37d8277119e05fc1ac816b05961fbc213818301ba240c4fa843b03a6276236ec74304ee0a840a686fb0fc6040c1c280a9017a060c06e8aab0db9250e2f6852e84ef09dc37d87e30fba040c17c87430ca70a7446786528d3301f44c48653830605fc01c816d020109de3a182770fde1bec3f187dd020627843298a7e84ef1bec3f187dd0206251c3a1414d8e861efc0a6872101d21f8c3ee81030d32233c37d87e30fba0be40c1817f02d605b40808039007622a413b828904d602a421380c1088909de37d87e30fba09dc32987eb03ba1d9416a89428dbb1f8c37d82cb0fde1f843ed85f30b0e162c2c98289157a09ac3b282d501511a6639080e90df61f8c3ee810305f222a40e9829d853a233c4aa818302fe05b40808427005a10d4061414d8f7e05343ee87e3119e1f8c37d86990fba281c16587ef0206060c0bf80dd06b21fcc3048427149e1fa448186dd08760a22527c7e31152074c144843505bb145428884c309ed0b2e16e82cb0151251e4a389e09477001c290861f0d261b3a4f0c9e1119e2a740bf49e180fa28b414380f101ee298a34cc2ed0df61f8c3ee810313c228ec0e986990609278637d87dd0206278251dc8cf12ab05fc4aa828093c301f451680dd01e203dc454801903a628ea4a3c59f084d1b760e988a90d3303744f0429d932e109a0a6c14d0f7e040c15086fb0fc61f7414e80a900fa0b54516817f0eca03741a988a903a6077414487eb0ca71684213429d8332233c0bf414d8f7e053430583650f7e18242e187f309f204d417687e10fb6040c18f83210c0217fc2f9810509ba064414c857f059a0a743b288bf041e16e436f86e10dd21b8c30a86450d86151c27881170836038c55e454793a6044407580068a0f10842dc86a90dda1b72166c4c708f6143214ec29d098612e214ec5a5041a1bec3f187dd0fce0fac24485f10a8e1fb42b5855a829b0b343b28365026a0bb43f087db02060a7418f83210fe617dc30084dd0a1e131c26187df0fce05341228a4e853b0b343b2836505da1f843ed87e9117e0c7c3f6820d0fe618042ff84e109c6139c2f987e70afe0a743f785930b8a163c55e85030fd603ac329898b0fbd0a762f985870d32158c14e44db80fa28b44c4848381ba251a166c1030a0e136c1b282ed0fd20c7c10685070df61f740818a371312022403e8083059a1fbc3f986010bfe138c2f985ad0fce161c2c787ed0fd6159c4c58ada859b0d94176831f041a1bec3f18103059a09840a9806f02fa120c0b585e7055a02a24c4c17f06a60a02283c3650a0e0bb437d87dd063e0c84082898903a607a40fb88a900320374554c16d01b5) (ReplayFast.packedGroup 6 0x25de1ef84b692d3005400b86c492bb0aec1cb4955802e0054369494d80b2263a3eec0170fb9244e109891292671b0c2784913841e27f2473c3c3093d237622588c907cd233e29e853908760f62461c07d050109561068323020a056c12a815c915b0eb434988ae912709b40f4822503a120761bc833d0746278c090832e90330b4c1a383a2902b0b6c30283a690230d4c1cf8286896712cc286447f80d611fc061480d85de0bc430b480982d60e141ad42c985920b643fe463189c2138c50a861b0c62187c402c51b0be120063bb858f0ef51ff648789e701511fee17683208fef20cc136800d0fbb005437147c384d609b421380a88f4f00dc04547899456185c32e89c30b2a07923b4c2870502167400b800d04151d1e3f1800d0fc609b400a86ea80331c4400c47258e161da2383c7130e8d1bc637787248ddb1be437646eb8df61baa374c6f70dd11b8e38388008dc31c2437146d78e1e1b82369c6f10dad1b3638686d28d971c5436646c98de61b2a362c6f50d911af638086c48c2b114c30a46938e061a4a1dcc04707710eb637e83ac8b8301142e043ef88a60fba1f5c45307d50fb622983ec884f1c1435e43e788960f9a1f2c44b07c90f8e22583e287cf0ec41f343e587620f921f1c3b107c5005e00b8426801b00342134015802a109a00cc81500311da640480188e8f206400c47258e4a0062376c7c300311bae3ee80188dd31e9c00c46e3900a0062370c81100311b5e3a380188da7203400c46cd903a0062365c76900311b263c480188d8b1fdc00c46bd8ffa0062349c7fb00310ee61dc8018875b0eb400c4425884a00621dbc3b70031187e349861e8d231a4c34846898d261a2232dc6930cb5193e349864e8c931a4c32446298d2618a2210c6c5084102563628094800f1b1400346598d8a1962351c6c50d45186637186188d771b8c37046b98dc61b5a33ec6e90cf9125637484948ccf1ba433346618dd21982322c6e90c8918f6374863c8d3f1ba434f46358dda18d2358c6ed1299151e37685468d5f1bb436946978dda1a5a340c6ed0d0118ee376863a8c5b1bac31646ab8dd61af2290c6cd0a4119f636585208c6b1b2429044958d721252318c6bb09291086357842085ef19f417b40958c6a0252316c62d012918763188094800f187400346198c32001a30fc61f000d1aa615d8ab88d330cfc499467394962a6a283c44f0a0d18de1da8a008863244c218462f8aea28ca29dc5670a7518561dc89688c2301bc473449587661252290c3b50a4111b6224846c879b0ebc1e645b9889e16e2278c44d09e10f3e1d783ce87970ebc1e5446b889211aa237c44908dd0f661db83d880e701040394071808201c2242c4510909121e22884868263010c098412f808604ba2e0c2a3118508ee022823a8473011411c4237808a08da11ec045047913d622a84f487b70edc1ed45bd88ae16f22dfc4570b7d13de22a84f687df0ee41f743eb87720faa257c4570b810fb61dc83ec8267010c0994075808201d2153c2a704e105d60ba897e833711540cd429d8086237212dc5ad029b145c2a740c1829a1d3412d80c106f20e8c19d83a7053a053439d875d0e2e03a43a58745062a12bc4aa8758895f1c5c074874b0e8a1d1c302849b13ea17cc24f848903a607742c3842f07761d44257875484b7053414e80c105f21d043a2874b0e2e0bb407488a904b60d3439d83a303b607541b2890f063e0c840558adc84b70bb40a6875d119e030414e87170c221d6407488a903a61d2c3a285f30936127c53e85870b26162c244848b07761d5412d84210a820e9c35485670c0e1bb43ab84f90d7e16b427885fc8c27122408784a88c2303a445481d30d561cec2f9849f0b0e0eec2958a650ea90a760608a1d029a030414e86728c1b0fa4502429d826a1d043a2874b05da233c30887590c261cec31780eb01c617dc2f982ff0b26162c2c7829d0c2a0dc42f884990c1a2a844bd8217041e28ea317c74b0e8a2502309c2ed068e0e8c1b2890f063e0c84034820d020a097424181588c230bb4467874b0e8a04d434c873b0d5603ac0718893074e184430287528c23038c07585c305da233c3a581350be629d42fb82ff12ee0dc42e1874b0c2618442fd84ff09fa10b405a8597012a22b436946118c261d543a587450bfa18dc27184e10eae1d442b1897b041a083c4c5855d000e1d241ef861f0c221a4c37686b10c5e108404a842f12b925ee19182490496045c05786470c6718cc04a46138eaa1d2c3a2857f0b0616042fe86370be2138c3ab84970ea2158c4bd820d041e262c2ae80070e920f7c30883ff00ae184a4bdc3230392045c4b5c00712d6190a4bbc6010bfe0c7c19088bf09c615fc10981170b72192434986e691270d94487831f064202ac10988928d571d2c3a288a903a607743aa859d0be6126c24f85eb077610bc2a08abd0ac615fc46887568d330bb41a383ab0c0a264453a87548ce705343ae46158bd6122c21086ab0d621ba434986150ce6001c10781c9052a09a231bc2170aa6153c12585eb09320fd4306429d863e22fc1078636829b053414e872b01d2040c34c89f492ab2554367858b14ed259617882ef03b6185a367c5ff0b9e0ad4367495581d216a424f85f3085e2af2367c5fd0b9e064c15e865392f60dd2257cabd0a8215fc2b78563153d)) (q (ReplayFast.packedGroup 6 0x31e6170834104bd31de16b89968237046c0ac4c7582fa05ec220808c98e7262c15589fe98e316740fc853898df02bc05885d298db02c4056850098d70f84253495b8782256a634c2ed0601319e16b85e098cb0bb44f54c63835a050a630c213041e22ba121c243028104be0cf812e98bf2f9c4ef4c5d8bde12aa62dc58d03ae229262cc58f0b9d315e0a08c5581c2039c2a34c5381c20502628cba30285313e5f38322989b085c625c36b125531261768393063e09041804c4786ca0e8a272c2b903620e6226fc4e509be2392622c307060203944064c4393be18742a3880d01be0c0a620c943060130fe2c78a8a987b07742994c3b83ba092261cc0dd060d30de2748ade986b0db41b788e4986716c42d488e492cb0c1c4b2830292a7118c4a94c31841a154a617c05708ce30aa616c0c7022930ae1f08400985316b44ed49dd8b5a2772613c0270c71309611983329847074c1884c2188c6140260fc4bb096a067c06a812e983b17242ff4c1b87c2154a60cc32d06ca180a605cc0b0a6d305e24484a6982b0db415b839695db16245764b2f965e277a609c105096d30462f5854c92ff11a44bf4c0f848e0512606c5ef16c5302e01e83d898130f842a64c07835e0e5a602c2df0755300e58a8360980317ec2804bff86d60b725fec36917f706a41ca4bf986460c7c30c818f0c8e045a5fbc0dd02c52fd6244848d0aa22fce2a3869d07c52fc6239844484e30a8c1384bef83c20c12138c1cf04e125c6171897097db0bb41b5832097d70f8c34f89c29193153c2a6821511920f8a20cc47b08312fa619c833089d7270c275861c8213043408488ae97cf0bcc17a854697cb043c1924be3842e09325f0c36b0c012f7e27185fc957b129c55e85fc97bb127c56a83bd11c92f6e16d83aa85570aac11b4bd984061bfa5ebc52d0bd612625eac203040e07cc5e84bd3840e1b125e8c73d13121b125e0c75701fa2f025e7c74101fa1bb25e6c0f506212f2e2348bc9835a140a5e3c48909c6126c254813709fd2f16288840b0a1d2f0e4068abb07252f063ab80f50dad2efe16c88b0977b123424e4bbb830e064427f4bb981ba2daa5dbc30905152ed60268140976703f407a86e297630a641498248975f079c1254bad8526141a5d5c995030e269a5afca2b16bd2ea6124820d06591a4e07a80fd0d252e9e4e1851b0c2d2e9616d80c097470c741264ba195f22e7e085813e973b185c341835e973710bc36c4b9985660db41c94b978106060a5cac569046615625c9c3c903be26c25c8c9df012a151c33d82c516a51b662cb84210db12e3e162824c971b02cc0a24b8b891612625c4c2b9170f06ac1cc4b7b80fa0cd41bf8b7a970b069c0858142970701641ff4b818b5217fa5bfc75301ea03f43924b7d80b210025bdc31304fa0e8a5bcc5930be52dde19a8b1f0616081c10181f30d8a03d439e4b758892113427e4b738272092a5b8c3b3075e12625b7c2030f052db658783cc96d7161c4d4853e96d3159429c4b67960a23925b2c62d0ceb19d41624b63863e244c1904b619456093c5afc65d03cd2d760d5861c957f2afc0a14b5b87c615425acc56f07b12d5e02681df049d2d56041803e96a7093c0de824c96a30a641264b4f8112111255fcabf04992d360418706969716442c4852b142a187c2468b4981c212725a3c5cf0ba60a644ebc9d708d52d164258017001a00543834b4381ba28023eec8330fb92d061dd853e967f11ec2884b3d85620e9a59dc105065d2ce61b9837113bd2cde19a830a966b063c09f4b3385de0bc40ed861715752cc61cc8b2f8d020d8a58ec05316392cb610681d30491293e2e98a4f08d2277a595c249003e0932594c0f501fa1bc22d5c5470c2e277c2d589c2964f093c09e8396964b0a4c2ff4b2380b2092a590c51f0aa12c7e19a830c963b06ac0a24b1b8892113c2e84b19809a051258bc2b5052e0a6c124852b0b9d2c560038686962711242268500962310bc24f4b0f809a00a41274b0d95aa18cc36189d309e12c2e01485470cc92c263008b0795aa13c2582c3b3075e127253fc56514fd2c0e35f84f0960306940c8813e95ff138c08c4af3835a2bca57ec48b09c2134a4b5c489091a25ac08c4afb93be26442a34af98312062c3004af7929e06e257ac44f089a17f2485c3b312152bce02982bd08d202e2527c5d30b9e117c5274af18b6217fa577c20106252bb62c889c295d70d942ff4ae18cce088a56fc5ad0bf92b760cb817e95b7035c0804ad98a0217243014ad78b1214642974ad58916126a568c331073a0cca564c5a90b12173a521c3d114852a361e88a8c958701f403847dd801a1f72560c3ab074a0e044f14abf841a04141994955801a255255ec3df0b4a155a55dc36d06de18724c7c7ad131d2ae60828140956b0cb4198819d01aa04c2555c7c9002e003400a86ec95430aa40e58238953f0aa411c4a9d84060c2a54dc55714ee157253fc3e91316155c53bc2ab0b7d29d61e0853094cf11642884a6388ca116c5024a4f8b521ac2525c3df07f528ee30e8a378d3e0f92519c217143b145c2a84a07878226c2502c4e109ce2392500c05313e306b40a249e780b2093a4f0c145027e014c4fe49a5809a092a069c48d020e034a4b4c00d12d12646246849a931f005c00a800d0dd1262607a830c92ff117c472497b89ba) (q (ReplayFast.packedGroup 6 0xaec127824912da30f42e985cf168e02c42d8836b15c22aea58ac85b162a221a58dc5470d6a11aa58acc3b1a2e0ac469e81ef03d2072c58a8b1b06ca0dac00b87d7065a0ccc1a88105029204940c1886709aa257c2718870963735041588d3d03a630ec0f7824f163609240dd839712c217fc2d885ad102e1eec6a1822311521fec07580e3030e31826a1c66b15f202526a0c2b11a7a07a43be4d3d987609b468b82890b0e221c69e877d127a28e40b5887f06b634fe2d68aea9a7b205c42485d30b9e16c42d6887f03a20834119824d16561f5c058836b063e0c941cb8be7030e277a61dc7f1162b00441368d171a2a06ec1c482c9147a0a040f7828103a60a1c2c3885b102e1eec43c877d0a5e30f42f688b907920c141b080e316292d1e30082bb072e30ec12785d3016a2be41fc842b09f62d1a4dac9b5018534ee68d87b89a730d746244d378f7621e44fd87d69473089c51c4801900234aa69ac1d31a4d34ce16482cb0eca1dec698c35d12f124f60088a3d05aa24f2297c2870502161c0e9852e94071dec50187b89a5f1ddc4b687789a5b34943f74d2985ba34a2695c35d0be934a63f989cd0f79349e3bb877d0ef632943bc4d259a4a1fb2626c8850f7231343f74d258f4630fc3f54d2390ea1edc4fd87d2989b21f462687d49a431dec3bf82dd0ef134560f88d150511347e68d87a10ec2261c3db4d199a320e5a68ec7b30fd2346e1ae83929a3306bc1c989310e39345e04480168ed30a1c2cf87689a2b168400b4d138f720b743db4d118f6a1f4443a8c4d0fd5343e1ae8306941b015c5064c8d81d22fbc64683049a13039c5c94cff81c2264267dc5c50b62140c27e81ad140933e627085fd0b8a13f25dbc0dd03a60c4a44cc30b061a03f467d87828f831f041c4878305b61f5c44c83a319fe1e841a085f30b0e33e45db818301122aaa5dbc173176d33e60be835b04da33e267fc6f901821f2a44cc78305b61f0437c87c9121e01f40bf88990b3e2aaa67ec3c1191d33e667c86ed179e03dc1a64cf981e203d41a647c199fe1f025b7c16b02f51f063e086050fae1f2c67e87a119f20eac1d3834306820d9438f87630fb217cc2c385ff0b4a179422c847b0f8a016420187830782273c3e847c18fb233f43d08cf90f821f443e3cb6f06211f0667e87d70f9e1f2c2fb85f319f20e243e387c10b2a16346848d049a1b020c1454d0b862607d43c14d0995fa135c0b2844102f5341e300829b0bf9341650a8d038d120d7a680c1d3176133fe16d878299fb1f5c1c481030f952d6629f853908722d6267cccf90f0533ee07a81ef0dd933e667c82db02f233ec143828b04da074c37680f101ea1c7c3d08a730f9533ee21f8aaa99f30e2407e87a10f96040c3eb4a3581e628d267bc6330c8e046267ac87b06d61f42679c35d188933c602c814299df076c0ea8616929f253c0da4a3983d228e2676c2ed042e0c8a675c59f168933a61a38ce780d20562318c90b0c61318e0298c6297eb0ecc5fa4ce580aa28325f5c3b117d525ae1d9896a81a703840694ce388a6115c2ad4631889a18c2367caf50d9d2bee5828afa97bb2c145ee4b4796362d1a642c44d16192fd62f58bf48b57113c2d54c33962632121dfc3af077d298e2268a6292ff113c6194449889225fa26fc44d09bd30361d98c0c89d7113427548f9889a23e2502c44d140912ce26084b280cf07fc0334beb889a2faa602c33b180931c62b18c7087970ebc1e541ed8ace07b263bc59f18ed31ce2b28c7281a70bd406944db85aa136a658c5731961290e2cd8a42965303e459449698f1e25a23d3c43d0f4d1856023861487df011c1f743ed808e0fb2670c18302fa020c0b686ca99ab213c0068cd499bf131c20c4cdd839e08e266dc2bb0491317e029804d18bd29d628b8a7499b303740af4cd788b2140a1e2c3c503c214c266ac84f002e00543654c1199922182243c3e1182212aa033c57307aa019c243854099a708b46674cd186f20cb226dc1f709b524062b6890097d7138c2708bea980b0e94602837e999f159c2ae4ccd8bd622f429e4c8d83b232321f5c04707d5332e1148383065933262d68bde998f04ac25f4cc588ca06c42814cc382da06024f2c51713c933062328402877f0efc1e288a4833b0cc40ce832c997f068425f4cbd8e721c741ae87209977066c25f4cb98eaa03f46554cb780860114198406185aa01840fb826680cf019c1ea8412996b08b4198413181b204c2659c36d0b6e17fa658c067195f07fc1334487886a121a656c4e30be613f42e28bde99571b3407a875499530d943004ca788760f7260cc4e304b616b41068c18994b163c4b64ca39672277c650c4e70c01049e093832e993f01bc133406d80da099a64ec1af134d04c60cb8130993708cc1984c9980e6058264bc15d005a0582018c03107b907b60ff81ed077215724aac74d12a927361ae82bb0725157e2b683e90abd0a9615282a903a1110e22189cc992b07cc1854c93868623fa121c243064532460ee82f101be0c12647c49d0bd614b2646c52b1696122c24e4c8b841a09725d3c519174d1a562d6854e879728ac34a83ca92430cfc4904c89867e04840b04c87867e058a642c2910a0613fc05b81930c39320e1e0895899030a4c147854e917317b445c4c7f860217b42984c7d83b2185a63dc5631175) (ReplayFast.packedGroup 6 0x41c08588470ff2111c4fe81d7172220fc02c856f104134a62238025165628045b24d278ff2111c191832518c60dc41b98ca318be2f9c12580250281022e42387e3194a2d1c69387ad0686027421188b319260c2c18680390116109c3c781cd050d349e3828d271065128e25185509a4f03043c74d2593de1f2468fc20d042e346c4214d1d818220ca68dc45308ae15824b1c45308aa258c19049ef8fc6346c3958d1d107627bc41b884f178e20ca4f7c7e31a361cac22984550942331c4198d1f0f5a0cd43c78a9d107e342442585f30b2a16344f780dd062634860f78201084d27be4238cff0ff2111c56a89ad0936229435888210bd61a742b483e313de210a68fc8330f1e1f8c423870505b603044254b3b967604fa68ec84708a22d1c22b8d169a372d1c423845108ae346c68bc6051a2d346e5a3884708a2115c68b883b067a176c42789351a3620da49ac33d024a24d268dcc47127d345e65285e49a2317cc4254ca585b61e3a63aca6b19d5313607c8310987f07741254c3d993a1caa61dc16d084d30e605380a506b60e1c19b891a98230cec3104b478b0e211c3c785f319d52a460638322939b0bd40838322930f115c2298556927b043c25f883690fb21d4608886a8ffb067466580a88eff16f4008800b015205ac63a45bd8b7a34dc00945bd802620046128a91147200441368d171a2a2b8400b84290b7a1e843d287b50ec21ee43d187bd0b3e27343b4836b051205ac15881d30c0217fc127817f1762258426a85f31a3a163450245bd83de0a0414481d1056210fc2cf820d0faa1dec44287ef06d6350439b80f90305004e1368d1715c2261c00941538efe1de446c877a80272b8413687fd0022345c00b8809139a16f40a9801310fa0d9468a893d187a30e45a3843f087210cc14481cb065a0ccc696857706a204940a883ef081e25cc61d4c39802209b468b8d1515c21ff4404893d002e27340098c3d056230e45014c3d8eee34cc3b04c3983a60a242c38d4d1a8a17d42e7835d0b5a1ef25a3cd27187a34b461c8b470f6930f669687b918730d7461c8182968f32943db4013802209b468b80170ffa20244e6887d06ca0a0453d81cb03de0cb4199801303052a2e4b987b88027002c009814902012736165859f050d21f668b826d0ffa202449e8ae1002234542de815310fa261e0f78a6b051121f64c38d2710fa161c14382b1139a1fb43f982dd0fdd27366a18d3a930f074c5018281187a27346a6487d9a4e261c6a1887710fa2a2c3dc415386f2054a4c3c7ed1a521fba3fec01715c200441368d171a2a261c1648a3d050e0a0453d85870b3e074c0f7818301ba1ff43ea8d4b0fa11ff669787fd11521ed23fec9fb12da1eda0a9c26d1a2e0044164828103de072c00b8287086a29ec005801307460abc3fe80c30306054c0804987802e09b468b898703d224f4144816b168d261e61f8d1704da2b8400b8987189a0ac41b287651a8e167c14481ef1a361d82626c26d147a0a1c2cf8d46987f261c00b801104da345c68a835b02d624f43b287630efe0dac61e82870502167c69a4c3d859634824c3c26d002208fc61e8c3f1a22261c1ad816b03a20b2c0f78c4c987f30f400b8ae104da345c68a82870502167c0e981ef0fde34c43dc4987987a08fc00b826d1a2e34541588c3f1a3e0a2421f859f030621f43ea80f91406261a68fc2b106ca2b840e981ef1a3e1fb44c387be9a3f08fc68f4c3f80220ac461e8017001609b468b8013187e0a240e981ef020235440bd816b059530fe15883650b3e1fbc43e87d50e6e085c6a04c3d847e30f461f4d11853e08ea61fc01104da345c68a8c3f1a9a351468881dd0f422ffc3de4d119a2221ea61fc26d1a2e34545708c3f050e161c69282bb1a56353a61fc26d1a2e345457082b11a9e354c3f58c3f0fd9354e5708d1704da34541588d4f0b8634c26a8c87d130e1f526a7c7b7130e1e826a6c1d305020b243f581dd0f45352e65287d2936f0ac44db4d4981f20c4a6a3c3651a4127366a289cd05ba1ef26a2c87503ba1eda6a1c3891a5227343db4d41872e0c9409d824c9a6f2b8453e8d0f900230945488a3904da345c68a87b5187b07bc188830b01f20d3a400cc2515222b841368d171a2a200468781d303ba1fac1ae8cf51879343e1368d171a2a2b846128d0f1a6e34c61ae8c690faa34c43e84d3784da345c68a8a910fd6343c69b87ee9a1f2a4451c82f915c2345c13680110ed20b2c00b816b0b3e0a240e9817b02fe03746878d3d82061f92400ca91147230941368d171a2a0be457087650ec60d744008769056225d43bf48019472200261ec28105620e4a612cc3d04da345c68a8a9115c230944b987ea984b30f41368809002230941658a9115c234dc4b987ee9a6f29f45704c3d84da20240088c250596345c68a823303a207bc57087b514fa1ee261dc7b518761ee2612c26d184a29ec00b4c25801609b411981d103de345c009817f030604041ab8233184a05241964a9184da345c0088ae105922a4261dc7af0b1e26e43d44b47887e05fa446c489111929065208600962b2dc4071854695c32b8458a8ceb11052c56570801104da345c68a8289050e07bc0f4877d11060b2c0b588091a6e03740bd4ae184da345c68a81bb18762c5451e82870502161c0e981ef10921eec43c88870efa))))) (q (q (q (ReplayFast.packedGroup 6 0x212c3fc84470be629cc24d858b19de122c4e145db8f5a176c3d6889b107e022c53e884a8bb7108c07a895485d317dc4254273852e092211dca1b04e61eb40b685db0f1e213c1c482730f5a212c382823b0562347211dc84b0be609cc3d682e90f920bb4425808b02da1e9c11f87f90e0a114c22380a7014a027422a85870b1e20fc32889630f86109c0dd81d11a3e08ec1918b2b049a0c7c5b48105104212fc02b8837167204442a349638712212c04180f703061a3e081883285d309cc3d6816d0bb60de417445db9096022c11f85c30e0a029c052809d0fc60bac69585870b1e20fc3c786510bb50ba6427884b062a022c0b687a7047e170c3fc8447014e02741c4833d074a0e8c30382b105d213e41978125106e258c42185ad05ba2b7c36785d1032613a42c9858b0842183c34786b306ea024414b8c1b08d5258e196820d046609342138049010603dc0b18509030509ce04587a701f208fc2e180a7013a0d5c4b1834307460c4c13982e892c7022c3f182bb0f4e03e41888d1703a61f2468f82489137273c3c747a7909617cc42587a701161e3c2c7883f0846258c32847a78f1e1cac0458423109e0d641ab889b0f5a08fc3d382b105762a1414187e30b0e25540b68083084e0e8c0e8834d062a08cc36785ad10851e9e425808b06b2027454d8289168e163c41f853f006e1e9c0b6842703760744106824d165601644108b69108620cc5fa8a78968f212c0458423109e1fe422385f50b9e16b42d88955108605b40418d1b084e08340dd82330492093459587c905f6014c4fe83229537022c42785c308a6108c2c385a30b9e16b44218d1b153608342b28b910499226e1ac8a1b02da226c18881731a22161c144878e950b0ac4140878e9437108c4aa40738116170c38280a5013a108c3e1808301fa0a2c4e785a2805705ec0158072930f138c4af496382da2552423c1550615114667789c2846f146c0e441cf839e08da17bc1050959022e22b8451168e211c04585df0bc6286c3c7884b0bee2d1c423845108ae022c2f182d70bbe18143f189630e56212c211835d0f5a2554692834f1066115c2288b47108e177c30287e30bc60b5c3b7884f05621fe4229844708aa0bdc41b8987108632cc5428105096a13044108059132a050c57c81ab16a62f6662a89de950b115422984be85ef0c5430287e306ba1eb416b876f0562114c22b8489150a208445d883f05ee155c42142f788a611445ab85170be22f64124824d03ae012417b8413019622f25ecc21119fe0bde3fc861905ed2a1602c824d041a338c42183e107fe0eec1e08bd9107d258e425845708a22d1c423808b0bbe178c15880a7014a02742118a850c0a1f8c427896305ce30ec3e4838712ea0d744aa87ad04e6313261dc45708a22d1c42385df0c0a1f8c04e85e3014e0b9c2fb842306ba1eb44aa83391a49258e22b8451168e211c4b185e297cb0f044df4a858f1e211c0458b4708a2115c2f185df05b6182a50dcca50c15226e690878e8117022c425483b9a420c42328c20503e2109a2edc2830516020c3e1408b8116176c4b987ac8bb7022c2ed87c9107619443c7483b86d6213a328c4230116226c2ed87c912aa30ec4e7883f0be620ec2ca86509077226c41d84230116211c2ed89551a4a286c300884e94371f241c484d114361dbc1a78a85106e13a44274a8588a6115422b84c3096e04145428324943715c42ba883f1042225441946518ff2111c3288093011e2f941cb884f0c0217fc0c8857f175a0c94307821714352f9657c884e8ca3108c4aa8d251a4e213c1cb87f9088e18042ff857f0c1e186c32886c309e234a4048829917ca06d2694c3970ff2111c28388e512c206ac395834517c61dba693c8470ff2111c42786010bfe15fc1498bad11ca186c15c80b7015e1b0c3b784f10aea30ac4104c3b8116176c1c480f901ea03f421381ef168e211c38280a5013a34943e1834f05ae0a0a2edc847113620ec5a38705014a0274228845508461e3c4aa8d2518760c2407a80fd0f860a0c14485db02f2144261dc3111a4a08040f7842702da30ec1ad832701b5349618680f501fa24942134c3d86720c3244dc89b109d30ee13c817a913713e40458389168e211c22884570c16226c2f24b65842e0c9244dc389014e02745b2883f0ae215bc2b1876f05ce208444d842312aa0c4406e80f918792d9615884230f1e0b5c3b785f712aa2d940d8839706ca0dac13987c91a2e1cac4538a0096cb0ac43fc8b65072e0db42f985950b1a281427f427384e607bc1008c3b06b5345e19c88b296cb1fe4223838d035e180449f85ff09c213ec2f985950b1a28144e18cb317620a6434f862707ce077c295824d07f6016a4b1c2d70f1d022e423808b0ede15c42b58575107e210c410884b0ede1f8c4b18832968707dc6864a1983ee00cc14549ef83ea28624b1c5f7078226b448b80dd05fe074c50c87ac81171f8c5a3884708a2115c0458d171075022e42589ef0f92213c692808b0e56349c08789ef0f92211c427808b0e56349c41b8b650bfe258c49587ad168616dc1498843049a15a45c8c05910412d0e08587f9088e317c12581d31a520c445a18b9096cb022c39589ef0f92213c693810b088e0dc4697824b0492014c5b24d2f909e349c1b8810b1a522e440d6805318a234b605b85029723) (ReplayFast.packedGroup 6 0x1f9401587e90fe6150c18a84fb07e213143f384e31a9a257c1f286a50d2224fc683818f06e913ee01587a30eca13ec3f487df0cd6175423285028cd700ac3f487f309ce13fa2eac02b0fd21d943ef87a30fe61f6c3f084fb062a1754319868d06ea1fc42f986010bfe140c2bf8a628bab1fa43ef87f30fb61f8469787eb09f6182c3f885f31a0e140c4e4858709c2116422d87ef0db2158c2da85df0bd217fc14b85d489f71fa43f98543062a04d427d83f1098a1f9c27184891a9a257c1f281870d4a1924616849a89f71fa42a1831509921f7c25084fb012202cc02b8a0d16a619ac12644fb8fd21f7c3f984c915f21f6c3f084a10a8606cc32a86570cb61a7c31983e70fe217cc68384e109f610041fd8051077a203450a85b50b0217fc2f88291052e12346778248805700ac351c91f0bee21c2335c22307ce1a8c335491f8f6601e61ae88708057150c01583f1098a01e43de87610f621ebc2718d4d09fe06a40d88d41173228ea03cc02b098a0fc42a18315026a2fec61c811500f217dc48f886697f7192c1ae8d4510cd247e2718d4d12be0f9448f80ce822b0dbc5fd40cf985a045406783029a9b138c60b4a3b889628ea6a5c93f1005351e3c98d4589c6350427f4d4385e204526a0c38d127d00ae0158d3b8e7e34de32885f70eb534d60eb86169a67187455d82b3072d346e50b80798bee216a015c02b18761ef2015c4c9024a00ac0aa80f101ee326c37489731a3900ae015815700f216f45e1cb2d0bee1e72596c92d0f0101e668884c9024a343c59685f70f76205c42487130e0e01e4054816b168a02140bd4079803602ac03c818309ae10e4219803f0186074c1588bc306012cb668884c9024a34c459686e9131e02143c0818302f610e41ab8359007e0ccc38281d3136d2cb66988d1109920494347835d0e0e2d1468d8083030605ec21c8357007e2cb41994d318ec20d743be4d2f83ba34a61e088e31359349e1e184989a4b06a427f402b8992049465b8331065e056411a8233005602a46888d2500be1ba41ae87069a4b0e1468880a900be17dc383402b813206640154d219a0e141c2fe4d1f82d632dc0548357046a0cb268dc5bd1a3a0ac415d8d1b1105347607880f70e0d346e2de8d110e0e020c0bd83590ed1345607880f70dc5344608e8aa89a1f08d4671c3830665066e09580db0336331a395c12b0e56036a258c3df096210040248158996b00ec29e4b91801a005c5c84ca589aa278a633c0f700be056a626c125152930ee3258c398bee221a612c56b18cd301607b8b5497eb0f4429e4b91802a1bc25c3c367056e0e4a5bdc00d002a005c3664b4784661572494c22512512b860ff8079007d01ae0358162958301ac0544a9b8576288254ac33f19692a162bf8bac943703c4375493192621c8230ac5610c2a156250bc7e506ba216a4bdc10512f5278e0068015002e1b823e0c7c10fa925d623684fc92e3005400b800d0dad258e06e8140927b0d74181490f820a050a484c18f028522be106889b86ca0caa427ca5d0ebd04be09784b49097161c29c47fd85760e62039c0730ff91dfe039877e8b7b01cc2de401380e6004a421c0731a1d20060398800907f01cc612483b80e624223b4c0730ed120de0398d14906701cc570482180e6301240ec07312e11fe60398b7a8fc701cc560400d80e6003200ac07300291f2603989e2859301cc164401780e6005a3d6c07310390dfe039837e8f4f01cc54a469980e61a62165c07305950b4603982d08f1f01cc48740a980e602a23b7c08b07cd1d3643f835d0fd91cae0cd84b88e0b02241408a7b0072060a347c92d0f090f5e2d0820507ae1502328c75b06ba1d0a325ca17110d168e07489b2888700dc22183d888af1e742ce888288ab191408c44538c96059a223c3c1133906fe55389830bde06fc24e802918860afc5c34427857e0e5a211c0b10ba10ba615f839880e701cc425409d8d120d82045c61f0d4901ce419808b013a1f8c03987050f1e0b4c06089d10f59022e41f8a7d011508ee16980c083c70cec19540a5800e198c0f1409d813a0ba411d883e813b0ba404585c30846168c1c4835d0f5a1e3c3a6807303ea1c14052809d179a0c4407e87c3187205cc14442e9871201cc38280a5013a17dc1ae87ad0f1e1d340fe89cf123603d407e87c3084e30e40b981d104a60a02039c0730edd08ee4bc808a814f06f445740738116212c17487c908a61f8c15d80730f5a0d744ba884e80e71e3c04e823f0116170c053845305d60ba4223823b014a108c690895500e60e1c1ad44538f1e114c223845710761eb2229c44708ae1eb469084530e0a027405287c3084603f44aa445388ae1eb417487c90476114c22a835b06ca347c18583250686041449e872a8bb703f4041818088af0ba43e482ed011608ec11f8453014e115422b8d1f064624ac427810506ca12fc1ad8837039e158442185ad15be12942a942e98846255417487e306f2111c11d8705014a02741ad85db0f5a1e3c3e180830476212c347817e8bb70ba42ed87e285d30ba404e823f0116170c053838905d60aec223884b08460d744aa878f0f5a345c690872b00e62a6c14145db888e1e3c6908b36888f111c211884b05d2176c11d835d12aa20cc081817c888f212c21185db12aa022c06280dd01e21cac4198b790116)) (q (ReplayFast.packedGroup 6 0x346a150c12502b9066e21783ca80f301e419c819b0f5d08e605b8500833701e468d4061802601840cd8239066501e603c82a108971d0c2a180f701e21bac009878485430ce403c82a10e7e0ce42a180f701e21ba40098780880b1eec59685f685430ce46bb897300f2150c68e80130f3901e603c82a1020a04944c387e6854301e40158135062a0a843f384e3185a257a150c7e1147e357211cc239014613d425c419b870a0e0c560815a80f301e4271848914b601e419c88070f76201c3be8135062a353422584e312be00ac49f83650336056c0248a110499066e1b782b907162f0c55d4079867235e40158339024a066c3b0854300c20a840ad8049112626ec1ef840500f21ee41c28333041a09342a885530562145c2d285e30f0216743da42a18056150c0308339024a1cac25d83df00f21ee40ad84071582101403286e9045e0ccc15082ad0bcd21f627084fe833735d40cd8543024a25cc0518385066608e4204c8330f39066e015854300c221f4032819b0e56049425d8ac1077208bc1528332833700ac2a180610e5604942048065033626ec1dc81cb070a0cca0cdc065024a00ac25d819b1581179e30585e69127101c4dd487d80561026092815a83370ee41178ce280f316b42a9820d05ba0d94199406187da26ea015c07910ba01e4015819b10fa21a424484c90eba018406e849a83d307a412e82c705aa02a2030c06f15c2047403086cb11261e7a030c12100de1c5419f84090f3e01840fb80a90452098a204c4090f3e07dc5aa4ae1867e056243ec4c507da049419f8cbe900f138c6b244fb90fa21da03cc07909f6066c19f880701e60aa4185480789f6066c03c833f029f053c18742a983d607ec392414f83ea1e520a5c0fb0e4901e627d802b10da066c3d982a9020a049408e81210296053c1f7885f0992214c244895f09de1d4c3f4807900cf1fa419f8315026a019c6bf872480cf1c2c403823f003632041b685fb00ce21ac28b85f10a9e0bbc1788d6e80cf0f545708067103a32c2640c839072a0e4c15880b31962253c435851719010aa61548d7d1afe1d4c6b9c0f71ae535fe44987949afb0cfc264806f02b135ee1b285fb18620caa6b7c5470cca0872154c33f098a24641f682a90ea635bc6b9c0f10e4935c619f8ce7130e0c4c6a2c1eb03f61b8a673c31312df07ac0fd86e089f713ec0cd890d867e22cc486493b9aca1d6a486c33f187a241c48f462f89c61e4a27dc02b0c5e13ec26e84e30fce049426283ed097d13ee31784fb020a04943f2895f0fcd13ee31784fb0e8522be25385eb0c0222bc2a844fb8c5e066c19f893b099201bc3008365121a13ec6b986ea927700ac26283ed03361d0c19f8cb71276268c1c280a91232339c6b78a1a8c5f35140cd833f005618bc0218125023a04840a784c910a2215c271860115be0d9442c8575103a099c49b86e30d3200d423f49458cf60b0a317cd45033600ac6b884c510a2215c3a7833f127625144778ce71a2a0894486862f06ca25bc42c4d719a8a1d3c01583ed1a8a066c264833f123234541544d459a8a13146bb8d7909c619ac6b84d798f6225cc4334d778e7e35d64b9875a9ae3066c037833f1ae235ce07881589ae3066c037833f1ae235b40ac4d71995224326b6cd1d01ee25cc3744d4580560fb426481251a8a35b26b7c0f7055135b60cd84c91952268a6b5c5ff196616cc5024cbf865e12fc1c284f48553049419f8cb7065e0cc4154815900d232fc0544d699a2e1d726b3c339187a03cc07d8725124a1e52550c339187a03cc07d86e3124a1e420cdc19b00560ce4186830b02962fa4550832e9acb35542fb4d638b3a3586165828a953f0cc454f832e9abf21fc3a685f699bb0a8c66e419b8056066c3f987e90fc204d46af87e709c635726afc7e1026a049426283ed1a8a357668384ff09fa2be46adc0b515c5066e0cd86a29ab325cc4384d5787260e5415c894e833734ec0158315026a066c3de8d570f6224fc61c87ae9aaf1eec09284c507da17dc6a28d558c020e3427f419b8336354e69885f70ef92f0e32280ce8337066c5e18d1a9aa30ec41d9880309c6129a6a7ca170bed2f0e61d8315026a2a8e4b988670d2330e449f419b9a3630ec4b9802b178613144168d2f10f20fb409280131a3a066c3838083040a060c6a7800d06662a8c34889d89a9f0d946a3c6011a8b137425f4d4197be15142f84c2d93a613fc27e8bbb185a02d4322865503653136056894e958301045604a89801e05b454480a898732dd41b784e313a6257c27f8c2d0362191455d4691854608e230ac2ad0c2906760f982070dd500ae015869103392fee3a789870ea126ae433898710b506760ce802b0672326c61e891f81e603ec3694691829630f2335c10512bd067668b802b833a00ac3a1426589221f9a015c19d0fd21fcc01582650fce138c19f822d066204144af87e484cb0cfc1168125138a326c27d86ea833b06743a9819d0056247c13284c9067e08b409289c519361c9427dc0f700c605620cec02b033a13ec3de45d581ee1ba227dc33f189a12443d8419d805606741328c4d0991124611689ab127d099619f822d00de15b413282b113560e4a0cec64b0056313419f822d099201bc2b68d4704ca0b1c16a855d008e067405443758bde1244181830103b6075431c402b8056) (ReplayFast.packedGroup 6 0x18744ef80c50c8a045c19085ed17ce12461e4853088630e5c124824f035206c4109861d0c4e016c00e8b92880f05440aa84c5080d10260418183158a00fa203c311080e10243c881ef15521b8a204c31104021e42203c3110812101c0f7843115521af2218c1d31a522aa4366440783a6101a20acb710a8e2f9c2468321018e126a204c31103a60804203c7971a521e2a1e5c79707821e2a1e2c02b04ca0aa60aa89cf0622081c0f9879302a205545f084dd097e0a8655483b884cb05543e687cb098a1f143e387d1044b308c69440cf8056033c27182250fda2f843e94225819e138c015834902a2055411287bf0fca1224300895f06322aa40a387eb0a2e17c2112c0cf005604d449f836b18721f2a067c02b02a2033c3f688630fa613141b583ed1a8d033e01580cf033a1f7c26287e6833b04d40ce84c50f9a04843b9419d8f8a1dac090c36b03d1033e015834902a205541f884c9019e1f94554814702421faa0a3c19d0621033e1f883ed0056033c0a3876306d6351a0a3c02b044a0dac0a34225805604d40a381e9842e22fc5b28891111e154417a8601089e16dc1d884e7022e190c3238be7029718cc15c8b2a828f1f2c3e881218782308c48b40cf939e0c4410381f30d8a32ec06d407991720c0418383c505de0bc431c406b86020c1c17782f1184d019e20383ec805700ac0338d690f79019e0158c3a80c30814602402b805601e43f4402b80c20cfc035804100d200ac116807280570184033833f0056033c079811d02b9033e015806100d601bc1f689bb0092019c2eb80cf10da214c412885f10d60f844a340cf80de01a40318041019e0cfc09086d7044a01ca090c4e3067e179c35e814b03d22462067c063067e1b8448c814719cd01ae0338061067e00ac132806b019e15b4469892103d607ec1dc40cf867e09944628409019e214c412885f10d6058c06e89ae819f0cfc204849102c603e43a8406b80d600ac030833f00ce099465b82a107de105409080cf10d621bc43682a90b5a0534106825d00e60b543ca40cf819e19ac27183cb067e3064403888287972b7c43b4121882a0cfc2ba8121086207ec13342a1867e049415089bb12320f2a0a5c0f90e9101ae1f6802b00c20cfc0338265137601ac4368853104a217c1f08a49020a057c48c814a80d700ac030833f07da26ec65b806700d6175c27d80cf0c2a19ae68b87568c2b1a4460c882a8baf0cfc2eb406b867e0994035812104ce24dc0fd896f0dae1a4435e426581e604740af412199122072035c33f0ae201ac43a886310ae20a427183c112be24140828cd880d715c419f806b019e09943a4833f190e03cc335812113ca207430a466b97d208344f24615841a09740e98a751a89099619f80f90e56057c0f4c1051ae1033e3a8833f01f21cac673406b8d462182033c061005601ac03388af019e1d4c116870b067e19ac643812103d235ca067c22d0e160cfc031806906620474090872501521854356406780d61ecc438885310da1fa4659835d1072018419f802b0ea620fc42f83ef0912099427780cf00ce2092067c4ef062a04d41f0893b1492012408280cf080235ec3238395016a18ca49dc3e102c2041425585ef17ee0c0a033c06f0cd60484385833f00ce35cc11281e983d21e52033c06f0cd6048419f872b00cd19ae19f816084cb0cfc2f3895f104a0414037815f1afe35ca035c061067e00ac03582650e861fb4030802b107e19ac3f3406b80c200ac03588af067e12446bc492992e61c1a035cd3b1252018419f802b196e0cfc6bc84e313561edc3dd85e70bee1ea4596806f1996004c395893b1ada048403580a8935735e4271833f1abe179c4c3806f127604144b989aa92770cfc48c893a930f25cc416493b8e5635b40af492980c200ac41f8d3a84cb22bc132466b89c61f94335833f09c6179c3ef806f02c1247e07b86ea918b08b42b381ed124122be116833f024a26ec4e28919192e0ee2449c0f10d9920fe19f82a101e220fa20ac06f067e15cc494841507aa245408e8160907f0cfc09282a11376246407b83b88e570474078815e8d47209c348c4e30bcf0f8417bc2f7115d112e1c180a880c301846b380610d461fa2204c339024a0a8425d8c9b01e60f2e07d83b880c3018403cc7e1005604d46ae84dd09c61f9c09284b880c3018403c802b07960ce407980f901f61d5c2048bfb020a326c48f4409824a12ec64d83b8879701841bacd7701ee03c41ba86e90b7a10121bac0f112e610246b64061987a354c61e8d3b00c201e40158375100e1eea1bac135045e12846a884e3079604144af84a9142e0dd21e5c97315520f2a117cd5f0f6d01866bb8079005601843db87b1024a1cac3dd85f71a1e2cb441f86e9001208ba030c0791af200ac092872b00c2112c2fb83ca8a0322e429843cb9a1e1c4c3ce883f0795112e6878b2d06ba20fc38983cb8e0e08be0418c6716de02a2030c12500c21e6203cc0790fd208bc2a187531ae6004c3ca422f9ab230f43d94079845e112c117802b00f20a843f384e30fca0a843f388c512bd08be2f3807900560c5409a822f07961a4409a850101f21d44271893a845f150c09284bb06620cbc54f83ed045e0e1456081608bcf01e40158315026a0a841e585e70d232a843d745e785420c5409a8c3d0a031a443d843cb9546))) (q (q (ReplayFast.packedGroup 6 0x45c373c6470c660a642ff46dd81c62ef2356c44f089a180a317c06303ee0982032c0650fd21dd401587cf10e2051c3d9875301f21e5427dc5bd06220804392816d02f605f404484d682970dac132814a892329043fd4461889216e428386e708c2231a218c97f0bfd0f16244848d022d0d260718990854303ec577422583de1b4a0a3c36b1a71033e10b855311960f7c609406580ca1f9401587650f7e1f6c3f080cf026a08941b98371028e1fac41484dd09c2138c2fd87e705421cac3ef814d0fda0fa425a414d842e0532150c2ed03ba27ec07180eb14de12642f883c7174d051e032802b0f7e033c3b2822506e20dcc3a187e50fc204d40a38828844b1f9401587bf0fb604d411287eb0c02137427187e7078a1fb41ba87df1a5e1caa112c7430fca18040a3c4e30fce07a40a387f10bee040c34786ad0b7a247a0a3c7a301f2051a0a8c0b7012a30744a2412183de24ba032c0cf026a0a841b580650e761d143a78d371aee1d6c49f86010bfe1d4409084dd09c2139c39e875706ea1d243958cc50eaa12c4412406580560d240a8834900ca03e4150836b026a089421882f906d62f842718d4b10c21cac27d4431939e18bc5f0434980ca03e41a4875f03d216f433586c8878b145c10b8b65020a12dc1ef8550877f077c24843498942019407c82a106d6033c09a8349106210c41e288550c0213741ba88231846138426e836b077e0c8408284b8877f17b417982f5128617fc298857f077d10c609088568693019415080cf086204d4250812101f20dac5f084dd089a13841a483f106ea21fc40786dd10e90d26270844d094204841b583490fea20b441386dd8be6163c2ca85ff0b1a141c3078bad0122084c3118639849a2cac02d434989ce113426e836b09420d2418f832505ea04142ff8117096e191c1ef8a0d06223404319434996e20d22218c0f903d2273c188841583e62f4a1bac3e9097a04144004349889a084c1078cc5082a277c1908be70bde349a117c1f3040e1b5a032c0650542175c6bc4225927e2142032cd53054200ac1a480cf044a18e409a84a102420dac067802b045e01941f486dd100108be218822f0f4a1cac3da422f92e634bc43c4225826a1284090834906d608bc11283750a4610143db884318e508be3d78d3910b50896250836b026a08bc112837597da04141ba815c845f0dac117481f8c86045a400c325041a2ba2032c7b70f32348c5f681e90026037408286d700ca057a31cc36b026a128409087ff0f5e215442b8bed125607a44fd820f0f22031c31c880100361b8a218c36b0fea207c3d48827125607744fd843101c603ac15c8c6109ce2f82150c02b0542201c3eb42a180561d043e687d712e61e843c180f903d216f433586ec83d303c415040cf83d2033c3a941e9819e1d0c067873b019e00ac69b81350e821cfc3a2874f0eb60dac40386010bfe1d4427084e70e7a13143a48cc503d21cac25887570eaa209663d8758833b273c101884682a31d8c2eb8772819f05443f4802b0f9e1dd41b580cf10e21e5469c87b301f20c4c10081ef13121c920a8c0cf005605443b2819d09921df44b9876101f21d7c18982a10b7a0804364419d8ec60dac262893f0ee505460678151033a209445987a2904b00ac3df837106e61f8409a8825098a1f9c271882989fe356c27e48258fca13243e3c7f1020617dc34785bd0d5a1f1607b8a1a8d5b16f41508b970dd50546067802b033a0dac0a888b30f410546015836b02a1067606788b303390a8608f8aa8833b00ac09a819d0f7e1e8c15084c5127e1f9a150c92b0426083448887ed0ff61f6c3f087df0fe217cc30085ff177615fc2d28a630ac2140c1ef8a0d15c506760ce84c5127e35e20cec02b033a1f2c3d78a171891089629187a50f561ea43dd85f30c0217fc66284e109ce16942bf84b10db21ee422d83bd0ac6271c1fd419d8056067411284c9019e04d415087a50f5610143d487bb0be618042ff8cc50e56161c27084e70afe1ed425887b90db2158c4e584290d5a14da258cb7912fd0a864b9898718921fec4958b2d020a083469783750b7a21e4258888308ae158c29b89cb0aba00f415044b188c62a6c2588ae68e570f0469489ad0932075c0ef848d0e17186431f80ec833b00ac38583f1098a24fc0ce88628e1700ac11284c9094204d4117c1e9045d1ab610283d8882b33145dd89df0c3a10543228001022d08963d0815192e61f5a067c155019e00ac1a4815104490aae2ae855703960aaa351c0b5129d099610b860116ca223c55b42258f2a2aa42de866b0e49052e1b58217117e18045b2889105e60bd40c885b7022e190c323814b0a8d033e0158349019e089211cc0b3047108960a881551552089437585bd0f0908963358784819f00ac067876306d624fc0678773098a1dac015834902aa09943b882250eed0aa624c89c3004a123431e80ec84cb033c015876305520d22067c0cf0a8600ac13284a109c613241f886a306d60dbc1b687cb1a9a28ec0d884fe8d4724fc132466b84020c4230ac5a5041a156a2ebc4e317c10f164e7879084cb00ac1a4815102ae0554132836b15521e0c2de86ed04021022132c02b06920f14132440797ce0c7a132c26502aa04d420384c910a221841f884fb8622200c41a81d308620ae4159879317c208040f784e70dc2) (ReplayFast.packedGroup 6 0x1f5c0fa83370eb60c4c2de876781ea03f438346b78e361c7c0fa83370e2e0c4c226c5bd1651091611f824505f706bc0a8c601089a0542122c7230e721c6c2fb85f30e2e161c2de86010bfe1dd438587f51652169441f89cf0e6e1ccc612859505f50456015805d0c16029c08a87fd035e0db41b7836b048a1df43af87670eda17cc20e89cf0eee201c67f845590fa140c49085950b1a02c44e184550285091635b8244924321f448c88e5123f16342f949198b2a17ca35bc1af06da0dbc2fb85f307162bd45e38cff16e221f4281842d11721adc029824e8d6f0db41b7836b1576231c32286b7023233c423648b98b16112245ac56f11751ff61b6836f0e521c8c39c87190bee17cc1c6838b0e2e1c6c28185bd085a2ca44e787330b1e34a42c6824f016221aa08ac02b00ba182c05387fd035e04543b68150822b045460382b305720ac445a81af0d5a17fc30085a509ce18cc3428363123222e440949198c0217fc60382b3057206bc2f9857f140a234e2168502917317cc2c38cd70bc904560d788b90efa1d9c2f986010b26138408a48b9835e25723fec7290e461ce438c85f70be61c5c38d870b0bfe1dd43fa85bd107e15fc59489cf0e6634a42ca8bb110d5029e38e87bb0f5606bc2fb85f3080a161c2818459014e08fc0a888af0f720b5c2f485750ae21ea469487b4814f1c740d7870b1aaa1e943b083510ffa0dac05387a08ffb140c216895d0eea17fc68c8d6b150919060fd81eb003110ae07a80fd0031107639d875f0b7a03d407e86c8848b06bc27f84e30a0633fc1b7836b048a02c405b81430732190408c4245835e13fc2718503162633fc5b8836d06de0dac55d8633012a277c32286850ce204641b189b302860e6462a87fd113e22e4122841d085609a424c85ef0bd607223fec1af0ffa22ba45cc8c70d6e227c02c846c916f15bc2f148af86de0dac0d78c1509fe140c67f89c909c611a455d86450232050c09f801d119904561cb82bf0229218e52b849885f735ac39a405d805601743f287f1115e0bec3f781d30e421f9407487db0fc217cc2c38a6d15aa127c3f383bb0a5610bc3f586d90a8215fc2b1856f0bfa133c1f68a4685f7017401587210fd21f9445782fb0fe203a4431445181d21142431c7db0fc217cc2c585930b1e33ec67c849f1796218c4e1802911ca28a41488a2107990bee3f880e905f61f6c3f085f30bfe2b5424f857f0a562e6a228cad519fe1142457c02b14e61c82435c8c7140a1adc4ba486389ce062427f483f8b2625fa41cc2970a9d206e31486b68b571a0c1b042fb81d22b543ed87e113a61f9c30085ff05ba137427385b10b521fb42308503035a2f7417d87df028204144a845a388be16aa223cc6d02850bee00f80e90936127c24585ff0b6225fc41a83bd119907061e3849e822b0e5c21884e715b10176015805d0e5a214c3ff8831142e216c0d783990e9e0ac408a88b51a56168c2c381d30f220a0c4cb87f680bb00ac02e81c101d227ca0e0c9730e71017617c802b12620d74328868f01d221c440b8849035e26cc0a28a7305f6007c02e836b063e34644b0844680bb06bc074814506ba205c4248a73003e0bec0e989b305f2206c1b7836d106a34c402e8879038201544c38b450ae62fd20e0c36f1576191433081e5000a070445b8118906b007c074805303aa2bea40dc35d03a603a40d78145102e0be468c82b1048e017443c8b450b42265a0a8c7f502a217fa2d1c36b035e0c041838c4505de0bc40728abb0a8e02bc11c864315fe050a223c1bd051e27f202ec1af01d2168c504805d0e560c140ec881b06de25ac223481b81d20c140ec872b0b46111c650896a888f267429485f080bb17bc17782f1088e26741e485470c4a190c02e808f15fe31b2402ccff19de29ca3ecc4e10c010ece1d983af0ffe2674391470b89c23552053c36507162ea2030c0250ff6031c053402b80c200ac3ec885d18761e7c3de881b026a1d7407c85bd0622273c100887b0d9603140f4870b10d212244e989bf004e03b431f88050c3120a607d820706251f3e07980fb0d95053e06e8c2280cb019452440a787260e5449580b3051e029a032c69d07c9018603087e900561f3c0328871107204d43a985d70f660d1407c814e8baf0dac1ae87fb0bae312a187c0f3061d1f1e0e285f08baf0e4c1ca828f0166061c4a7406180ca01843f2885b0e9e17dc1ae84098f5e211c3c8406180ca00ac3e3882900c2175c3a88d79078b0d1407c831303ea1e4a030c4a1105204d441a840900c20d140fa831301ba126c2f783c48813102469b4835907e20d242fc0dd06251f1e3a187c711e61e8c07c831303ea1e123e3c7430fc204d46ae84e30f8e1f9a423c345100307d46a44061826a1cfc3d288010bde0bd40f485bd09321ba438583bb00c601843da48358e7a101441a80f9062610140fd81eb03d21b1241ac3450809102641a806301ee0be46bb883f081220d241fc9730f3920d60f485bd125110260fb840890531efc3eb88258e8220944b987a101f2342a412c34512e61e82373c34511fe241c37386d303f60c2a400c5d7078b0dac3ba87f5063e0f14190470b8bde0bcc24d849907921c2a3fac4e71a4905461cb8503052605423bac1b11a5a0e5a395c0eb17dd1b9e1a288b2878b1ab4395849b0dce0f12395c6ad018e)) (q (ReplayFast.packedGroup 6 0x29c27c85ff15f216c43518c4d0ba6093c2c381d30a7e2da41dd84031059054e0a987b9044b1d6442280a68447227c300415382a61d8451f80a682a708940a980a709f2096c57a822312ba17fc5b885b10356069415d84fb09622b5409e8b5318a9088e29182bb06d60db41b785f7071a088441e824d049e2d4c0f38aaf044520f65bc82bb00a6016449b8d330ba228a45b68b710932122c2584225814e0894226ca3f0ec108960a980a709f20aec12d852315ea08942ff83970b622be462685f3049e074c226857797720c42112c52306d60894226c71d0f6e1e0439f884313e50896112844c84b7096c53e87b484b7029c2f9858f1321054e05384f902a6096c2bb877d102e2124441883d0f751b463688598907b16b415d85cf0ba210b416e8adf19660dbc49b893b16a6074c41e838d14160c4241ecb8917b232122bbc0a70aee20f2422c9430f3515de2bb87610ebe080c4d545778b5a148c05384f905762bd416e836d06de1dd45bc85d1126e24ec5a985f7071a088467f8b5e84b7054c1c4860904b61dec42288130f721cdc0a58aa10fa9096e12d857717fe1d8a2bbc0a712ce1e84226c783143a2a7212dc25b0ec21c6419c8a9d0ebd096e2d680a705762b7c2e884dd08b2089439f89d70a21089611283390e361c5c22689ce82a715dc0a980a709f21df440b884910f2220c15d85ad1a12096c2e885cf042210b416e836f127614ac5c58b4a82a7029c0a9883d8f721e6c4a1875882a717dc053815313221ed20a9c5430b1e20f45628152907b163c46d45778aee20f43be88b9110520f641e88d90ef62114409814b0fa923662d6897911b20e2c2ff48d98b1e236241ec777101620f40a587d08aef150c2bb80a715361df443c88830e721eec15d85ad0672096c2e8820d08b227744c6886693bb30a41ef848913ba20b4263840f0776245c5db849c95372a6c55185ad158a2b645708c590f692b8619c822495b331643994ac587160b72112c1c9187a345c47f830b01f6089439e4ab781f21d6254dcaa315362adc2fa858f1a2e1d5255bc9790e652a8e3dc87371543345c3ac4a9b92f21ed2542c5a1131d29062d4897f0d62042c3328a410641296e044898e89f7069427d42e9901a310c4dd82e88027004c68e816300c6295e4ba870680bf017c0614a4782da05fa520c32505e6087a51fc73b0ebe26ac20e892f0d2d28763a087830b7a23c41008309125e1bb2498c75712621e6250dc73f142316f44f9c5d513cb261c4ebc4d5131d271e0c5894e937706945ae47678ece1d6a4a1c5bd128526ce2e383929357107418849918eaa1e5c2de8cb90622080449786cc930f16f40c1817d010605b4374497582da24840be496f80b209324b0c029101925165c48aa71666260a4a1c42b06220804497801892770aec66d824f042a24de029805913ad24c60098bc10622080436b892f924224a666180890029248626a8014920f1d5c0098bc1139d23c63a08bcd179e0c4245cc9670fad22be0c38060913f2e641ca818b1aad217e1c68142907f15d440e806d0452097a036c575103a01b4054480781f2058a334c3ef0fe9117622e88f885ef145c1f08489062a17c417b8a1d19660bbc323866904390bde244831505ee17c452484ef1a8520065168d1f02f9175607885d4812302440da47fd8e9220043c547f58aea23c23d5c75510021e5a3bac3b1076a1532385c48918d51a861f085ad186e17442e7854d085a119c28e88e4883300b401d84188d2f1a5c0fa81eb03f61b1234bc75f040207bc36445838526227a27dc1ab13bd029e05387950712029c02e87b309b31d4c2de8b7f09f510161a7830c85f7084c2dc415183e614e2053c38900ba029c0a887ba814f101426c82fb014e101426c81d3062203740d78c0f180d13661c4802b02a21ce2236c029093d1016053815108da0dac20287d7066e1df2202c0a702a20e2420281d300ba0c4406e81af162606bc1b7836d140205144ef8247166110161c4802b0e7105461c4805d0056160c38e81af02a213641c4802b00ba160c38e87ab014e074c1a88405047e1cfc4578697151513661c4802b00ba160c38e81af014e074c2fb85f3080a1cfc5e387f50e16140c3d881510b7a161c3d286f706ca0dac1b687a111720cbc26c8a8b02560b2c68686e8806f00dc1ec469798ee263a2c1c697035e160c0a8c151035e18042f985ff180e1dd45b885030afe0acc2168a048b071a5c2c180a703a60dac35086b78622107419b87830e8216f45e68bce8d430c4406e836f06da0dac4038a01136633fc57a8cf68d2f029c1c4805d00561c8c394871b0bee17cc38b85bd0e162ca44e787330a5616342ca82a98552127a333cb290621160e053846d83a60c2a22ac85f093d029e1c480a687f30c34185841d0072246c4838bd0848b1d543cb85bd195508860738b1883931c5c186844d0e3504661028d62822b04ac25c40a78056017430580a7022a09141b586b70eda06bc1b6836f06d608fc2fb85f315ea35544038b7119fe22bc2fd8455035e140c216887d19fe2dc41b6836f06d61b642c08583044202c466281450286039c08c86430c8e1a5c62a86690d420f341f181c8844333fc5b881af06da0dbc1b58abb0c5a277c32286670d660464236814313660fe41fb8c55039312642a685ef044207223b6c36b0f3a) (q (ReplayFast.packedGroup 6 0x1ae03c806b0e66215400987550f2e16f45bd8089115e060c1e9889280d701e41c485e70eda01ac0a982f7165901ae3b680790bce0dac1b2895f0ffe1f2c42d87af0bea163c42c86690ee20774035850092bf0dac009895f0f061d042de8aab011222bc0c183d301e21bb24afc01306ca17dc3dd8669126f22e43be476d80f2179c1b58ae10ed9212603789228bcf1cb4009871b0e2e2e442de8089115e0f4c52386f080f301e4399885500261d543cb8b7b011222bc0c180f707b501e61c4884900f22cb465e815305ef0d7432885bd1a3a060c4ba8b4c80f30dac03c85f70fad01e6424836505ee1cb43ff88230f5e01e43b8833f1346275442888570a2e179a03cc1dd00f10bde424893706ca17dc41687bb11721df419f89a313aa219c17b887e92bb2bd43588b031a4114060ee850082a71e0439f85bd02a524de00987390e3617d438b85871722022445783db007a00ec49b89d890930dac4248ae1129f1c6c38b85bd17222ca44cf48498e3e1db63c1874101f228d42de876c8bcf0f8442485e6928b0c7c190821b043227f24a1c01903de1e6a49bc359030124b6044817e8d67050c1cb810d05660ae431686b308dd037e1ae80de8a9b14742a64901821e240206fccf319de037c4b2490d8b7a2ecc4e7490198ba27aa42fc365065e041442f48d9891e12a2457c4750b3e2d3a30ac10f0bfe1854192486b8b7a2eca334c4c7067e01bc4d189d50cd121262fd854c9067135400648078e8a23e43a848018b2a14b23d5c22d06651db60c180830dd91a8e1d783b50a62202a350c1f5062118361888cb5119d17560958aa8831b0634300455f8916134a26dc5c3007d11861ca83930166271a030c2ff00c1113e0758b1484a315b4128442796ea21aa174c44f08c10ade1da8ba6854716f46704253868a1eaa08cc00902310946262860c844b0ce447f421f81f217520e7c3431a9106fe15181ce82a717544c340a58b9e1744216846a80e7010c09680a8807f029c27c8153014a220c009803f01d201cc213860116022362039c849102e0d941b5836d06de1f5c3ad8073020a06fc496838b168a0cbc199822d04a6094443f89970b5a161c2e741bf81d206fa039c0e9027e05041c683031306007c174403f814a004c4418849102e054c3dd876d084e00fc3eb807301ce087c08789eb11122f9c27785ff0b62277a10fc81710921eec3b6807301ce136c213821f021604dc60a8b2e843f205c16e807301ce08fc1928321041a0bcc5f382250cca0adc10f44db872a2e1c27d8137057f2f9c1904073884e029c27c88d9034a2e7a01fc153014a220c009876d026a0cdc01f887f045a0cc40828073044a128455a855e844b0e5c0d28427014e1804433887f09f2240441685ff10fe16942d888df11ba321443c813d128d01ce158879d03ea0974189804912c500fe0a980a511061db416e4013814a220c0a980a707121ce400982250f760afc49686511066347403987d709b6219c4ba870700c607dc041803f077626fa26dcd1d098607a4383806317da04140ad407390663474389833f05ba21fc116880100e6248426d8706857f004c4248817057e1f5c301cbed072a22ac4578c68857f2124009860310fe1ce405384f9067e08b41c98395057e0adc3508867129e062c0c3895e8d43130c09289c51936325c3834603814e13e42d6860307260e540c582bf056e253a112c153014a220c009873905ba08922afc31303ea1e7212dc4c704b5089643f879d03ea0d1451c831301f603cc38340138e72212440b823f014e0e241b2836b06da0dbc3eb89a3067e219c4ea887f121a1eec112892d0ca20e2c00986a1098e20b2112c5ad09120dbc1b6836b014e13e42af80eb01c61a8c15f8abb101a185c28f85f0814b02945458225014b25cc05245c78ace14e2174c2ef05d1157e2448303060e17b417782f10a9e0874585849c814b054c403893715ea18042ff8b790b4a16a42d884271286038407385c70f4a344c47c87b1014a083411687a1064a0c7c17989fc814b1e9411f855f11be1ea43da83c10b1e26e4296851b0149171e4038af5126e18045bc85ff0b5216c4213894301ba0b740a9823f128a25740fe85c692bb24dc403860116f217fc2d485b1084e2bd445389428b8f2bd43008b790bfe16a42d884271286039c16e895d14fa202c52084ed0be6277c2e38be7072e04dc190495d94fa1f424a2c23f066e0c4c0fa86970f321e1c11688f9138a1e4a4a1cb0115aa2d9a213c1ab084d24ee0828a48926f054c403836b06ca0e2430480a7126e1cfc3c087a10bee0e2c1c6898f09aa24ec3db822d0666041409f80dd130d24ee26a85ad15be174426e8a66926f0dac49b87830e8207d42de88f0926f08fc46dc33707f1201e0a988db100d211642285fe91b7029c373873f14221e02422c9b30be9201e0a987170ccf1c7438d81f50b7a199a12dc06f100d054e05384f902a621143be8883057622e41cb825b01d206940d588d98bfe18042d88c8484b71df405388b905760e5c42484f905ba17fc57c887f0b623134509825a9173212440b836d06de227c0748945163a0e3455d82211412203441a8304913f1d6c39c883d8f3a20cc68e883c908b25cc0a946a387321a8c2e8415382a61eec05388438f3a1d6c2de8767107b2d1426a899e84b721e415d83971092) (ReplayFast.packedGroup 6 0xae412742539716161415b89c31a6a14c20e4c5bd02da05ac04783ad07720b2c21281c8841728b43e141c982d617fc2d2860109ba08fc1c4835906ae0c44186828703a60d3c03e8bb101520abc10682350652092449884bf057216cc47c89e2811f002404182011ac100f604780a7071200fc5968d31007a0d743288ceb0b7a0b5c5a1870702da2484093c92d002900f6596873f0b7a263c26a88af18ee00f4374816d0391023e084808f10f21eec07481dd13e9023e5968109007e08fc053835d0e7e16f404787a9024e082c01c89e4824f16f437b8389026a08fc1a880a704a60d941b587a1131e1354457859f132e0f4c16581270dd1094e129859f131d094e2ff85a50b7a1bdc05382530f6e06ac06e892f0dd2020c1458b6f0595094e23d85bd0dee15a42f185df059605ac0e486e9010605fc0bd8509083107264908a5b02fd06ae3008cb3072d023e084835d0f6a24643d280a709f2136c1e080591716100c1b18af50c0217fc2c286b10d6a1afc237808f03561acc2784109871200fc0848b2d0552072469881f905860d74129865085870bec39f42a9807e042459680a705520d7439f85bd05860bec3d4805906ea158c3db8cb306c618041cb80dd125e1ba40418b6f02310e5e57a80a709f22c745808b0c86eb01642ce86ff0776100c1ff845907be0d8c2ff85a50bc60ac4126820d0a96156c3db4363871204d411f835106d6217c3d042fb8b7a15bc37f83d507a2005437442c382122cb4154835d0e7e16f41c48135047e0d4401f859d014e074c10286e902da248416682c30bfe169417d87a900b2279c1c88145028603740828aa885f711ec45b42c382da0d94161835b01ba09e466142cd84fa05fa161c36506d60e3459d87a085530424596803f014e13e43ad87bb01d22c745568253105a01644d388b9034a0e442ff860116a23212129c5bd0ade1bfc1ea83d1002a1c1a084c109007e094c10189ab0ae222ea129c75f0e7a15c40fe831101ea03f436282a902a1053e5218b44821300fc0848253148625a2084c2530f16053c08442a98b3625a20a7c38b071a279c0a789a682130164129878d0f0e1cf411f8389026a17fc15481d3040e07cc5ea830913ce092c5d886c5069e0ae41c885d50442050c3c984890212070c3e342a984a61e7412dc31101ba27da129c03f116a273c06e80a7007e31ec49882f90a46096c3a582530e91096e4e780dd014e00fc63d893104060be429185bd179a03f434986bd04a701644d38cb3071a0e4427d85ff13ce09345a9865f0a96079c1e183fe839334c459685710b3a07e416b828b0dfe00de21e8036836b302c29c41538bee227c03c414b8b7a1b5a035c01302961dc43a7872d071201ac50b840880d7004c42d814b00d601e427c88450369052e00980790e5a1d3c418806b09f20e241118791142e1ebc07c85bd12ea19ac3714147868a15d4424409388f615d42f1401380d601e400980930eee21e439982fb06ba094c3da409380260b0c3e880790e661d5443c81470f6a03e43cb85bd12ea1b34041818309aa2dea048c7b707d21ec2009c2cd00d60b0c0a581c900f2004c048877d0eb61e7416b8153105a024c43f856b108e1eec62585bd041a34744ba862f0e0d054e3ce875b04b601bc3dd87fb0b7a041468e8956812726f453a858703a60a2c04185bd1a3a295a048c2fb06ba004c27c86ad0c0217fc48c84dd0552024c1cb844d098e15d40378cdf0776161412d87a50e7e054c3db809109aa0dd44f1425b80de15d41a2825b12461cf2154c91906ba145c2d982a9089a0d8c263857500de1fd466f83df0776154448b820d03a6098c130834505ae1e021b1c7a9068a1ff2154c3c114ea2e2c5b882a885f713e435686010bfe11841c942cd80d60b0c0a581c90fae20943b1414b839201e42eb80130a0e052c41686010eb6004c26e86a70599052e2ff860109f20f042c280130eda141c356814b0cce136c26e82fb17ca219a17dc4c309720d8c0828685064a1aec17d45078d5a052c27c8d390c0213740498397098e141c1d7880f06ea26fc401450789f21ab40a58d3901260e5c263860109ba141c50d893106ea1ca43a88ca505991ca627c86ad029618042ff8919123e0242283c4dd0e7a23b416643978e921ea43c580f90b7a25d435e80831066060a049c5ff123218041e0858517162dc42ff84db0126024635684db09d213bc30d8bad0a0e195c04883968297052c1d88a328ccf1ab411145d78fae1d044b987830f4203e42de89750dda080447841c98e3e072403c872909f21ce42eb87170cce1c62049c95d0126141a0e4c71f071208fc1a78739028e072438e4679878226e417f8c8e8cd31e6c185820111fe250a230c29308c10b0e17b80790eda19a20dac5ff07260e5414980b315f20b0c33c81b48edb25cc41e875a8d4f13545a2466985ee01e433487bb0bee286c596466995c20bde39c89730e3a0bdc03c4501801e002437842f78e2e2e4426a894e80d70e24035885b05ee353c3d742f786d601ac28087ca80d701e403582f70bcf0dac35342f785ee179c43c8ae112e61ed22f3c01305ee01e41b2876d0cd214042f389370f751db617b807906ca14042f3882d0f7622e41e0877d137e268c43345e78bee2cb41ae8a1a8a032b8417bc07900d61c5c26a8b9080f30e2401580a70e59)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc06e80f502f21b14008808706ca18042ff84dd0b4a005c23a843d0a1a026c0498575011a20741c28782811b13043c9808d0092289204dc3cb093d023626084130f260f7c480408780221a5c3af80a706b6005c137847500fe02a418586b7066e0dac5f084dd0a1a068c0828133064213042f780da80e71d7c188869700e60d942ff85a5010e023426a817c810f026c04c82e3070e024c2ea83cb137e1e4a039c1eb06b60a9c5e8896904b2095c23a85e2806b00f4053807301fa035c07e8035062101ce01e80a7010e037407a86c502de01cc0b9c01709aa05fa0b7c1090f2e074c0e581cd13620d6c1e583650bfe06ac2d28a2f0f3101ce043803d01ea1b1400880dd163a04243cb8d0915ea029c1c4807306ca17fc0d585a50f320a940b7807f12d105be1b2823f011a02a41738475070a178c3c18569181a036e1e5849c80e7021c01e80f50d8a004406e823f071204d41ad801704e209bc03f830b01520d3c199810500e6067c09f8793071a29242ff81ab07be16941948798810f042411f803d014e04d404380d791da0602043c3890622082400881cd06b60c3400b834f00fe20242254067807e05cc033859f12a90206580858280cf05cc01f803d026a019c39d81f505ae0a2c141826b01ae021c0e4800f02de02a40408954810f021c4aa40d78e760b5c01e81f5050609ac14581090eaa029c09a80d70392003c4aa808101520c4406e80d501b60d942ff85a5012626b43a440db8e7607d41fc86b717c213740d140d78e760b5c0fa8a190621019e0b9875b02121d5448c87450e9600fc01e80a7026a342406d820b0392003c06280d701b205bc12982cb07760f043a4847b051a0a2c14381d304d602a44aa80ab088a17cc2c68525038618042ff84dd0b4a2ec454985e3100e14242b480c300ce12da146c47b001e0b2c3ad895508820204054826b0506074c146836507060ab430087410bc613742b4850d0eae13041328750851b0a3411f8389061a0d3c1998d0f041a1d5c124896d07160ae42c68601100e13742608114841704243aa89190e8a1d2c01e80a709f2136c004820104160a2c16581850cd6037467f85f313a6126c161858d09160bea06dc1090eaa342448c87450e9600f4053813512aa11d41aa81c9018a036c12983bb078211143a485f30b1a14ac29281c30c0217fc26e85a517620e5c59382b10572142c2f288070ad2142408a87570e822d9406e88e083872464684825307160b0c1278249092e014c2f88abb0386185a129cb8b056e14c462d852c81b704d401e874b02121d543a2895506aa0724062800f014e11d4684823f123210f4040807101b6037406a82c30c0217fc0d584dd0b4a094c3ab83c10e9215a44a885e308261d4416583df03460e14480874085872c741b5836f06da0e3409f89d319ed036e1c482c3061a036c193834e85870b0c1ad4355814e246401e84f909b60024100808705160b2c0c2831101ba2c742f989d3093616342458c3505f706ac4ae420b840200cc18841c981fe249c3694173807e31d401f803d014e05cc26a8921168a072434b820b02ee0d64144420b8416029c49086970b7a1b2416b828b02f20c4213ec0830511072667f8b71014e248426a85bd007a04242f98af5039205dc0b5808f07ba0ee43668d091232163413e86010bfe13742d282530a560f045d886bd072e11ec59382b105720e442f288f90a121b8420884b70092243a13ec0a7124213541c58ab105960a1c14587c303a612044da41c9807a0724105c0fd010605ea0e4caf50be608fc67f8b71014e248426a85bd021204d41ee83b90d9a342448c81c90c0217fc2d282530a560f045d886bd072e11ec06e8b2705621794284817b158610420e4c1090d9a34241dc8cff014e0d941b7836d07160e342f38abf0092016402986bd115a11ec20981d70ad2092410886d682e716f401f803d021207240b9820b02d605b404786970d9231dc16b828311622ac43e1420b8b7a029c2ed820b0bfe169413e8697114e1b2436682d7012626b435e420b8b7a0dac0be841d01ea236c5e741c98b7a1d9c0e4816b02da023c38341c9830202245a241738b7a00f4053817306ca0dac1b7836d07160e340e480dd02fa05ac0b6808f0dda082c02180450665082e2de817d02da0ee40b5823f026a0edc165820b050e0a0c03e81d300e2279c12486bd041a11ec2088333098204c20e4caf5047e16f401e80a7163a04fc0a289a7020a012415481c902d6023c1dc86bd08f6274c3708cf70982123445e841083930aa42de85db03920d6a154c0f5155107261dc86ed0d7a0ccc23d804519ba0edc2b4841282e700f408480a7071204d430085ff09ba169415481ab02e6072413ec0f5125107262ed85bd0d9a1b5c0e485db047e16f40bf835505f609f4165830b10120d3a1aac07d0b7a0ee43e1827906530d54185856103460ca41a742fb87720a0c0e98557140e15a435e41738bfe16942de80a702d605b404786cd0dae24640b981c99562294c457856907b505ce0b5808f02da17fc2d2860109ba08fc16581c902e60a1c3e184810186178c286840d00e90b0e13c8310855303740be810902da16f401e816b011e1b3448c83ad0772039c07080dd0bfe180457a80a7026a0724020825307760f0435e85f308f610442c6852b09822ec437088f900a6) (ReplayFast.packedGroup 6 0x18740d786fd0bee0d7c5138a73028220d400f81bd038a079221ec1490942132a20ec1ad088d10664b680290a5905260088009001e1c940a485010d96011c02184bb0e12052c050809f012e138c30988ee882303945f7440d8216069c09f41498012003c020804302b603740b080110dc6011c4e981490e11102602380450ac1101647e86f486db15843874223838a1c320a5c14b0df1054e01a81528297010c02287150022003c004833306f21bac1b283310e06052c09a802b17d20cfc27c836d04461bca0a5c043008a0044007800906660de437580a1013e025c0a5850084e7181459f414b806a23ba009c85710fe101400987b702061e640a58756845f0d1c1d583a505be1e3a0a5c273029608bc0c1440580261edc1c4874d04e604d40a9888087f30b841d342738e6a215c01a87ed00261edc387887f02061d5c3cc80c1045e09ca1eec16b02fd0f6e056840087b311a415e85d2877305f41d181971075099e037834704cd0e660e289c285d70eac1d282d90f1d052e07880f702950ba61d282eb07550b360318cae845f02244b840a781f60c42009c013126221b2009c85700261fb427c80a71101004e43f85f300261f4c11783430e6a24c4436888106821de4420880f059a0dc41098d070bfe0c9418f84e10afe0a4c08382f316560934452813b11a50b3611783430e6a24c4436887f0bee0e2417c8841059a06b40d382a713bd0b3600987d3045e0d0c39a893110da21fc44083410ef2203c28184ff085a138427387990732163416682e900a602dc62885fe875b0dc4578402f805e030a1ccc90710e9062e085813f0262062c44442eb86fa0b42166c80f10fe220448f8a04845f1d5c1858989059908961e486168027004c19a837906162c7c19781fb0072035436b40138fda0bac00982250e69004e44087ed10ae00d439a8013067208bc18542eb806a215a166c799040207bc36b427382fe0d64164403b807617cc3f8403b80761e1202ec0e7136100ee3f887e509f200ec3d187e10fb61fcc015872119fe096c3f58d091232247c2c7805d04a614ac13e82cd176217fc1488272859b109c50281a709fd09f60d680530a0602dc127425b8406096a02ec9190782094a01dc03b00b9049e2c085f080770ee43f587f1047e34f416687850df616f401d81270dd6020c102817f02d60c9c6b1827d05120a2c222826b08ee0baa093c16d024d00ee1cc85bd00760f64375843d148d0b361dc87eb0f0a16f416683d107aa005437542cd8fe20ee43f58785075a0ee43f585650fda1fc416685c31a7a1fcc3048adf09ba2f121d6c5bd1a7a0c9c2a082050dd600542388b4e859b0eb43f287f107721fac3f7856f059a03a41dd83d1133a17bc55383050d1e074c2ce827c859b0b3437f8784875b0eb439043d38d1e16f43e28398877307741d6872114e61f921d6c7f10f0a16f43e28d3d073316f40c1817d010605b4375439780de15b4131427d8b7a00543a3827d0dd50b363a1878502061bec0f882050dd605b416680c0829305540a484ba870f0ad415e8632823f047c25d4383992e3262011c023018e185a1bac323063e063c08b436f801607cc5ac436d8df60d8e37b835d0e250d5e2d782150aa50d5602b8329857a0932193c5a115050bee0e988fb04cd0b9e08784890956184c19189eb041e085c109819314760f940298c570d390b8e07388e68587085c5b2814d06460a6c62f405d80ba1fca153c68106bd0a9615e82b511c90a365d9874e850f138c256425986d6180a12bc5a70a9908de25484a7022628ea105c5ad042e082456f897b0aa508262d682171195032e06585f083f7072c19641cd83221fea0c4c1891211033606685f08393163c42a41c583c231f20e1c0fd01ea1b2a0d5c0fd17a1069627586128303003c00480110d8905de51b89c282eb0f945244109967e13342874035806a0424443417386a20cba0b7c75b09aa21c2084c03502121ef401a83890267192c2fb413183122cd2039cbe700e617c2084c03501271e7c3ae8cd50b7a022404686cb01ea05b40bd408d81fa19aa043c207062101ce0e2832280cf23c42de8740807b09a411b403595ea00d426d808d07260e5405981a500e6019c3dd808701d20acc01e408d86de0db40398067010f2bd401a87bb102e03a44c18aa712b20bbc0148087188626ec1cc80af1411021e4b089828103261c3c04073814e210c033c0350bed00f62ff80810c0100d6033873d00ce00fc01a879d02da05ac01e8109014e021c06e80fd02ea026c362847b002201cc3af8697103a15d406d878306d62f842ff84dd0b4a14340498ca70119036e19b883e80e7029c084809b08f60fc43cb89190f0e13e426d8b1d01b618042ff81ab09ba2c0456a85a50f3214345ca84c10f061e4c0398a3b1201036e57a8cff0585021e053808712d213540c140d78be214942f9408782da00f4053817712d211d421e807f010a1b143bf80870706035c0f5831081af00f41c481350809021e36281090f2e24643c38af5007a029c1c4813506220c340f58697039601c41a78d09066604c425983cb01360384129403580ce00d43ce40738bfe16dc14c85b5064a043c4ae403594d6019c01f803d006a1d7c03980fd03f60c42039c067007a029c03980d701ea05cc362407380ce00fc01a875f007a04240538389026a)) (q (ReplayFast.packedGroup 6 0x4a119c233002509de1f4801284e716ec009422d845a004a12cc56b002508f62b38012844715b4009419d8a8615e20c3c565002506062b4801282ef150c2e0414b8a8608f20a4c561002504262ad801281431564009409f8aba004a04bc5570025013e2a183ee808f150c25740418a860fb2010c897002500462b18012801f150c2bd400980220024007814b00821bdc38186fd00420d8c12c86ca80430044004800f0da6025c050809f004223ba022c3a7074a0b4c1a6402180821bdc01081030e25008602080210212037438a8149001e0024080804506ca180426e850f09862aca022c14b00821bdc08480dd0e061bf402281491152003c00481010df600441d283470de607540ed86c511821c4c3888ad516f20d244524045801e002400886cb00422b1c0a48041001e002408481010df6013c37b8047008a05dc2d285b30b5215fc38787110ab624e42b187010cf21c320bbc5ff0bfa0d9426e8277074905260a580410dee042406e88a903a6003c00481010df60bb401080110c0a1c4c38a87110d8a2de421e86f313f607540ed8ad50292123436e85f102ee052c37e87031386108435885211452244410b83cd06aa2ce20bbc0a1008e011428e85bf06d905260ed81d502961bf43818cef0a8e270c2d4858b0bfe17342e780b71671042637a80410dee1c4c081846e809f17dc3894043830e0e52020c0970142027c47780210296011c02181090e12010401a86ef098612dc26e8be10e2901060a580210df6010406e8405012e0c34188834103a61bcc02784dd0bfa1e9c2d2840900262b7c10b87110492181459e404f8212088c38440418012003c00886cb0df600440a5802102121c24020850102920d943008ba100421c24023804309ba12dc260870109f21c0c37e814b0bfe2c1c35f86c30d8e196c0bb81b90c66051414c804f080d05de35f80210e12011c02184dd096e130438085a515aa1bf43818055028a02d420183bd0d6216cc204870e829304243848047008612fc010814b02121c2426e85fd02921c042608177074a0d0437981810026082c38888150de90606021891c82ef130402186050e2216b448e870e829300842fe85a50c02004408487090082140402380450292181438885ad06d905260a583a7074a0ac41a086f300b22e8c4ca40418082010c261834302c10426008800f0012042437580350dde010402186d31652056c20280350dde01ac0ce8180822f10dc24241098022002400786cb0042002400780110da6052c17c84470a02043c08b87130c26137424484a1012e0424302814907e22254266870d0a1a274424286f3086e26844ca410982960044280861309d21374244810f09561284010850f02121444266871108160fc45bc87110296043c0508047008a05dc2ff82730e1e16fc2ad427391960c5c2a485f082ef1bf438185a90b5a05da0a4c021022e052c00882f90012003c36984470a02184c26e870104e61c441c486fd0e061c4c38a85f70be613a45bc858b1a09045e0088009001e1b4c56380218022003c00486e3004204d40a487250296025c37e87030da61c4c2258447069211041b287fb12561c543d38bbb127e17cc2708709022e17fc26286430c8e0a642bf87010d6218cc53183bd0a0602b42014441801e004400480210da6112c22387130d8a1b8c1c48103088211dc24f444188960084004800f00221b4c22386e30e261b1440c86f30712040c226846108822b5423bc0dd08df060c0448ab088c31c4c21785f2889b003c008800900421b4c22584470e26027c371814b05da011c02185f30b0217c4244870909ea12fa220c011001e002437180210da6112c223814b06920bb409a81490dfa1c0c30d89c30c8e33bc45480eb114a083c1ba84a109920fc4220444b80560082223c0410022010c37b821f06860562057c249015e092a220c14b0dfa189c30b820f0492092c057805a887b011402088f6837b0d0c18640218022002400786cb013e025c050814b037a0bd417985ef00221404004800f0e4a10f4683860106e60c6420e88ad0042039c47740218142027c04b814100421274477443d813e025c05088ef00220024007872509ce052c0de82ed0dee0bd417985ef0a021bf438180350df6126c06e80e718aa0c4418681d306821bcc13e88ad16722ec42ff44058022002400786ca837b0044004800f0e4a06f421e870909fe1374111c047008612fa0f2c059130906f60a484cf03ca1bdc0088501037a04ec09b814b020e00240078725035e1bec0d381ad087a1c2402286fd0e060fc437182230de61014220870f13161c3468481d718c22d8c4fe8291049911060a58703117e085c1268291118e1a941f18acd0aa110160a580450dfa1c0c125821712261c3c684898b0e19088e0208045080907960088501037a04dc004800f0e4a06bc37d81a7035a052c0a48045008222a40e986e3099e088c49581e50de611040a586fd0e0615b42b980130e1a1cac4a24223829600442808107063a052c454843d0e12011437e87030e2a111c1b8870f0c3a262c111444787e2074c0a586fd0e061c541b888c70c3a1a9467781c507c61bcc38685510ae63332220c26105a61bd20f2c14b0dfa1c0c0ed8912837b052c19083230022002400787250a021b8c3898cff034e1c0c0d682970c5a197431986850cae) (ReplayFast.packedGroup 6 0x1fcc2a6807d06fa156c0a5835302da1b2c3828cd4829716f40bd817f03861ef4443810310b9018e2e08bda801707f41a2800b00c60b3419c8263059e052a25bc029004e0c1a187c345061d0e4e1c48c3a85672ff4272861d05660d9c1c944af8e9e24343c8404b857a012c127411d895e047425e408f811e1e4219bc20307dd09660fa8337045a096416b825e88fb0b5c4cc444387de110c29f437b84ee15f2047c08f0e9d037e1b2837d0a9a17fc24085a50e69023e06f87e50baa216c16d85bd10d617cc2c383a706fa0dec0478a890dc506be19a82ea81bf216c42e874b10aa01ac0e4874f0ffe12dc43585f3123e1654350877108fa06bc27f831103a6037c13e8c07056628122eac85b0e9607260e485f281bf0dac3e583890402080c0f786e300d6037c3a781af10d6175446b88508e9b085c08788ca8e9724343a7473585961792398c4b70e9d1ca6371816d0e9d1c5621c84d68daf12dc3c845e788f6105a2edc4810055021e1a188ff010e3254371459f8aea176a066c4210e1a148406644b78b7a2ecc494871481bf1d3c3ee80df09aa12dc3d740df8fca1ffc50b80de896f16f45d987dd08ea167c0448b97088a330c1db447d89aa1f7206fcb8901be1b5a11ac4c7024a0e5413b84b7046a11f2018c47b0302130413b85e70a2a105c52c80308e4b28a43534715811a1b8a389c5a5012d169e05686ec8733169c1cc42d58b4e0b52021c5a700851c462d38940870f169c1c3470f8b4e2bb2152c5a70549094e2d382528e1b169c45244518b4e1142384c5a710690ade2d382b68ca7169c32947038b4e2b8a380c5a719191bf62d38c5e8df7169c44e46f98b4e328a37bc5a718c11bd62d38c0c8de7169c46446f18b4e2d2a377c5a7149d1bb62d38af68dc3169c5b146d98b4e2bea36bc5a715751b262d38b388d77169c47246b78b4e1b6235ac5a716cd10862d384208c1f169c307461b8b4e186a358c5a70d611ace2d38a148d5b169c46346338b4e18ca354c5a713bd02562d380948c5b169c31646a78b4e270a30ec5a70c391a662d389e08d27169c3c446798b4e1aa231bc5a70c6d19ae2d389fc8ccf169c46645ab901a16aa25cc22d097118be2c38952863717b418d85508587169c087818b058605022a1c5a7123e24642a1461580a605040a281050166182e4f683308c0f03e401a80fd01ea16f437846058e3600d43c2460383fa23d22f3c2770982103a187c1fd061d11f626284f301522b0423e84168bb711ec2f44109837e04222ebc4c70a2900261c4800884770e2411d459b8aea166a08fc4c5023d171e2b88ad289f313e4303451389f2182a267c4f9099d135e27c84d689eb13e427a402b8a2600aa286c50d00551446288802a8a1f143c01545158a2a00aa261c4c300551306260802a898f131c0154481890200aa23ec47d005511ee23d802a89e713cc01545058a0a00aa23ac4750055135626a802a88e311c401545c18c0a00aa284c509005516ee13b809e8b5f07e400945a795ea21322cdc2e10af1161622d850289b300d442d439987321b62164c5ff0bfa0dc447c42a186860a82015c02b10e501e616482808057214c015886f09b61fa443887950ea601e43d981f782060f74060407989b21e52015c58500561fa409a807910e500ae2c281f700561eca0fbc79505b60d0c5ed81f7074500ae2c2813510a61e544388873005601e4004458590a61cc401a87950fd20b6c3a9885310e216f400487b316fe16142cd84d70305166e3ca85bd0106005439245858f2a16f42cf8089132e05ec100816d0e490b5624d85eb15aa127c48f83c10a861ac4108869d16b50b1e16a82c70151010e1768c690606010c19045838aea327a0f5c1eb044e096463c457b8ae6264a154c105055115e61a38a2283ef1d4c2a6837d06f616f403e857902f62a241a98725118607dc10087690c0d15e63a985bd10e20e245bf87b30182214a1eec2c90ab609d41ee40a78402029a08fc277023d021e07d808686730ce44144021845a00841988049157115b608287fa8a0f16b41f08c310a0d15ae23388dc80c309ac0544043808601822b4c3df04ee2234432400980122e92117c009045d0ee600483b885d7002417542e980120ba211dc0090475036e00480da80db00240364567801220fa2b2c0091075158e00488208ac300243fc455d80121f8a2adc0090f910ede00483b68ab3002448a42c980120b22212c0090849155e00487ac81830024060437f80120dfa2aac0090d310b2e00482ca85a30024168454d80121e3a054c009015115261f18b208a87342456a8cff114907260e4885886b300240b587c906b21c1229dc7bf0f821d02296c4e715f213fa285c6f1006a1b8a283c5ad090e041444d82dc825f04bc25d40138b8e004a1cbc3970025140630a801289f71eac00944eb93aa004a265ccd3002513262a18a9e897b231400942ab8556004a25cc8df002512ce5a3801284a3094400944af952a004a255c54319b911de25e801288df254400944618a86344a226ca390025112e667801283db07b4009444798f6004a220cc71002510f64ff8012886f31cc00944099396004a203cabd00251016546801287df2da400943ed94fe004a1f4c53b00250e564c5801286db247400942318462004a11ac235002508ae115801286c715540094227844e))) (q (q (ReplayFast.packedGroup 6 0x1bea25bc2d1074d129e29184a6892b1e7c24a87850f221a3c0a9419b860231fc62082ef05e212dc0cd44a780d61e7a24ac4950f2106161118184892b1e043028d170e79101e3c087910712040c3ce43f989c221f468385a30a5a1c0a1e2c3bb14d106ae3c0873d03562c7a1d5c48909c6101a068c0d1021e125219fc33b07020dfc2b28a30834315d40d042299a2a1d3a0d0c06f098e179a092c33f078a08a42628125008208b44c6412587f20f1409284bf034213d41d544a382a61d72114c3f9078a049419f816100de01a44c68229045a129c05443ab87f20f14092833f09862634114822d094602a41d584a78342010454b44a380d205821fcc9a3078b0b7c3f38869078a1ec41fc84758fce0d7443343c5878a1d421fcc15310a10eae03784c702c10b7e16f856286c701a464542df86c60b7c1cf855486c70cfc3104319846e2162174c42f085a0fea11bc03f1109066601a8858830b089c2dd4109883a1704084847b0a2213740c2808f0912305c1ef86010bfa0c642d285f10a8a060404b4185883a1704084847b0a2213742eb831505d20d346548362821310742e08109104606140cc87a900121e2a0c2c8230942133411b8726821306140844199868603e41d283ab02fa066416842378c2613742874185883a170404784a105d20d0c266850f0a2a137424086130f4e230438d410989420fac20e85c1062a0ba408485c1069a13341b1851502ab12042a641098b820ba4250834702aa143c28a84dd090217f43d385a511820e9c3c882d10bba1c2c08489e882ab17040aa8099090213dc28841558b820ba42a68155074e15ec0be40df830a1c5c08780df0e7e1fec1b98371046e1d3a1b1c5c107f10b262fa842f079d08de176810f091226740748a491152050409f802904860fd4056866681bf061438b80df006a1d3a06fc0df0e790826376814281bf061438b875b083a17cc3a1858704121d642e080df1181082608787430b1e164c132875501ba27440a083630e76014c02c848f09d20eb4104823684cb163c3aa89cf0e79070e2638980830b061439f813503861d0c1b5873d05920d1439d82650e9e01ac223803e859304d454e806a8387061439f874f037a03744e941858e8a061439d81c30e86194425e41c38e7a0b4c40c8365038615320c2c75b0e9e12240c282ed0e8a10742ff85f10bfa0dac39e84dd0e86040c00480c10eb20ac45bc85d10b9e11642c0850d0592131c2338748830b0bb40c28217117e17ec25185eb0a8a129a0c2c2ed0e8a06143aa89fb0e9e122439580e30eb6035e48c80d704a506163ad81850ca217da0c2c41d0e9e16943ad82ed0e7a11d424483890b8203043ac82b10ab60eb40c28549030e0284203820d0bf60c7a23ac41d0eb61d3c39e848908ea1d6401f874302060304158855b030a0eb42a484c7030e143c2bec4dd080d15263a284a107d61d240a4820d141e0d54124811119de187223ac0110b3a177c23d847503690f763ac83dd0f35116e1a3854909f20e9220ec3f3026a24fc27185a30af90fce49f84e30bfa0fcc396845b08390fce27183f28afb0dc41b9836b09c615f2143c4e3050e0fce2d38c16850f19d41f986f10e5a043c2d382868de322cc3a7457b82d60b421f9c4e3127e0dac33a83f30bfa10742bd803b06861cb201dc03b0e85169e27185fd127e0fcc2d185a68d971a7c353441d89c6043c20e84ad0b4f138c18c837106e628ec2d3854b09450fce5ef893f06e2138c22d870b07e5116e2508d5108b6216a33ac7bb0f4a19d43d48bdf08b724fc1b8837306d6138c2f984ff0b4613f42bf870308b6043c46c86ba8ceb0fc433a87ae8d43247c2f985a30b1e16542134675927e0dc41b984e309120c646a68d41182e168c51d43f38b46122424c83f3046d15ee474872106821c620ffc1ff0af5168e2d184fe8ce313fc27e80b50e0517562bf85b8895318b433a43198bde0c6425444a389460c8a2d3c4e30bd6169c25344a3894617c22d3c54517bd168e05a84fc8afb1c0c27f4549868e139617083a2897b0dac02142b985722f8a241c3650a9a18042ff831f015615fc14c8a04886b04fc2d3814086c71d14087818b027e050405686ed12fe0dc42ff43598c0217fc19085a90322186c49943398c361b0a15fc7a111321d0214ac33b045a3342016c79f005a1d72072c1db01ca22a205fc10f02161874335869f0a9102ee05f80bb082509a65f382bf063e041c1078546838f247c2f9859508421a9c38686710672071c1078269052a0c7a19cc617056e075c1798a4c83870d1c03487fb125604141068ce9090609720a5ca6b0a7d00b60a583dd038633542de808902fe05b40b586cb00721c14016828b04d610d406180a883870a8c0a5c14b087e33520a5c3590712070c5df854d06720d6c13a814a83870e240e1835906b609e41b1435986b233521b1c38902950d662de816d06b21b2a19cc99719a90b3e0ef89a4827b342409e824903ae273430b82cf0652187419c848b15aa04e424c8b1706490ce637885d30b46173a09ec2cf056a091c56b813d15aa070420682a4827b04e409e8323064a13fc0c986fc859f0ca46848b85059e09340eb82b50cd6315c354432980a60ca2167cb85049e092c15a82bd041e19ac62986f6859b0bb461f8acb0645098e23d85d683fb0d8c2f141c38b7a) (ReplayFast.packedGroup 6 0x1e8414387b08437119c2e941fb8e0203a467e41f386820c320b4c6f70645034e38686b301a6193c0b44165834e0dcc0b24163898e058a0ebc217029a28cc4e683e30d3a09a42a38be70536075c19180af017d073e2e188fb0aea17820cbc547032d001e003879c83970d242a3844f08da22a20e3c88b04360d9c447403d85da283c495818f0d5218743368547038a00f2021c391071e010a0b2c10b031a139c0ca414b88f6179208bc03500d504261d183650a9a02ac37040d78ada0562042c25d00d301a42a6407f923e17cc2ca86b28067161c29a87130b99002e17280c2800f1e4400381bb01ae1e04005873d01ba17dc5968103030605f40b6814a800f001c2148968800f1e7c3c3800b01ae1e0407180eb0c2e151c32186d50d82001c3cd80330f061cf4074871b05da03742fb85f30d1e2cb4081817d030604240b6816b06ea01fc3868597091629c45c5407f841a0b4401987830f0e107c2bf89690202021403f848308b61b14054875f04de085c13982ae800f002c06b878101c603ac3c381c70c3e1a6c003854701ba03a438d873d0f3e136c081817d02ca060c019878316f2170c17685f30b1e162c386848b17160fe42af85f1079a1374274852107e21e4c16e84c30d9214340558116838f002c06b87810e7a03743cf84db020605f40b681830376052e362808512d1035e06b88a70015035e00581fb044a035c3cb814b00661e0c0e3875f0f0e074c0f98415018a324c38d80e7137e1e4c21b878b16460164107876f07fd052e1dd80d70f2e052c20a80c501ae1e5c1dd814b039600cc3c181c70ebe083c1dd80d7044a07ec5358797082a074c29b81870f162c8c649871a8397002c24b80270776035c3cb822503f60e2417c8787000e17cc2c3853700221e6c2c585f70a42072c2f840d783f60e2417c800b01ae074c01282a9092e14a429581cf0be2072c2fc42a98016035c01281c70ebe1e1c120c2130931073e39e80e1039e1c6a109c5eb091a0a7a06bc00b14de12642f9800b004e00cc3c18a6f0b1e149406b80d5038e1d7c01987830426083c11287870c2e1b7c2ea85f1062e17fc3cf40d78016009c0e3875f00661e0c53781fb07120be43c382710482035a14fc80104a5089601987830016071c3af821704e2089400ec01d004a092a138c2f5152108960198783038e1d7c10b81fb07120be400580dd061a0d0c38d8225064609060e585f6844b00cc3c1821701ba04e4611824a83f7002c3c281c70ebe00d430281fb0f2e1cf4019878305f203743c38311082a03140f48793137e009c076863f0c320bcc10782a9064507ee3c28035094d071e00581c70c0a0d1411f80dd0e7a0c4c4c48696839700cc3c1878705e62e720e3c34100160374186418b8b9e12f42e6417585da31941ac417185a22a3a04dc2b10499002e00585f28063190c15e82410d520dd40898322801700c4005858f0b16164c3cb809b0ebe2b543c386a70c8a00cc3c189d30936127c3c985ef091a0dd4552820f0f160f0c386409b8016164c2c5858f00621c6c01987830f0e08fc0b88ad50d4e1914373878105da22a44e9849f069200a41ba82190d25002e04d858d0f2e15fc3cd80310e36161c019878302ea062c005878105da24f43c283470f3e2bac272400b8ae20544005830f0d89062e04d858d02e205d604d858d0f2e15fc2c0879b0b0e00cc3c1875f11a2004424f83bb0a6d035617a8ae481371e1c56a8b110d6e026c3af80330f062e4c56a8787093612340e3409b8f3e00c4019878315aa1e1c58886b70a4601ac3c286a701aa19143cd871b0b0e23ec04d84bf0b36107424d820d091a0dd204dcad50f0e2c4435b8523013503562f782f305ea089424e403181aa2b5401840d593520352018cb110f0e00c435b80330f0610843438035093e17dc29588a906bd00c6018875f00661e0c3cf87871622186c36186b10b1e05c416e8adf06e20dcc3648175179613c2018c0330f061e7c3c38b110c361b0c353869f0d6200c42c783ad0f2e05d40c585ff02022804364418b8f26170c2d685c507ce0fb45be878a82eb00d409a83f3021e062c21a40318f0e00cc3c1879f16221a9c34f86b10f361adc0e58031135e043c161817483972e4c2a18a0103570bcc0cbc6c90dc100c609a86050b821e4c2918787093e0b5401883ca82e300cc3c187970b0e08f40b887811152074c2ec41718c06004a080c5fd0bfe0dcc27840d58b1a1e5c2c5879b0afe160401987830b0e03543c081010ebe234400885368203180c53240d58b1a1e5c2c5879b0afe16042c380330f0622a40e985410ae20044468875e80671e440198495066a1e0419e871b06761d7c06a8a5d14e503563c88033092a0cd43c0833d0e361e742f980e914e6074c5b54033892a0de424a80d50e360b7c3af803303a60e8c1588ba881ab00cc24a80d50656072c0d5803303a629cc3c840d582021444019849503f62c7c01c80d50d89040601981d30f2229cc3c040bd8b820e92019c49506f200cc196832f04e203641ad4033865a0cbc13881710a8a0cb424a8781065e0e8c14f8407041a00cc3af854901ba060c0be80bd032e02a2019c3a305be0ee42b2810100662b722a4c2b1047e1e44124884f13ee1e722a2cb37092914461bc8494867f08b4111833e897f17042cf442f885e10b420144bd816e)) (q (ReplayFast.packedGroup 6 0x53443d40618c4e1872021c21711961dd446885531122063c28f806106ce010c08884a502760e3c27f413b9656093430b8c6d0c39010e448806111a2147c2f682171196063c2a9814d0eea006c09a816706ce063c10b8043027618cc35686470d4a140c1ba83e3018e0fdc455838b0499010e021838d16560acc18182710c2d059e1b3821702ce0e3c0d482491656197c0f34167842e04ec31980950d5a191c33186a50a060dd41f1800107ee2eba09dc2b90162140a030c06111a217b444882171196063c00d8135000e04ec0e9820303e2081412481f7070e191c0b38375018a031c45486e882cf063c20e86788277071c0f2806111a2147c2f58891042e232c0c78553029a1dd400d81350586059c20e81110cf20924595813b16bd059e11f816705220af435686a507c60fc4231800f1096173209dc8d10a3a224410b88cb031e154c0a68775003604d409d811102ce0a4415e82470d5a0b2435286db07c6118c2e6842f0b310b265bc867903620a920b3ca210ba20f8c23486a50c5218e209dc1db11a2147428f85eb0bda224410b88cb031e154c0a68775003604d467785470c9a190c09d837516f2129431b816709a5026e024809a8587085c0fb87ef12fa1ee417f849b10b1071e44882171196063c2e181f703a6071a0fbc249015e0a4425441c7800e07dc01d8061000e16744488365042e232c082801b05b60a0c0e382c9177e0b0c3de41c78686324c1508925038d0b2600d897d0e7d07de0fb803b059200243a742c980c2167416d828311220d9410b88cb020a2efc01682c38bfa137413583da83ef01842ce87f105b61d6c4cb8b4483cb234428f85ed042e1dd400d813503ca22ac138801d0a8e17dc45582710c860dd420e8886827704ec148803083cb17dc3f8806100361eec1a18c93192a20a438341c7876e14fa03cc0870f5d01860a681c70fd621e444888d10bd6085c4658105003608fc16181e5015602bc0e982c90f6a213c3aa81f70b7a345455486cd01062dbc030807885871fac148824903a60b0c3da82c986860c4c06e849b10a90b0e3f5823f109e13ac3aa41e5838e234428e8891042e232c0c785530eea006c09a86ad0c661a9434683770e0610740d883e30b0a1aea0e3c14d11220c5467a413b944209342e785d1016210b431c85990d5e189200dc4a70e9a071c09d8217139a232c3ba88d10aa62244085851f0a420a442a183e300b207940e982c30036115c1648b4119810b26148810b0a22327425442c3842e232c25387750e9a071c2a989cd0216234428f88910a420a442a183e303ca016409d852305920b0c4fc80290659071e2538529038e04ec2918217139a232c3ba88d10aa6224428f82c9842e1484148810b05920f8c34e86a50a8e1ab4026801d17190b26148810b042e0794161851109520e3c4d342c380b202cc05b89a70806007430f8a2b0d3619740f380e905fe0b220e3c217038e232c3ba88d111220ca4161810b0a3e01644b78511028a0ad437645298a8a14a200dc4a7042e0ca42e1813b047e006c1614545894e085c19485c3027608fc161877500370fc44b781e5001e0ad40e988cf00360cb2161c217065227343ba88d10aa6232c28f852107c6042c15a82c28a53085c253881710b6220c01a87f111a2170428f89cd1122154c1b28b3d0a4104ee09d85288a871a7435285470d5a007450041c78576085c0e3877506522cac1964529829a21e209dc4a7042e17dc09d89cd0eea234444888cb0aa60ca428f810f021614841c582b5070e187433586570d3e013400e83e30496269c01489f9037104ee25385f7042e053440589cd11a2224446585530a3e043c085852107160a442948543035a04ec04a867b171d150e619869f0c2e0f8c00e89a68a531fac4488217139a202c468851f1196043c2a9852105620d9443b85258b820e9a290c96f16562fca288c139026e007462882910cd513ae0fb885489cb0ac44b744bf83ee001a25eca9d000d129e10b8739029a23442a9872d0bda085c28f85eb0e46129c10b83e109360074256c27117f1129e2f587230936126400e82711501125e4e78006892b2354067448f81d62e4a241c2f70e410cfe19f84ea88a7246c0034207840e061c4c942018402001a064c0c908a511b6492800688bf174c14985cc88b7167400342678e6a001a0fcc57303f2099a227cadf0b5a118c234845f09c6139c379851d140a2fac1ab437b89ce0dcc5dd818d15f206520a4c14906f60282213c203000d027e1ef809e80cb043c62a8064866f0cdc003442183e2001a20ac72f006a2142203c1f9000d0f6e4a480a8879f109426b401988562bbc00c416f82de2d1205ac0b507b50cae263832a81db274c4df802701d90f3667c85f28797118c35886bb0d3a0f9c20080ad0a050ce656a8339160d0f1627786008773341c2d186a8875f01fc2708d070d410e9628f82110d290e4637f800686b31574003434586e61b2437b8c4e84830f046848240865b085c46888cb0a3e19aa195c7af062f00d438e42e585b6001a16ac059128e15ac20142d385961da2168c5a31a0e109a161c69f0c390abe169800685530ebc39283ce850f0f8463584ad091e043435d41b189c217f20d4c1a903621aa2139c499091a122c386426f853620e2134c9f503a617cc1e2849e84bb214420e87ca844b) (q (ReplayFast.packedGroup 6 0x141406c811506620cbc432820d06ca0f1405782490bfe0a4c254412f8d621c3433b82110a9e02bc1248bb1058904a60e68758811b216401a80850ef6204c04682170002001c094805912de0a4c1208877025e12a4085818916c904be05981f7134d04a640980850ef6085c4e68001025222fc447832505e61544087810b07c6148434e8293025e151a094c813010a1dec003821700020a6c094810f021604bc0eb80bf10ee014c12680b303ee0512097c03504422cac05984a88253085c4e6832305e604a462a8bb50a8d04a614d868b0d3a00d42f6855107c6184c2fd819306ed023609b80850ef6221442c80350fde1d6418a81351026080c41581f50ad221942608007025202344a1812e8253130418a80f506da12d414e812909ba05f42ad86010a0a2a3a097cbcd025d080e042877b10b2204c120887704b6001a0fbc0dd139d04de42c87590be604dc101882a826f221409a83f310ca14b409b849b0bde0fb40fb4137826a0fcc4328cff010a1dec296881301ce091c082813709fe1374237424798c61bdc11dc3450649080e2c380850ef62164409824110ee001c10189f70a7e110c06e87150305082e0708a1e83ef33fc042877b006a204c43b8d09123217cc129852b04fa1bdc0fb86e083eb043c1738a4905e60bd41f280650d3a28940268546810b02143ac41e792020f7c28041e58682114a090c121000d06a61f48006833307d40034085810a1cdc0cc800703521ee44f781cd8b7a10aa03ec07d000d06a642c8171110506660cc87ee810b02141a3816186321fba042c16101f21ee418c87ef05be1f5417680dd060a074c0d4836512560834042831911f506a618c81670fdd058618c87ef05be1f540b080d7800e2064034c36500d2035a0b0c1610f7105c611d800682cf2064003416191fe1904189415d8056143c2198484829b09ac003413b85320a6c49540cf83260732064c281000d031e2708afd0a5a0ee40648ad4817b16b400040b18c1e1b42056c731000d02962e084dd09e605c4300409b99261c1a043c703015a01e6059824c80c30ec41da855080632304003401b800e156c1d34001800217b44684001808601e426e814d112200c400d80010986085c19181050bfa21ec04380610fe60d0c64a87cf02b9018603084dd0bfa010c28280310eba001c30382a2810f217442a836b010e1f9203cc01b0086000426180ce80c3006c02180010986125409d80790fe600c400d80430002130c09a821711220da42a980cf00c213cc44280070b3a273c16581210f9d01e600d80310686010c00084c3042e22441b283a9056209340248161020a232a018c0310f7a006c02180010986125202dc2ed151e22fa018c0310036010c00084c3094204d410b889106ca1dd446880cf0a3e137427982630bfa221402d87f30b8212da02dc3890c9500c600d8135042e00c4448836900c2154a018c01b00860004261820b005b00b43f940298bda147c5fc40018002026c10b8079049a0aec43382b50496006c09a877511a2232c2f6851f022200c42a3801d0052241402d87e480f3026c021801b026a085c03c8553017a17441fb86391036029203cc00101360aec3f8805b8036000404d8867056222441b283a30686221c3dd8acf19da129456f40018136010c00d8135042e22444688553119617b42f5818f016200040b383870c8e016c1f08375018e01e202dc891042e232c0c780bd0aa6006c09a804302ce0ad431686230d5a1a9412382b106ca016c1f1801d094a22a456f83a306861ef20b3c0bd0b9e17442c983f708d6206c31c40bd857a108a03cc3f5093a2142000c01b042e04d404d88910aa6232c0c7806111a2147c2f6814d0496093415882bd070e0ad4003861d0c8e198403c83750002079c060885080f3085c04d8553049a0ad444888cb031e0af430e824b0162234428f8775029a006c08884a519de185c2fe801d0052241403c887a8163085c00d8135013622442a988cb031e0184468851f0eea010c3f38c1b022212942fe80b10cf20932058c6790b9e1744595859301622c6a030c3670576174412680b107ee018431c409b862a02f404d8891029a33d43f5409b8136006c0b387b9000e2adc4e74167817a0acc021801b0352131c0b341a9842e306c3ef889106d620ba0b3c0bd0566013c021847b0ade103c1dd89bf0fca22441b5885c817b0acc04d804f0086006c10b80bd0a4606a40f2816711d6131c23d840f077626fc3d741e58086026c15981e50353006c0218217183620ac3dc84c7068623442f68323020a2adc0ae40bd8352026c05e814d0f6907960f2801a8567026c43287b1112202f43f3836b10d1071e1658006817b006c021889106ca0d0c05e409b838e013c04d800710ca200c021801b026a085c48888d106ca147c131835d0fce1704460426385da0c0445581db0959026e13188d10a2e026a131c3190fde07c642c81030267001c1ee80c0813704cc04d81f110a904ce02182170b8233b42a984a50bfa04ca04dc2171836010c00d80070b3a07c441184c708f615bc20b809b0bd107c6003891106ca085c60d8043003625cc460810304c61f7a0e3c04f0086006c10b88671106053443c81c710b507961a1806380c6001a0e3c489183620b4263847b0ade218a0d4c14d10ed059e3d88c1b0f51023e04787ae8277) (ReplayFast.packedGroup 6 0x1ec4016863b0a5a138c1dc40ed8e3a033406281e901da1ec202fc08316de02a40e382ff00bd02b626d802c814f05dc102406b90b625cc1c4808f0c12170c289885b14d61ebc1c48161005a0e3c17b806b014e125c07986e306de02b21c7c7af026a033436b84d500190a8e16382a2871b0e241a4438b8dee09220bdc17b01990e0e0c180cc82fb05f4066437b868611b2198c7ef054e116c066833115050da64338367883a1f5a1a4c4bf01990cc61e8808917e10cb604480cc86330bac3f8417389f605ca184c7eb022e215216dc2db0fbd0bf620a87e685a7006418c82d2858b1534018404386f6010c16285fb12210b4e3dc888302062162162cd070ce10a9e3d18d3d0fe10a6e0a682d2807700ec3b2425b8e3226ac34b8309019a05b412d826f84de1d9212dc17b00fa096c2a6835a84df00d43b840f981f20332132c2df0fad033e0678af918410946055854c8427332443341fb84de064c0c54185881a0bb4182841103f61c040ec811f030a19ac0a0c667028106160d68c6f141105d60ea820f11522dcc50740df87aa0942049c4c501bd00b6049802c82e3020c5b781188127024c1c987bc81b3036424c81df0425047e09d85cf051e0a4449540338776292c01941158d5a1b1a07fc45b08110336066874e800f0abc00340cd819a045439f875b14fa1d5425e875b019a1cfc08a80ff01ba0c2453e85f316d61d5207fc0cd0e7e1d6c08a82650be5037e111806f030a047c2ac40cd819a1d6c08a875d0b8600fc0b88742819b03343ad81150eba170c01f8b790e8a1cec06f871701d22b5407f832d0b1616a436740ff85da0eb40ba80e511520754121866b063a0ca206fc75b022a03342e1875d007e040c3a180ff02521d0406080df04f202343a884f30246130c287847704d30e841c140cd8eb604543ae85c3007e1d0c5bc80ff0e8a0f342fb8a7d0be632b41a4852d0b161d4435382690e761c44152880519de03ac17e80cd0e2e092449a820f0e8109a63ad875d022a29f43aa85c3007e1d0c27c80ff055e08f44508a9904d1052e2c585f2822b1d6c3ac81150e86052c39f82a70945052e19881158eb6045439d875905c20e24060873f053604560a5873f0eb204541628754825f0b9429241158eb20d9c08a85c105ca0e9c3ac8367022a0b9409785870eba1704120c3650bfe16940aa85e4822b052c39f8367022a1d6c1c487450eba17dc2968d03075d04563ad87450782090408a83430e2d0d9e0a5873f06631d643a18331058b03fc161414b8eb21d6c15382c502950a9e1538650868b34244cd85ab13050cbe46e894d0e050a6e0f2873a81ff1d6c2f980ff0e860a6c1ae873f065e0cc608b875c865f109c2bb429b81fe052e251874281ff1d6c2fb874507121d6c14d875d01fe1cfc19a874106861c5c1a0873b000216cc2f980df017a0d7c34286890d72052c20d8b8b0b2e0f040eb414b8e8a01fc30d87551622037424b40ff81fe04be2f9875a81ff0a6c39f875b01fe1d642c7812e81ff0a6c39f80ff025f12f43aa40ff865e1c5c2e185870eb61d7414d873f07121d1428b858d0b2a0b9407f81f306261cec0e9820103de342453a86d30e9203140978c470bfe1f642d285c1029503fe38b85170b860a6c39f83890e8a037456a833103a6066410080150e7603fc062812e86630c2c39f432f8b0e0a6c39f82a105ca0cbc07981210da50cbe14d873f05420c4c0f78c930da50a6e14d81710eb50a6e14d832f02521c5a197c29b062a1d6c3ae873b07121d140748ad5058a1d642d686cf0b162de4196c8050d4d0b16004875a85371d6c3ae873b0e8202f40048758843317ac137409588ca2c8c4f3828f095100f629682c50fb213840d8829b0772168c04a85470ca61b9401e82190b710b16353880d0a5a1ac41dc839914e618c2153c0090e9d092e3ec84e11a0e194a05fc2a70d9102be10b80611762092c0578249009a0b1405f8c4f0ced0c9e170833b0041075e0eb8217059d0c8e42e803500590c6e1c482ed0a75049609287cc85ff11e426b42eb89b21ce216dc727006a208a16ac0850ef5003600b800c84e71efc3e580350e3d017656b85330a62164428d8272802b0f2402e400d802a003428541f987820b52003c1f9000d0b4e169800685b32a1400342d788fa001a0d7c1af000d096612c8006814f029c00342a18542001a163c2c7000d0b2e2d780068593113400340098012001a161c447000d0116022800685770bac00342b9864e001a159c5c7000d0a8e5a18006828f051c003406780ce001a08cc119000d0a762208006853316f400342939432001a145c3d7000d0a263b48006850b14bc0034283906e001a140c7f7000d09fe3a3800684f3156c00342759022001a136ca7b000d0306060800684d728f4003426391fa001a03dc07b000d096e13c8006848f09fc003423784ea001a041c083000d0886136800684230a240034205850a001a044c089000d080e2d0800683ef0a0c00341f58516001a0f7c1ef000d07361028006828b0b5c003408d85b2001a00cc8590032023209bc8bf16ca04144bb831a8253155c003408d846e02343f7411581b22edc24f40d991c6127a046c737068619a200cc8830eb2216401a87ef011a1f5400381af110a13e409487ef000e06bc042877b066a0c4c2b081d303de05ec0c180190a12))))) (q (q (q (ReplayFast.packedGroup 6 0x4fe09f81ad0cd6050209fc13f0cd611a4281425583ba0d12122c1f504770cb45a24141881a050211bc3c117ad05ce082817280ab0f044de8b8b13f216242c880550d7507861e08463171627e41fd805507ce237434f870f08bd06160748184833b0f240f08916828f051c0ce422b81f230f20b8c0f502e1082609a8318840f01f423f420580be00ea0fcc35d15b60e0a0dfc867098220b40fc885a837b0b94451419d8fbe0f0422a419584de1c620b8c0fd0a150566151800c82ab05bc28a414d8546263a09cc5eb091a0efc14f402b86f204da00dc02b003502a60b584d701520534136401b8fd6215443c801b071a1ed2017c07d070605ec0b684d704da00bc09c40f7874609e40b5835b044208dc0bd80cd01ee03c41e7413984420f3a09bc2af138104be08180c104f20e7c07dc16b067d03ce07482ed05ce0164512401b803621e2011c07b08c627241de84fd035a137c14d401b80361ccc01180fb01e61b34015837b0fd5008e00d8733005606f43f5401b804600b40b8802b0fd60564016801b06ca17fc2d2802307360e740aa804d94d61792011c02d00561fac0ac83350fa2006c1b283410eee202c0b285ff0fb2013443b8b8116f225fc3538a0118c60ca4579820f0045013601587eb02b20cd43e8801b06ca180426e85ff0b4a1074430839b073a0d043bb85f30b0e15fc2f285e108b201342058137030101363bb880b104e067402c842f0235006e01587eb02b20cd43e8801b06821ddc09783231016065402681650b860be42fb885519fe02fa026c02b02b21fac19a87d10036170c09783410eee0c8c0b2819502d20134587824f004a127c42a40bf817e060c37b81390475065601587eb02b20cd43e8812f06821ddc17c880b140206b46318053020e2154073827d0a062d7c05b8b5283071bdc0b4824c817f280424d80bf0de905a610284a8825f00ac3f5812f00350526270811c803721dc01587eb02b20d043bb83350fa20be4405801b10aa05a4016401b80561fac0c1814902d6006a0a4c02d00561fac0ac83410eee0cd43e88877083a02f4430835b029a06fc2df8148830713e4016817190aa00ac3f5815906821ddc19a87d110ee0be4405816996f205a4087817082d30eb40e180e101ce060c0b48163041105a602986fd02d1060e1b98af9030606541928b8109da07b6107870c838710d457c813e82e32de41d6810b02e22b540cd8329063a18045c0829883371ab425886c7020105c60858107075a039c09c81630d521a041af85f682c70ca415e820f16c105660ac830c82b705b40bd415981fa0912015c389061200b2014c5c10055007610b8271003a05641f180290aa1056634e86a517ce19241ba411d8a5a0b4208dcb7d09fa0f9c27086ca81bf161c0fa408981121f9a03dc05913f100be03d843f086600bc0fa409f810603dc1c140938efa20b443c8573012616ec433809f00de0474308885b0fae1eec06f84c7000e1fc404088ab089603741ef893b02b5037e2b9811a813f1df441685730b76027c433409390f21df4416820d045a1f5c049886701be056411687d7044e066c3dd800702e21fc20acc22d0fae089c106816300de131c0cd805f0f761fc41a38a0f020a070c0ac4163845a1f5c10680df8e72043c06f83188127089c43c85730b86024c0b1831881bf283c4e887ba8127037c049417181020bb418180dd04a9027e39c80890fe205c43eb885b013e223208dc06f0c22017c3f883470af20e5c2b281ed01e2046a0e1c0f701e21c1a0cdc30f040e1c1a0b1c1630f760d043b3894a82c71ce411687d704560834507810f10ce16fc21e406982ce0b7c3eb88a901ba0d1c034415f85be1f5c45480dd068e01bc0b1841d10ce13140af8105141e083415d859b09f1035e43c806b0fe2035c0e183010336260c17682650e71070e3f882af03860bb460887d683871fc40e9882d0606070c42d439380fa1532036c2af03a620b427c857504be083403683a306ca0e0449587d680db0834416806d0ace08ac3eb85170aa210741f141c381ba0abc553873911420d1c2c184f90385035e43c806b0fe2216c4ad8c830e72037416f834701ae1f5a1c7c16d02f90e1627b802a86df022417b43678efa00043eb431381f20c4a156c2ad008d00360068a8283a308840e8435d80fa033219fc0cd046e0d6a19cc5f70fe1067e25d819f09e90cbe0b686ea860f03a422889f485df0c1c18080eb05de1c3217fc66b0ff604c421a42eb81fa03d437541a381ee03c4375417f870a05ac0d140cd82fe0332151c4d5019901f603e80cc82f305e406640838106033207bc0f7019903f607e80cc81e303c406640f581ea03320b5c16b019905b60b680cc85370cbc3764299960a0ce211ac52d0771087e28b8418840b0dc459241e987a619420e3c1870469063617283dc83070dcc0c6417186760cfa08bc085140501ae08b806a82a7054c03540ed80d61f92044c03500d502061ae80cd01020a6468e80ed168a02240c140ed85f20d7402f816e81030d74175405f8102017c076806b006a1ce40668389053200b468e811702a605c438381e908ea34441b34081810201aa076c7bb00bf01ac01a85f706ba033438e8299043e03b4374808316de17cc2c382a300be020601f802c80bf0a6410f808316de0a6c02f808081db1c7406681e901da) (ReplayFast.packedGroup 6 0x1c3c1ec409b805a011c03587f1008e1ce4094809a81c7083c179837481970d0c07c830c813b1e841a182be80bb006c0ee848f00ba0bc4071830480bb002c016801b0d46031c56b804700d601741e386b3013a0bba04dc047005a01ac3f887390fae007c02385c3001600b427c806b0fe208bc3be801b03ba27ec56b815e80ff02ac2184047808e08fc016806b001600ec06580470016006c0168b710be616542c685f714fa01ac183809b00fd032e1c680ca81fb138411a40fb82d20e2a023c00b003629f402340eb831a0302065c00b005a006c2968b710bee17cc2ca858d00d60d7c005802d00d61a14343861b0cb2138443e85a30365032607d827881070e0c026c32d0fb9002e00580ed10b601340e440698f5e01a4146806280d3023c3d780ed03de08843ee830b065a0e840644063870605f404187288017018c2f98063005a03ac035800b00d2040c0f485f680d3002c016806b0f46018c00d858700d224643ed80cb01fa07141518a828197077c293852b0272094c065849c81d7018c2f9801b005a01a4035800b0fb6120c031891901d6161c2958a730f4603f40ac81c481fb07bc09089b703a103ae68481391692094a031c02d0016088a014c20101fa0c42005c02d00d603ac0a4811700160b4c0998154801700b42e0806300620b141b2848100fa002c300815709ba00a208bc14901d6013400c81170e6e29cc0aac0190f710136026802c8293060c075c0eb0292220c2e0806304760b14240800b02ae05520a4c0eb003601a4016806b0e72342440b888303460b942e0819d04761eec1d382c50a760d9405586e10bda0a1411083530ece05ea075c01b00d200b4035814903ba1a8c56b81a30e7204a43eb801b03ba00b44fd8a87075a0bb407180eb06c21a0c34286170cde146c48141a384aa006a0a4c149003f007c3dd4149829206761bc816f0f760cd41d1823b04f205ac0664149902e1ce43eb814902de08ec00d8383033a037467e882c829300b4034801b075a02f46848149105a05bc0cec23b005a01a41d680bd00d606741c180dd0385067600d81050216043c0df836d10cd05262c48591078201644a3820b0806172c2338b5303c2185c0d24069805a06740a4806b00d21e8c3b281a311f603020d1c1830339067e0f48482833b01a411340d38346034a034c02d00d2067c0c18068816f023413c816b0a9a0cfa034c149003601a416a87bb05ca17043be88a10e7203a453689ad10ce20b4260847b0aea19cc28a40698efa00ac0a480b70f761f5c03481d3027d02de0a487390fae006c5b8819d17ae0f1c1e48b710f7602dc2458a78833b1eec1768700829300b40a4806b0eca06743f888fb033217cc2c381f703ea0cb413f41c585d6034a0cec149003629f41134149805a05240ce819f85aa013617285c1074e0d942ff85a5009a1204162419d8292060e53e801a82931df40eb8019005a1df415781f306820e8c3b3836505ba0b2205bccff016e29ca0a3c5a504cd04fe1a382af02ce0d942a68363125502de00d81d9005a07142a3870d0e1e16a45c08ac90b9a02dc364411d8fb625fc36741078d6207b207bc4670805036e00d802d02d22d5c02c8995020e060a06bc2bd0435034e1c1817d01060cba068c01b005a163c28b85ad05ba07ec56f40a385da00b400d85170be217cc48f8595029204743538beb01a2276c2fd832081170b54023877101da0d1c172821f01ed011e0238021005a006c035838d01460f042fb8b710115028e016806b0042011c1c6801b16e200b42f9858d123217dc03fc14900fd011e010802d05aa006c03587650fb623ec06087a3008e0f042fb808b971601fe681807e808f0664016806b11f6034c24185130fb61f7c04587bf04b2036c2f980a30b0e011c0e7408b805a006c2f9808b1232161c2c681ad02921ac40e786c914bd034e00d80c10f4623cc0cc8146811717cc281858708b20b5a010c02110b501b60cf84b4804300b403580210efa1fc40f287ba80431df416a802d003601ac47d80d300da0fc41e08b8b0dba022c26783b30fe214ec19d8739045203a44828021140e07044338041073216cc528408b8fe20b7c29d406d81a600b403582d5003604fc3f8873901d214ec19d8327076606741ac851701ae16ac18285f103b201b4246808a827f09943f840d3805a01ac47d82d500360bb439580d3078234a436e81d90452161c09f83b30c2e1a0c39c836112b508a611b801a827f006c69481d30fe20d1c1d1839303e9034e176801b005a1cac035813f07661ce40748aa702ca22a40e08ad503b20d8406986830a3203540e2413f805a01ac1138347105a01bc2ba82fb027d089e016822380d61fc210fc54d00fa00bc135822883db1b2430041a7887a29dc2dd405580aa069c34c41e187ce237434e8c551755075e2e083410575018610b806103ad06ee07c872c832f0bb40ba80e5032d057e016841d10ce037440b8135003601ac694848f01c629bc41683f9093213141e381ed059904fe016801b1a52057c41640d98682096a04dc3c101b1015650081c115aa1ad4335824315ad012639c801f85420d0c236809a802b1df41a081f310b606ec06e8199055e205c2068015044e098c12f8049044628940f0882c802b103456a81c10a2e222c02a813f043e00542c4801f13e21ad20a0c32d0889)) (q (ReplayFast.packedGroup 6 0x3b40c687a3006a0bdc01f81c9010601bc23d81a1028a07f4130407387e2024a032c489021e184c0f38a4909de0dc41f284350d3a039c039806481270e2411f81c5055e020c0628085012606ec0abc0c10fb904f601e81a6826706fc09e40ff8306060421e817b037e08c407f85be82131b245c040eb81f20082067ca6b0145031e034808a817f0e2408180ea8047008c016405d818a1f72019c2ed01d2059407288a91402075436c83710dc1008e01180ed005e00cc024c7f1007a00fa019c02f01da17cc2c38013007a00fc01d402f80be1fc401d85f30b0e0712011c02f0046097403f8368804700bc05f805d0fae012442d88170b0e0e240b2803d0032069c416846308be17342d480230efa066401940bf805e017405f80488027066400940bf834600f40e381c5105a006404d877d077601ea02ec02f00ba01fe0e3813301ba008202ec02f05f2023c01e84f8805f04240ef80bf0942075c01787d70f7620b442d881702ae13e444180c7019e0eb45a2842900ba2cf451086ef0afe02c202ec36500fe1532017c135005e0e343ff87cb1046055c42c83cd16f2033c23183ad00ba0f2a0abc01105ca055c09c80e3065a074c0df88a9084a03740ad402f83c20e241fc802e817f02fc084c5870be6073a05fc4a103ae078405f885b0e72205c3eb87bb105a1df407480591402082c0cb40bf83c20d341c480bf07660e3415d87cb0e5a1dc427c82ed01ca0b9408440bf8f5e1c743d087a50f521d842fb8cff05c6059408d802f017e13842d141e183920abc0ec81a883af07140eb41df844a09741c68368805f1eec3d087a50f521d842fb81df06be1a0c34086890d3e0f9c50682e90d921be401786b282af00440ab41df8be61eea0d3c183034d0776041818d0392069c09e40e381c6076601b81f483af060c13b82ab0309073e0628b44813302642e084810709058e27c827a8237118c2f985930b16046a019c18d006501ae03580848067004c01980de8037006c0b140938036024a005c331001500ce019800a839b073400541c9880e002a003c0070015071e213800a835306a400541c58596002a058c01b01610706141800a837f108400541bb85b2002a0dac01b055103fe07f800a836712bc00541af8972002a0d2c1c70015068e19b800a833b07fc005418d847a002a0c3c4cb0015004e009800a830b0fbc0054183830e002a0c0c437001505ee1ca800a802300440054179853a002a0b4c4050015057e15c800a82b30acc0054157836a002a0a7c14f00150546306800a82330464005414982a2002a09ec8cf001504e6145800a826727dc00541219486002a08bc01b0d6d041e5bb800a81fb006c31a40fb803619f2071c3910015038600d88ea81bf14f400540db8a6a002a06cc56f001503461ea800a818b080c00540a98a6e002a051c5390015026e29f800a81171504005408388b6002a035c571001501a61e8800a80c315cc005405d8b52162c2e640478466074201ec2c30015008624b800a803f036425e800a8037148c005401580a20ffa005c01501da00543ff801510b6011c005802d0036007c18a8389002a00f43b8805d03ba3244010405d8712017201ec02b003d008653e85f3123e14b413e80210b2a092c35d8b57051e0b3a017c5b50bfd008600d802d001617cc48f85950079007e00a87cb10b6007c3b882af00421ebc0f98199010601a2010c01510b60e2402387cb003e00bc0688771055e04d4005802d083a214405183f10082133c60f802100c100be00a87cb003e1dc40358859005e1ebc0f981eb051900be00a80470f96007c03588590ee20abc42d8389005e00543b8801b0f960b241768411005a0054005801b0be6247c2c38595007a0a4c06286e2810705e406f85f280d700540c1885a803f0e2400a885b003e0172034c01500d1007e00a801f10b5018600a8082808f00543968129002a1cb4023801500161dc4045822f0b8613e2023c01510b6005402387ca80bb00b4005801b0bee17cc48f835f0b2a1a1434080fd0c35011e0058015003e1ebc04781bb005e13e200fc01b002a077445480dd005e007c42c402f802a0b940108082802f0cb400b4021801600bc00a80a9009a05ea00fc02d0016006c2c783ad15ae2de41e683d9140a041a00ac015008e089a00ac047102e007c016800b008e0054010806b00ba1ce40d187bb066a0054023888305ca188202ec015008e220c172801f0036002c010833d07460dfc03e847f105a34bc3dd831303a634a202ac64501c6185a00fc015005a01ac29d801f008e00b4035800b002a008400d81a30f760594684888305ca1074433823b00aa070456a8a0101b605a4030882d030201744e68249056e074c142831104421d9a02ec20d0b750156023802d00d6002c00a802103461eec06e8c2301c2002c0238015004200b400d81651a1201ac13e80fa803f011c39c801f002a011c016806b0a76006c005802103ba0c6c4fd8a6f02be14642f84015805a011c111801500aa170c023800b09f2158c3be4015805a011c03587f1002a011c40b40158016006c02a809b008e1f5c3be81850f7607cc00a876680ab00b4023806b0fe2015402e85c3008e002c27c81af0f750156016801b0016026c6848047102e1f5c0638165075a04f4107811701c20bd402a4117841e002c00d86f70c2e) (ReplayFast.packedGroup 6 0xc0728175042e00044888ced139a04ec335861700a606b4619824c8007000c005822b0016000c0838003038e0c440238022801700b4001800b007a004404082a70035004607687a3005e00fc008814d013e012c09986e901e20e3a025c0110656069423d87b10a1a12242be403d801604a4001400b805a00f41b78003009603b43f887a3054e120c074800b0fbe054c3b2835100b2265406081050562182a005c00306de1e8c076848301d22b543ed831500ae1d941a8800b16f218540318131023a01be402858b0d4d018e56a85ff0c0216c425881910385015e00180ed090608b40d7818702f616941ef80890bfe29241b28172809700f4001804b06f20a5400a803900c60dbc1a440398376263c1518038802b0dbc3d7805d0fba005401cc32d016e0e0c06681f500722b6a025c03d06de01bc02b836f069206ec4c782a3009501be3d7805580ba1f7400a804b80d211c40a0403d805e00f40018379052a015402587bb00c71ce4416877d01d201644ca810506660834591824d03a60ac40e7824480970e342968b710bee0dbc38e87610f522f1c02c811b06be0554341804b0d3e074c1f38095080101560178003052a0de401e885b10461cb43b887dd0852015400884f910b22cf41e6807b148a2c3c2c581b480ab0cb4062813902661b8c0b680cd087202a201ec003005e00f402a8057839e05a45a24055830617cc1d58587071a060c3d88091087a12cc2d285fd09ba331c374804981a20734045403d83061f7403480c5015100a615d80b70746153403e827506b9008e0b882ea802703d40104003805a000c011801310b601240e3816f047602dc0e781f48027000c0098025838e019a009c0030026008c0128055007a071c01f80eb069e0c4423682ea804b015402b81830022006403180cb038e0e2417c83110052037407a8b0500de0094393406f960a2b541d681c30216043c04c819b0d7a0ca410681d080af01540e380a301be10ec1dd8057027a0542031c1c71355015e0e3831101ba24144f1405581da01540c182f9011e071c02b80db006e07d41d0830a80af071c02e809a80ab071c02e80a28027000c0f280130332063406f843b0dce0032028c1270161012e00882e5006b020c071401b83d20ce200ac2a302de040c3ee4003805a01bc0118063000603b400a80810f7e1f6c3f88339054e1f7c3b282ed03d2030424182b101d20164079899b049a26545d5820b19de0c743608b08802b03b43d187a10f521d8401a803f06d600445f085ff0b4a005400d84a107d6025a00dc7a50142083418f832505ea2f9c0c8881e802b004400a83df012d000e00d83890006012c1a487d6809701bc01180630036000c1c6877d105a205c1c4804b02d61ce2025c2ed00b22a9c07281750416300a013c20f03aa0922002c4c309e6048c134815c8007006c011838900c601bc3e5885b0ee2208c07388590126000c0a58027026a0eb4176805106e6012c31e8057000a075407788a880a3009c09a83ad05da24ac3fd820f0226015c025402780a2076c12788a9004e100c2e585f2800704d41d682ed0ffe214426180d3000612441b9804b00ae001402a40578ffe03ec30b85f1092603240da86bb00ae03da025c62b0caa18740db805708ce0af406b80b90b2601da001c3ad05da000c02881db049e22a4025802709220dcc36488dd0d5a03f41fe86c70be217242fe84d109e1034e20f858b0b522e0406b810106e60452064c4290fb9024e3b887cb0ffe0d3439680e502ea034c064401b80c601bc01187a10f761ea43b0801b026a1ebc3d2838901ce1ee4012c093091217dc1af86830d0a1a0406a802501fe18642f8811101f60c842c580d70d9100965bc83c3004a2e2c06b81090c350356179820f06aa1b2418f4025878601444828403004a172c12740938bee0d7c341867f0d3e1aac1f3801500aa001406a80fb083e024a07fc2f305ea186200ac3c30029039e00885c105ca020c1d38a610bc1006e03787bb00c61ea401187a10ec21c743d7805904161e941c480650f720eb404c810f0c2628940a184ef01ce006c376409980b2082c2fb835f0d061a0434f83e717062df41e184670356185a032c5c10379018e037802307e2060c03180ed013202043df87db06720a9c07f87e700ca067a04cc0ed0f461e84195803f08f62f8426e814d0a19018e0378023025e0264031816b82de08ec04f838301e21c1c0adc2210381018e1c483490f96018c15187dc80c701740c281d3037e22a406e8062813302643dd41578b8211ec17280830bd102663b087a50f5e131c1c483f101fe1ec404c87b916f217dc1af86830d0a1a2434f83e5182e13a427786b3070e162c2d485ce8133170404c82c4825f008c1c4806f069a055c097885b102e1ce43eb877d05da0fc407f82e710cd04be1c482bb01fe04bc3e5872d10a231941b280c9874609e4064816b05460a041ad415783060fc43d787a10f4a1c7403280ff0f6101be037802c80e70c5c3d1406f80de01cc0768179007e1fc43d182a702a70304163816b019a00dc12381a880e701bc03940d386ca15343fd85ff015604ec33540938b520402039c389055e078406281bb02ae073a037c02d004601cc0378081054e024c16480d2810302040a9409381da0fc40c6836f090609cc3ed80650fce06740ee81c480df))) (q (q (ReplayFast.packedGroup 6 0xb942e0800b00b6000a004c015000a00d40018009017a009c0948038804f002411f8129004d007617285c1048200c2004c389001207c400183890b820b9400e83a70636295429d400980061ee42e0808305ca09ec1d387a10a9a0df40048000802b001401a80150066001c39c87bb105a00f400180590b5a1dd41f08c2b008a30bc12b835708b900f600183890e72001c41680590b5a17fc56f818910b603a45048b070d861b1c1c3865b0ba2119c0dc4033806a001c11f88830b820b941d3806507020dfc240807d0186046403a401d8b820b9400e83a6802b00d4019838d002900e61c687ca806700d401c401d810617041b2838106fe17fc004c481028d0016002801d0012000c2d6800700a21dac1f082dd090e154c18e8763067a141a004c04100661df416a803300121dc200ec003000e00141c480430b5a1dd400e877d0ed61c642ff83e1186e121c60482570aa6043c086851f052e08740c586650b261ac200ec003000e001402185ad003a1ce441683e1090e0b742a98105021e0d9410681e30fad007600280430096000c2d680070f521d8438e8487021e1e8419d8506800b00d401e8047003a00143b98125039204fa002c003000a01343be40058b86001c1c480510ee20304046800504f10146001804d9a7e059a00ec035008e00f41c4804d003a1df2026c0030b5a0e24025873910b603a42fe82dd15aa0d940c984f1026e1afc3eb868106c222aa025c2af03920e24060805d009a07d2023c003006a0b542e0808305ca010c023877300d60d1c2f082ad0751011e16a85c109860b1405285da80870b5417280350b8200cc1d3837900c900f602080030ec20abc0e485ad07120b7456f8365032604dc3d083710316161c01e404180661d8201ec1f5065a263a01ac02d000601042d685c309f200f401a8213045e24d41b34035800600d402085ad0eea0e3400185ad0362001c1c487bb0f522de42ff814b08c614b435885d10a0619dc14882a501660b02020c003006a00f4020800700860cf4023882d0d2224d443340478012058a021c041008e02fc3be80030fae04d41c48042808f000c0038347010a01ac17081c902b2020c12f8037014d01063dd80070f5204d41c4803300820cf449a80468083000c3b085f30f4a1e8400082170b6e16cc29683f9010e161408b403d800600d401e80410b8613e42d6877500a606c418a85630096118c4a9838d0ba21ce43be82bd056a03a402c807b074a2eac4ca861d085e0f0c4b5880d00a1014e00185ad000e1eec3d4871d06b22de42fe814b1796118c19d8a050ba20ad43b04041808200f401a803300960e3439c88830efa03a44ca810500060b941bc823b074e0a242558ad0808300d4003871d178e1ec42678003000e01040364033800e00ca025c007071a20b2022c00318d617ac6044035800600d40038823008a0cf4348893510a10116001800710461ffc02084cf0e5a1f74214806d10a20f845ef84e319ca16dc022404780061ea434887b0808b16cc143403f837e028a019c08505c200ca01ac003007a04d401a83890f5e1f2c0218770807b00d401e80030b8613e416e8365008900f6001834d000e00f418d890b007e20b43eb873906ce1df40ba80e50b6e244467682170cd617ec11c896e807f0d3401e831b12160e2429d803f05ca13e415d403f8006001c1d183650a9a24442ff892b0c0202ac2f9876b0b6e16cc2a582e9140900f6001800707121d843d087a90e3a1ee4000821702ca16dc4b782e5095209441d140358006001c15780330b860b7427c8a8e80670724042806b006900be0018083039207dc0bb825e804f009c001402b823e062a013c761017a1e82003c0270196001c015401b817a002e09487d6800f009c09480270712001c04e83490f95001e0058027000e006c0168003017a1ee405f8858800f0e24003801d0ec1009e0058027020e00bc17c801b02aa00b400181c7017a019a017c1c703ca26aa013c0270057002c11d81cf02de2d1423880690889009e0058039071a0e2402a401d86921dc200dc0d902ad002e00580cb0006002c00d81350712001c015801d102e1eec3be87d706ce085c4888ced0276063c043802f110602f41bb86790d16009c0e5402f8b4a020c17280d90bc61164600802c8057002c13d84f9067a0b941d1820706fd007600183f1026a006c0038b71003a00ac1c48349013a00f43dc401d800600ac1c485c30a76000401685b3083a17cc1fc801d1622045a015c38906921d8200dc1290006001c3b8801b0f9600f442c401b8006001c1c485c301060b9406c853b0ee200042d285e308e61f72005c00b003601fc0018107002607943eb80290efa00f44414029838e020c06c8149011601241db401b8006002c0148379005600bc40b877d110e053c00d8882805f0e34001802b062a0fc41c4871d0ec200b40dd898f0bee14b45e3806906be1a0c05481210d3e038423083e317960d5c3294029801600a440b87390f761f5c017877d006600b2017c011168900a6005838d000600bc1a683f107121e8438e8761000200a40e980af007b02f40164029837600a426b8439013500be0e48061019d002e0d9800300161ffc1bc802b005a1dc43ee812110b2006e27c85ad089e2cf42e8400b8f961ffc3d7872d00161dc43ee80118392018406280c68017) (ReplayFast.packedGroup 4 0x17f45bc813109ba001c004827302be0034008832d03ea143c16384cd025a05fa004c0e90056162c5368298800f000c07485ad0bfe04c45e5800709360864329400780062de42d687750bfa139c1e682dd06e200ac2c5844917921aea000c001000a071c0418013004200a4011809b006e056a000c0050006120c076836f00e603a400387f1054e00240ca800105fa013c48283bb00160b6c4d383e1016a003a005c08308f60364024841300e202ec0fc4001800a03b41b780730906001c3f880e9001206541a880010c2a003c00582da801f000c07489a717561bb4060821509c9002e002800301060364024803f0dd604ac2644009800a00243f84007800e0024002803a800300142418007000a000c076848300e603a413982ed06de1f6c1a583050016003c0ca8001042e244407281750b6e0dcc17f86990e1201e2007c5c300d60514017400b800a03b41028009828a0302003c209000b0014083802d000e1f5c0018009017a001400381e50ef9001e0018015000e02f40128004800f001c002801901060072003c00b002a08fc00480030b86001400381c7001e18bc0514009800a071c17c800702aa020c1728008802b00540658004802b007c002400b800e001403f88228013076404d4005805a00d400280150012000c00d87bb1106)) (q (ReplayFast.packedGroup 2 0x140f48000801706fc11080170421001e0008081000d0026040802c800f053404f4003800a03b2000c02d000a03b41b78319000201fc3d14001800a000c0768001063205842418b790b5a0dbc3ed80e915aa001c0ca80bd00de1b3a003c003000a072411f80ed090603a400081610b5a0dbc2ff81030c12) (q (ReplayFast.packedGroup 1 0xe001800d015a0014006805f005a0004040816d01e205340be4005801a002400281610106003402f802d000e002c374400d800a0a9c3d187f10bee) (ReplayFast.packedGroup 0 0xc01080f90001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h28 h44 h46 h52 h58 h59 h60 h64 h80 h93 h94 h106 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4086 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,Z907,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨Z289,(R Z4161 u127 127),Z289,Z289⟩,(R Z1123 u94 94),Z2057,Z3599⟩,⟨(R Z490 u106 106),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3916⟩,⟨(R Z703 u94 94),Z1585,(R u37 Z2706 37),(R Z3999 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4104,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z942 u3 3),(R u37 (R Z1888 u5 5) 37),Z3328⟩,⟨(R u71 Z328 71),(R u71 Z1163 71),Z2170,Z3647⟩,⟨Z525,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2511,Z3945⟩,⟨(R u71 Z751 71),Z1650,Z2798,Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4122,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z971,(R u101 Z1940 101),Z3422⟩,⟨(R u71 Z370 71),(R Z1203 u22 22),Z2254,Z3753⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1431,(R Z2593 u122 122),(R Z3963 u14 14)⟩,⟨(R u1 Z821 1),Z1726,(R (R Z2858 u117 117) u127 127),Z4036⟩⟩,⟨⟨⟨Z179,Z4141,Z179,Z179⟩,Z1019,Z2026,Z3491⟩,⟨Z444,Z1226,Z2385,Z3822⟩,⟨(R Z597 u80 80),(R (R (R Z1524 u14 14) u22 22) u29 29),(R (R Z2646 u113 113) u123 123),Z3981⟩,⟨Z884,Z1773,Z2907,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4090,(R u65 Z19 65),(R u65 Z19 65)⟩,Z913,Z1858,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨Z293,(R Z1127 u94 94),(R u57 Z2067 57),Z3604⟩,⟨Z497,Z1328,Z2473,Z3924⟩,⟨(R u7 Z713 7),Z1606,Z2754,(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4109,(R u1 Z45 1),(R u1 Z45 1)⟩,Z948,Z1905,Z3359⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1172 71),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3663⟩,⟨Z532,Z1375,Z2551,Z3949⟩,⟨Z768,(R Z1657 u80 80),Z2808,Z4022⟩⟩,⟨⟨⟨Z141,(R Z4128 u126 126),Z141,Z141⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1962 7) 37),Z3430⟩,⟨(R u1 Z392 1),Z1210,(R (R Z2270 u106 106) u124 124),Z3767⟩,⟨Z575,(R Z1442 u124 124),Z2610,(R Z3968 u14 14)⟩,⟨(R Z833 u145 145),Z1732,Z2869,Z4040⟩⟩,⟨⟨⟨Z184,(R Z4146 u127 127),Z184,Z184⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2031,Z3503⟩,⟨Z456,Z1231,Z2394,Z3854⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1559,Z2679,Z3986⟩,⟨Z891,Z1799,Z2911,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,Z921,Z1866,Z3319⟩,⟨(R u7 Z305 7),(R u7 Z1137 7),(R u57 Z2080 57),Z3612⟩,⟨Z509,(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z2485 u80 80),Z3932⟩,⟨(R u7 Z723 7),Z1620,Z2765,(R (R Z4008 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4114 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,Z956,(R u101 Z1932 101),Z3385⟩,⟨(R u7 Z341 7),Z1182,Z2205,Z3670⟩,⟨Z541,(R (R Z1391 u89 89) u123 123),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3953⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),Z2815,Z4026⟩⟩,⟨⟨⟨Z157,(R Z4132 u106 106),Z157,Z157⟩,Z998,(R u101 (R u71 Z1988 71) 101),Z3469⟩,⟨(R u1 Z402 1),Z1217,(R u37 Z2287 37),Z3810⟩,⟨Z582,(R Z1446 u124 124),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3972 u14 14)⟩,⟨(R (R Z859 u89 89) u113 113),Z1750,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4044⟩⟩,⟨⟨⟨Z188,(R Z4151 u126 126),Z188,Z188⟩,(R (R Z1072 u69 69) u117 117),Z2048,Z3524⟩,⟨Z467,(R u57 Z1245 57),Z2404,(R Z3898 u14 14)⟩,⟨(R (R Z647 u69 69) u109 109),Z1571,Z2686,(R Z3990 u106 106)⟩,⟨Z897,Z1818,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z4077 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4100 u126 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z932,Z1870,Z3323⟩,⟨(R u71 Z320 71),(R u7 Z1148 7),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3635⟩,⟨(R Z519 u3 3),Z1353,(R u57 Z2493 57),Z3940⟩,⟨(R u71 Z745 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2778 u22 22),(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4118,(R u65 Z69 65),(R u65 Z69 65)⟩,Z966,(R u101 Z1936 101),Z3412⟩,⟨(R Z360 u136 136),Z1199,(R (R Z2219 u105 105) u123 123),Z3701⟩,⟨Z548,Z1423,(R (R Z2589 u113 113) u122 122),(R Z3958 u126 126)⟩,⟨(R Z782 u14 14),(R u101 (R u65 Z1698 65) 101),Z2829,Z4030⟩⟩,⟨⟨⟨Z161,(R Z4136 u106 106),Z161,Z161⟩,Z1011,Z2011,Z3473⟩,⟨(R u65 Z424 65),Z1222,(R (R (R Z2378 u106 106) u109 109) u126 126),Z3816⟩,⟨(R Z593 u80 80),(R u125 (R u93 Z1493 93) 125),(R (R Z2642 u113 113) u123 123),(R Z3976 u14 14)⟩,⟨Z873,(R Z1760 u106 106),Z2896,(R Z4049 u127 127)⟩⟩,⟨⟨⟨Z284,(R Z4156 u126 126),Z284,Z284⟩,Z1108,Z2053,Z3548⟩,⟨Z478,Z1288,Z2435,Z3906⟩,⟨Z696,(R u93 Z1580 93),(R Z2697 u124 124),Z3994⟩,⟨Z903,Z1831,(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4087,(R u1 Z6 1),(R u1 Z6 1)⟩,Z908,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z290,(R Z4163 u126 126),Z290,Z290⟩,(R Z1124 u94 94),Z2059,Z3601⟩,⟨(R Z491 u106 106),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3919⟩,⟨(R (R Z704 u80 80) u94 94),(R u93 Z1590 93),(R u37 Z2710 37),(R Z4000 u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4105 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z943 u3 3),(R u101 Z1889 101),Z3351⟩,⟨(R u71 Z330 71),(R u71 Z1167 71),Z2185,Z3649⟩,⟨Z526,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2541,Z3946⟩,⟨(R Z754 u80 80),(R (R Z1653 u80 80) u94 94),(R (R Z2800 u117 117) u126 126),Z4019⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4123,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z973,(R u101 Z1941 101),Z3424⟩,⟨(R Z386 u80 80),(R Z1205 u22 22),Z2256,Z3754⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1432,Z2594,(R Z3965 u14 14)⟩,⟨(R u1 Z825 1),Z1727,Z2859,Z4037⟩⟩,⟨⟨⟨Z181,Z4142,Z181,Z181⟩,Z1020,Z2028,Z3495⟩,⟨Z450,Z1227,Z2388,Z3823⟩,⟨(R Z598 u80 80),(R (R (R Z1525 u14 14) u22 22) u29 29),Z2674,Z3982⟩,⟨(R Z885 u22 22),(R Z1787 u3 3),Z2908,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4091,(R u65 Z22 65),(R u65 Z22 65)⟩,Z914,Z1861,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨(R Z295 u69 69),(R Z1128 u94 94),(R u57 Z2070 57),Z3608⟩,⟨Z499,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2475,Z3926⟩,⟨(R u7 Z714 7),Z1608,Z2755,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4110,(R u65 Z62 65),(R u65 Z62 65)⟩,Z950,(R u37 Z1906 37),Z3375⟩,⟨Z334,(R u71 Z1174 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3665⟩,⟨Z535,(R Z1388 u89 89),Z2560,Z3950⟩,⟨Z775,(R (R Z1658 u80 80) u94 94),Z2810,Z4023⟩⟩,⟨⟨⟨Z153,(R Z4129 u126 126),Z153,Z153⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 (R u7 Z1971 7) 37),Z3443⟩,⟨(R u1 Z395 1),Z1212,(R (R Z2272 u106 106) u124 124),Z3769⟩,⟨Z576,(R Z1443 u124 124),Z2613,(R Z3969 u14 14)⟩,⟨(R u65 Z840 65),Z1734,Z2875,(R Z4041 u106 106)⟩⟩,⟨⟨⟨Z185,Z4147,Z185,Z185⟩,(R u93 Z1051 93),Z2033,Z3505⟩,⟨Z460,Z1233,Z2395,Z3866⟩,⟨(R u93 Z628 93),Z1560,Z2680,Z3987⟩,⟨Z892,Z1813,(R u57 Z2926 57),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4095,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,Z1867,Z3320⟩,⟨(R u7 Z314 7),(R u7 Z1139 7),(R u57 Z2083 57),Z3613⟩,⟨Z512,(R (R Z1340 u94 94) u122 122),(R Z2486 u80 80),(R Z3936 u126 126)⟩,⟨(R u7 Z725 7),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2767,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4115 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,Z958,(R u101 Z1933 101),Z3386⟩,⟨(R u7 Z342 7),Z1187,Z2214,Z3689⟩,⟨Z543,(R (R Z1393 u89 89) u123 123),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3954⟩,⟨(R Z779 u14 14),(R u37 (R u1 Z1677 1) 37),Z2817,Z4027⟩⟩,⟨⟨⟨Z158,(R Z4133 u106 106),Z158,Z158⟩,Z1001,(R u101 (R u71 Z1997 71) 101),Z3470⟩,⟨(R Z410 u137 137),Z1219,(R (R (R Z2299 u46 46) u61 61) u173 173),Z3811⟩,⟨Z586,(R u93 Z1487 93),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3973 u14 14)⟩,⟨Z864,Z1751,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4045⟩⟩,⟨⟨⟨Z190,(R Z4152 u127 127),Z190,Z190⟩,Z1103,Z2049,Z3525⟩,⟨Z469,(R u57 Z1250 57),Z2415,Z3900⟩,⟨Z683,Z1572,Z2689,Z3991⟩,⟨Z899,Z1819,(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),(R Z4078 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4101 u127 127),Z35,Z35⟩,Z935,(R u37 Z1875 37),Z3324⟩,⟨(R u71 Z321 71),(R u7 Z1149 7),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3641⟩,⟨Z520,Z1355,(R u57 Z2497 57),(R Z3941 u22 22)⟩,⟨(R u71 Z746 71),Z1637,Z2791,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R u65 Z70 65),(R u65 Z70 65)⟩,Z968,(R u101 Z1937 101),Z3413⟩,⟨(R u71 Z361 71),Z1200,(R (R Z2220 u105 105) u123 123),Z3703⟩,⟨Z551,Z1425,(R Z2590 u113 113),(R Z3960 u14 14)⟩,⟨Z811,Z1712,Z2839,(R Z4032 u126 126)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4138 u106 106) u126 126),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1016,Z2022,Z3475⟩,⟨(R (R Z436 u89 89) u105 105),Z1223,(R (R (R Z2380 u106 106) u109 109) u126 126),Z3817⟩,⟨(R Z594 u80 80),(R (R u93 (R Z1494 u89 89) 93) u94 94),(R Z2643 u113 113),(R (R Z3978 u14 14) u126 126)⟩,⟨Z878,(R Z1762 u106 106),Z2903,Z4065⟩⟩,⟨⟨⟨Z285,(R Z4157 u127 127),Z285,Z285⟩,Z1112,Z2054,Z3550⟩,⟨Z480,Z1293,Z2444,Z3910⟩,⟨(R (R Z699 u80 80) u94 94),(R u93 Z1581 93),(R Z2698 u124 124),Z3995⟩,⟨Z904,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3231,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4088,(R u1 Z15 1),(R u1 Z15 1)⟩,Z909,Z1851,Z3310⟩,⟨⟨Z291,(R Z4164 u127 127),Z291,Z291⟩,Z1125,Z2060,Z3602⟩,⟨Z493,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2464,Z3920⟩,⟨Z705,(R u93 Z1591 93),(R u37 Z2712 37),(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4107,(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,(R u101 Z1890 101),Z3352⟩,⟨(R u71 Z331 71),(R u71 Z1169 71),Z2188,Z3651⟩,⟨Z529,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2547,Z3947⟩,⟨Z764,(R (R Z1655 u80 80) u94 94),Z2806,Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4124,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z976,Z1957,Z3425⟩,⟨Z387,(R Z1206 u22 22),Z2258,Z3756⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1434,Z2606,(R Z3966 u14 14)⟩,⟨(R u1 Z827 1),Z1728,Z2862,Z4038⟩⟩,⟨⟨⟨Z182,Z4143,Z182,Z182⟩,Z1021,Z2029,Z3500⟩,⟨Z454,Z1228,Z2389,Z3824⟩,⟨Z599,Z1553,Z2676,Z3984⟩,⟨(R Z887 u22 22),(R Z1788 u3 3),Z2909,(R Z4070 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4092,(R u65 Z23 65),(R u65 Z23 65)⟩,Z917,Z1864,Z3317⟩,⟨(R Z296 u69 69),Z1129,(R u57 Z2074 57),Z3610⟩,⟨Z500,(R (R (R Z1337 u89 89) u94 94) u122 122),(R Z2483 u80 80),Z3928⟩,⟨(R u7 Z720 7),Z1609,Z2758,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4112 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,Z952,(R u37 Z1908 37),Z3382⟩,⟨(R u7 Z339 7),(R u71 Z1175 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3666⟩,⟨Z538,(R (R Z1389 u89 89) u123 123),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3951 u106 106)⟩,⟨Z776,Z1659,Z2811,Z4024⟩⟩,⟨⟨⟨Z155,(R Z4130 u127 127),Z155,Z155⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 (R u7 Z1973 7) 37),Z3445⟩,⟨(R u1 Z396 1),Z1213,(R (R Z2273 u106 106) u124 124),Z3773⟩,⟨Z580,(R Z1444 u124 124),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3970 u14 14)⟩,⟨(R u65 Z843 65),Z1735,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4042⟩⟩,⟨⟨⟨Z186,Z4148,Z186,Z186⟩,(R u93 Z1054 93),Z2034,Z3519⟩,⟨(R Z461 u14 14),(R u57 Z1239 57),Z2398,Z3868⟩,⟨(R u93 Z631 93),Z1562,Z2683,Z3988⟩,⟨Z894,Z1814,(R u57 Z2927 57),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,Z924,Z1868,Z3321⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 Z1143 7),Z2086,Z3632⟩,⟨(R Z514 u3 3),Z1341,(R Z2487 u80 80),(R Z3938 u127 127)⟩,⟨(R Z728 u143 143),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2770,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,Z961,(R u101 Z1934 101),Z3388⟩,⟨(R u7 Z343 7),Z1189,(R (R Z2217 u105 105) u123 123),Z3690⟩,⟨Z546,Z1421,Z2579,Z3955⟩,⟨(R Z780 u14 14),(R u37 (R u1 Z1678 1) 37),Z2821,Z4028⟩⟩,⟨⟨⟨Z159,(R Z4134 u106 106),Z159,Z159⟩,Z1004,(R u101 (R u71 Z1999 71) 101),Z3471⟩,⟨(R u65 Z415 65),Z1220,Z2370,Z3813⟩,⟨Z588,(R u125 (R u93 Z1488 93) 125),Z2639,(R Z3974 u14 14)⟩,⟨Z866,Z1754,Z2889,Z4046⟩⟩,⟨⟨⟨Z191,Z4153,Z191,Z191⟩,Z1105,Z2051,Z3545⟩,⟨Z472,(R u57 Z1251 57),(R (R Z2432 u109 109) u127 127),(R Z3902 u22 22)⟩,⟨Z685,(R Z1574 u29 29),Z2692,Z3992⟩,⟨Z901,Z1822,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4102 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z938 u3 3),(R u37 Z1876 37),Z3325⟩,⟨(R u71 Z322 71),(R u71 Z1158 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3644⟩,⟨Z522,Z1358,(R u57 Z2499 57),Z3942⟩,⟨(R u71 Z748 71),Z1639,Z2792,(R (R Z4015 u22 22) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4120,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R u101 Z1938 101),Z3415⟩,⟨(R u71 Z363 71),Z1201,(R Z2221 u123 123),Z3750⟩,⟨Z557,Z1426,(R (R Z2591 u113 113) u122 122),(R (R Z3961 u14 14) u22 22)⟩,⟨(R u1 Z814 1),Z1723,(R (R Z2853 u117 117) u127 127),(R Z4033 u127 127)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z4139 u106 106) u127 127),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1017,Z2023,Z3488⟩,⟨Z440,Z1224,Z2382,Z3820⟩,⟨(R Z595 u80 80),Z1513,(R (R Z2644 u113 113) u123 123),(R (R Z3979 u14 14) u127 127)⟩,⟨Z879,(R Z1763 u106 106),Z2904,Z4066⟩⟩,⟨⟨⟨Z287,Z4158,Z287,Z287⟩,Z1114,Z2055,Z3559⟩,⟨Z483,Z1294,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3913⟩,⟨(R (R Z701 u80 80) u94 94),(R u93 Z1582 93),(R Z2699 u124 124),(R Z3997 u126 126)⟩,⟨Z905,(R (R Z1841 u52 52) u164 164),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4089,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z910,Z1854,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨Z292,(R (R Z4167 u126 126) u127 127),Z292,Z292⟩,(R Z1126 u94 94),Z2061,Z3603⟩,⟨Z496,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2472,(R Z3922 u106 106)⟩,⟨(R u7 Z710 7),(R Z1604 u127 127),Z2753,(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4108,(R u1 Z44 1),(R u1 Z44 1)⟩,Z947,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3353⟩,⟨(R u71 Z332 71),(R u71 Z1171 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3661⟩,⟨Z531,Z1373,Z2548,Z3948⟩,⟨Z765,(R (R Z1656 u80 80) u94 94),Z2807,Z4021⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4125,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z982,Z1958,Z3427⟩,⟨(R u1 Z389 1),Z1209,Z2267,Z3757⟩,⟨Z574,Z1437,Z2607,(R Z3967 u14 14)⟩,⟨(R u1 Z828 1),Z1729,Z2863,Z4039⟩⟩,⟨⟨⟨Z183,(R Z4145 u126 126),Z183,Z183⟩,Z1022,Z2030,Z3501⟩,⟨Z455,Z1229,Z2392,Z3825⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z1558,Z2677,Z3985⟩,⟨(R Z889 u22 22),(R Z1791 u3 3),Z2910,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4093,(R u65 Z25 65),(R u65 Z25 65)⟩,Z919,Z1865,Z3318⟩,⟨(R u7 Z304 7),(R u7 Z1135 7),(R u57 Z2076 57),Z3611⟩,⟨Z503,(R (R Z1338 u89 89) u122 122),(R Z2484 u80 80),Z3930⟩,⟨(R u7 Z722 7),Z1614,Z2764,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4113 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,Z954,(R u37 Z1911 37),Z3384⟩,⟨(R u7 Z340 7),Z1177,Z2203,Z3668⟩,⟨Z540,(R (R Z1390 u89 89) u123 123),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3952⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),Z2813,(R Z4025 u106 106)⟩⟩,⟨⟨⟨Z156,(R Z4131 u127 127),Z156,Z156⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),Z3449⟩,⟨(R u1 Z401 1),Z1215,(R (R Z2275 u106 106) u124 124),Z3774⟩,⟨Z581,(R Z1445 u124 124),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3971 u14 14) u106 106)⟩,⟨(R u65 Z849 65),Z1737,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4043⟩⟩,⟨⟨⟨Z187,Z4149,Z187,Z187⟩,(R u93 Z1060 93),Z2035,Z3522⟩,⟨(R Z462 u14 14),(R u57 Z1244 57),Z2401,Z3896⟩,⟨(R u93 Z637 93),Z1563,Z2685,Z3989⟩,⟨Z895,Z1817,(R u57 Z2928 57),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4099 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,Z926,Z1869,Z3322⟩,⟨(R u71 Z319 71),(R u7 Z1146 7),Z2126,Z3633⟩,⟨(R Z515 u3 3),Z1352,(R u57 Z2490 57),(R Z3939 u14 14)⟩,⟨(R u71 Z742 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2776 u22 22),(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4117,(R u65 Z68 65),(R u65 Z68 65)⟩,Z964,(R u101 Z1935 101),Z3390⟩,⟨(R u7 Z344 7),Z1191,(R Z2218 u105 105),Z3696⟩,⟨Z547,Z1422,(R (R Z2588 u113 113) u122 122),Z3956⟩,⟨(R Z781 u14 14),(R u101 (R u65 Z1692 65) 101),Z2824,Z4029⟩⟩,⟨⟨⟨Z160,(R Z4135 u106 106),Z160,Z160⟩,Z1007,(R u101 (R u71 Z2000 71) 101),Z3472⟩,⟨(R u65 Z418 65),Z1221,(R (R (R Z2376 u106 106) u109 109) u126 126),Z3814⟩,⟨Z592,(R u125 (R u93 Z1489 93) 125),(R (R Z2641 u113 113) u123 123),(R Z3975 u14 14)⟩,⟨Z868,Z1757,Z2892,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),Z4154,(R (R (R Z272 u5 5) u14 14) u22 22),(R (R (R Z272 u5 5) u14 14) u22 22)⟩,Z1106,Z2052,Z3546⟩,⟨Z477,(R Z1256 u29 29),(R (R Z2434 u109 109) u127 127),Z3904⟩,⟨Z687,(R Z1577 u29 29),(R Z2695 u124 124),Z3993⟩,⟨Z902,Z1825,(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4103,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z940 u3 3),(R u37 Z1885 37),Z3327⟩,⟨(R u71 Z327 71),(R u71 Z1161 71),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3645⟩,⟨Z523,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2503 57),Z3943⟩,⟨(R u71 Z749 71),Z1641,Z2795,(R (R Z4016 u22 22) u127 127)⟩⟩,⟨⟨⟨Z87,Z4121,Z87,Z87⟩,Z970,(R u101 Z1939 101),Z3417⟩,⟨(R u71 Z364 71),Z1202,(R (R Z2222 u105 105) u123 123),Z3752⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1428,(R (R Z2592 u113 113) u122 122),(R Z3962 u14 14)⟩,⟨(R u1 Z819 1),Z1724,(R (R Z2856 u117 117) u127 127),Z4035⟩⟩,⟨⟨⟨Z178,Z4140,Z178,Z178⟩,Z1018,Z2025,Z3489⟩,⟨Z443,Z1225,Z2383,Z3821⟩,⟨Z596,(R (R (R Z1521 u14 14) u22 22) u29 29),(R Z2645 u123 123),(R Z3980 u22 22)⟩,⟨Z880,Z1765,Z2906,Z4067⟩⟩,⟨⟨⟨Z288,(R Z4160 u126 126),Z288,Z288⟩,Z1118,Z2056,Z3598⟩,⟨(R Z488 u106 106),Z1305,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3914⟩,⟨(R (R Z702 u80 80) u94 94),Z1584,(R u37 Z2703 37),(R Z3998 u127 127)⟩,⟨Z906,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R Z4085 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
