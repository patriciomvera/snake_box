import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2470953 : Store4 := (node (node (node (node (node (lf 286725) (lf 30239992635415) (lf 468430992672604198) (lf 286725)) (node (lf 3691175955) (lf 140200551833775) (lf 811059) (lf 3691175955)) (node (lf 35736342700049) (lf 15906611405) (lf 3244303) (lf 35736342700049)) (node (lf 1053937981860438178) (lf 15101305037) (lf 1884262) (lf 1053937981860438178))) (node (node (lf 13221798021) (lf 106115288703129) (lf 15638241481) (lf 13221798021)) (node (lf 972865490711134344) (lf 55530236715013) (lf 16577781943) (lf 972865490711134344)) (node (lf 123708011454621) (lf 1794259) (lf 3326271) (lf 123708011454621)) (node (lf 4228243495) (lf 139652943790238) (lf 4228243495) (lf 4228243495))) (node (node (lf 1302673) (lf 12953559197) (lf 13429720636300764741676) (lf 1302673)) (node (lf 88521223397517) (lf 44535120437257) (lf 999516) (lf 88521223397517)) (node (lf 55528357404707) (lf 729161) (lf 3244381) (lf 55528357404707)) (node (lf 12953460911) (lf 9445746397715736690848) (lf 12953460911) (lf 12953460911))) (node (node (lf 7674638256168252833928) (lf 11732696719620923834398) (lf 16040911023) (lf 7674638256168252833928)) (node (lf 10805829783) (lf 1925325) (lf 9408965512754617893054) (lf 10805829783)) (node (lf 1368103) (lf 14832853147) (lf 98966247473176) (lf 1368103)) (node (lf 1466515) (lf 486445941139456068) (lf 1466515) (lf 1466515)))) (node (node (node (lf 1335443) (lf 30239925518358) (lf 8781695141208057757862) (lf 1335443)) (node (lf 100615985504407) (lf 4362584112) (lf 2023651) (lf 100615985504407)) (node (lf 87045020344130017658339344) (lf 53331750395977) (lf 3178773) (lf 87045020344130017658339344)) (node (lf 103915460059301) (lf 1826911) (lf 125357211287616) (lf 103915460059301))) (node (node (lf 1188989885118226436) (lf 105565532881048) (lf 7315742819) (lf 1188989885118226436)) (node (lf 1269787) (lf 15369576645) (lf 1007723) (lf 1269787)) (node (lf 123708011454609) (lf 14497235140) (lf 3227973) (lf 123708011454609)) (node (lf 12819243183) (lf 436900846807679008) (lf 12819243183) (lf 12819243183))) (node (node (lf 1187857) (lf 106115557138605) (lf 15906676941) (lf 1187857)) (node (lf 846764701413228684) (lf 3837319128084159971336) (lf 69827243663423) (lf 846764701413228684)) (node (lf 55528357404677) (lf 6510288921) (lf 3178861) (lf 55528357404677)) (node (lf 12953460881) (lf 7181492323) (lf 12953460881) (lf 12953460881))) (node (node (lf 945853788618670227) (lf 12953575583) (lf 16040927409) (lf 945853788618670227)) (node (lf 12819095707) (lf 5436448837) (lf 17248821441) (lf 12819095707)) (node (lf 127005875298467) (lf 16846119067) (lf 123155503644696) (lf 127005875298467)) (node (lf 3557179412) (lf 125909316706469) (lf 3557179412) (lf 3557179412)))) (node (node (node (lf 2483101701) (lf 7010591510958326464662) (lf 1908841) (lf 2483101701)) (node (lf 1253401) (lf 106115288670369) (lf 2056403) (lf 1253401)) (node (lf 106113677910169) (lf 15101206733) (lf 3211559) (lf 106113677910169)) (node (lf 6936768500368374268044) (lf 8523604059) (lf 6936768500368374268044) (lf 6936768500368374268044))) (node (node (lf 95117487743109) (lf 16845725851) (lf 15772442795) (lf 95117487743109)) (node (lf 10537361555) (lf 15369543813) (lf 17114816747) (lf 10537361555)) (node (lf 6644080675) (lf 6375923735) (lf 3195211) (lf 6644080675)) (node (lf 12819226791) (lf 123710025113761) (lf 12819226791) (lf 12819226791))) (node (node (lf 3288604689) (lf 1564735) (lf 1957999) (lf 3288604689)) (node (lf 990895282651873420) (lf 8560262142083443769540) (lf 69827176415294) (lf 990895282651873420)) (node (lf 125905692565667) (lf 14564270233) (lf 3285391) (lf 125905692565667)) (node (lf 12282405043) (lf 15369789603) (lf 12282405043) (lf 12282405043))) (node (node (lf 15944596496389) (lf 140200686117047) (lf 1071986469257216176) (lf 15944596496389)) (node (lf 1318945) (lf 7315497029) (lf 3252619) (lf 1318945)) (node (lf 96218878664867) (lf 53332555816989) (lf 105563585773596) (lf 96218878664867)) (node (lf 103916265447589) (lf 1062975421309026468) (lf 103916265447589) (lf 103916265447589)))) (node (node (node (lf 11074084997) (lf 9076653868811560468630) (lf 7047258185) (lf 11074084997)) (node (lf 396330512580509704) (lf 9445602264933595480224) (lf 1728691) (lf 396330512580509704)) (node (lf 106113677893785) (lf 15101206673) (lf 3309873) (lf 106113677893785)) (node (lf 1433647) (lf 140202833862815) (lf 1433647) (lf 1433647))) (node (node (lf 112711552966797) (lf 1126004373065121946) (lf 7315742765) (lf 112711552966797)) (node (lf 981871590655615122) (lf 179227241021511) (lf 2056411) (lf 981871590655615122)) (node (lf 11476983971) (lf 51682952658966) (lf 3342667) (lf 11476983971)) (node (lf 35737416605713) (lf 141302345441441) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 10805715081) (lf 69823350956079) (lf 1648386740300103726) (lf 10805715081)) (node (lf 4228112407) (lf 745549) (lf 9445881521099734106302) (lf 4228112407)) (node (lf 125905692565637) (lf 6376104027) (lf 3187075) (lf 125905692565637)) (node (lf 1499315) (lf 1053968771944571042) (lf 1499315) (lf 1499315))) (node (node (lf 10182728842672787832836) (lf 12819292319) (lf 1007715) (lf 10182728842672787832836)) (node (lf 35736342732825) (lf 15906513101) (lf 3227913) (lf 35736342732825)) (node (lf 15772000427) (lf 6241755165) (lf 1572928) (lf 15772000427)) (node (lf 103366241173668) (lf 61029808365639) (lf 103366241173668) (lf 103366241173668))))) (node (node (node (node (lf 141839281831940) (lf 34638307581975) (lf 495452590436827174) (lf 141839281831940)) (node (lf 3691241495) (lf 140200551833759) (lf 679987) (lf 3691241495)) (node (lf 53328528744465) (lf 14832738445) (lf 3260687) (lf 53328528744465)) (node (lf 1417261) (lf 15101304989) (lf 2080894) (lf 1417261))) (node (node (lf 1122313) (lf 105565532897460) (lf 128108541542600) (lf 1122313)) (node (lf 972878685320454294) (lf 1459208065542299652) (lf 139654554501302) (lf 972878685320454294)) (node (lf 106113677861009) (lf 1728659) (lf 3350935) (lf 106113677861009)) (node (lf 7449468967) (lf 1843297) (lf 7449468967) (lf 7449468967))) (node (node (lf 1433745) (lf 12685058221) (lf 15906726117) (lf 1433745)) (node (lf 103914654638235) (lf 3837319128084159971396) (lf 8188166236) (lf 103914654638235)) (node (lf 55528894275619) (lf 5973286937) (lf 3277149) (lf 55528894275619)) (node (lf 106114751766673) (lf 9445746396616225063072) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1543675923) (lf 11732696719070564040734) (lf 17114718383) (lf 1543675923)) (node (lf 12819112095) (lf 1925339) (lf 17249067233) (lf 12819112095)) (node (lf 56628540203047) (lf 16846151899) (lf 100065759117336) (lf 56628540203047)) (node (lf 1482805) (lf 486445941139456036) (lf 1482805) (lf 1482805)))) (node (node (node (lf 10872832132) (lf 34088551759894) (lf 9076843046387410583718) (lf 10872832132)) (node (lf 100615985488019) (lf 4362584096) (lf 2023635) (lf 100615985488019)) (node (lf 87046200935750735069642768) (lf 53331750395921) (lf 3326229) (lf 87046200935750735069642768)) (node (lf 95119232770189) (lf 6510338139) (lf 125359358771296) (lf 95119232770189))) (node (node (lf 110511187435657) (lf 12819194011) (lf 7449960547) (lf 110511187435657)) (node (lf 87421711769747) (lf 13490495621) (lf 1007707) (lf 87421711769747)) (node (lf 8265006124671624741008) (lf 14765670596) (lf 3227975) (lf 8265006124671624741008)) (node (lf 11745452199) (lf 436899747296051232) (lf 11745452199) (lf 11745452199))) (node (node (lf 2214731785) (lf 106115557138589) (lf 15906676909) (lf 2214731785)) (node (lf 990879889489084556) (lf 3837319128084159954952) (lf 69826438225983) (lf 990879889489084556)) (node (lf 55528894275589) (lf 5973286937) (lf 3244397) (lf 55528894275589)) (node (lf 3691421747) (lf 6913024035) (lf 3691421747) (lf 3691421747))) (node (node (lf 15944596496403) (lf 17114341567) (lf 16040730801) (lf 15944596496403)) (node (lf 14966579355) (lf 6241787981) (lf 3162371) (lf 14966579355)) (node (lf 127005875364007) (lf 9224371956933029675162) (lf 125354526933016) (lf 127005875364007)) (node (lf 29140413874196) (lf 1062977070778040516) (lf 29140413874196) (lf 29140413874196)))) (node (node (node (lf 2483200005) (lf 9076653869361651925158) (lf 7047274597) (lf 2483200005)) (node (lf 18143619768341) (lf 7121298999747529801888) (lf 2056371) (lf 18143619768341)) (node (lf 123705863954585) (lf 14027432081) (lf 3309863) (lf 123705863954585)) (node (lf 8707709976289488486564) (lf 8523603999) (lf 8707709976289488486564) (lf 8707709976289488486564))) (node (node (lf 95118293082253) (lf 855787295240175770) (lf 9224444023324234498218) (lf 95118293082253)) (node (lf 120407060603027) (lf 1026932878649892996) (lf 17114816731) (lf 120407060603027)) (node (lf 11208532131) (lf 51682952757318) (lf 3244363) (lf 11208532131)) (node (lf 16040583343) (lf 141302345474257) (lf 16040583343) (lf 16040583343))) (node (node (lf 5436088337) (lf 35738356211759) (lf 69826438324327) (lf 5436088337)) (node (lf 990895282853224588) (lf 8560226109437932765320) (lf 69826371108926) (lf 990895282853224588)) (node (lf 125906229436579) (lf 123709622395033) (lf 3309935) (lf 125906229436579)) (node (lf 1482931) (lf 15772475619) (lf 1482931) (lf 1482931))) (node (node (lf 29139004497941) (lf 140200686117039) (lf 1153052362329948336) (lf 29139004497941)) (node (lf 35736342749213) (lf 7315628109) (lf 3285391) (lf 35736342749213)) (node (lf 11745468587) (lf 6241869853) (lf 1409068) (lf 11745468587)) (node (lf 846777897163571364) (lf 1062977070777794724) (lf 846777897163571364) (lf 846777897163571364)))) (node (node (node (lf 13221568645) (lf 106115288719541) (lf 15638257893) (lf 13221568645)) (node (lf 396334361072549896) (lf 9445602264933327044768) (lf 1126035161941164210) (lf 396334361072549896)) (node (lf 123705863938201) (lf 1728595) (lf 3326257) (lf 123705863938201)) (node (lf 3288719399) (lf 140202699612319) (lf 3288719399) (lf 3288719399))) (node (node (lf 918820095555379332) (lf 1126003272882405530) (lf 7315693645) (lf 918820095555379332)) (node (lf 1286173) (lf 1638599) (lf 8255283293) (lf 1286173)) (node (lf 8338730055520019054755) (lf 1777753) (lf 3178833) (lf 8338730055520019054755)) (node (lf 1369121227842879504) (lf 8302034753247350751392) (lf 1369121227842879504) (lf 1369121227842879504))) (node (node (lf 14026940553) (lf 69823350956063) (lf 16040943847) (lf 14026940553)) (node (lf 6375596055) (lf 876635) (lf 9445881521099733975230) (lf 6375596055)) (node (lf 125906229436549) (lf 6241869907) (lf 3219847) (lf 125906229436549)) (node (lf 12282388643) (lf 1876069) (lf 12282388643) (lf 12282388643))) (node (node (lf 1237015) (lf 17114325175) (lf 1007699) (lf 1237015)) (node (lf 53328528777241) (lf 14832738501) (lf 3326217) (lf 53328528777241)) (node (lf 11745452195) (lf 12839366271999406604316) (lf 1638472) (lf 11745452195)) (node (lf 103366442524836) (lf 61029808136231) (lf 103366442524836) (lf 103366442524836))))) (node (node (node (node (lf 1204357) (lf 34088551858214) (lf 9076870068535266394310) (lf 1204357)) (node (lf 87421443301523) (lf 9371810785588483047582) (lf 67076786634802) (lf 87421443301523)) (node (lf 53330676293657) (lf 8707854109071898083468) (lf 3293455) (lf 53330676293657)) (node (lf 59926672416805) (lf 123709890863261) (lf 100067638165556) (lf 59926672416805))) (node (node (lf 40133852274697) (lf 101717040857240) (lf 1925227) (lf 40133852274697)) (node (lf 972878684850667656) (lf 1459221259950268420) (lf 2056315) (lf 972878684850667656)) (node (lf 123705863905425) (lf 120960776290500) (lf 3178821) (lf 123705863905425)) (node (lf 7449600047) (lf 436900847076180048) (lf 7449600047) (lf 7449600047))) (node (node (lf 1433759) (lf 12685058205) (lf 15906726061) (lf 1433759)) (node (lf 121506840682651) (lf 3246987285079943315464) (lf 884828) (lf 121506840682651)) (node (lf 29140078338053) (lf 729113) (lf 3244383) (lf 29140078338053)) (node (lf 12953460909) (lf 1859683) (lf 12953460909) (lf 12953460909))) (node (node (lf 5570207763) (lf 12953575607) (lf 16040960233) (lf 5570207763)) (node (lf 14966595743) (lf 15705260236) (lf 17249067201) (lf 14966595743)) (node (lf 1324087980348203042) (lf 14967070875) (lf 105563317338136) (lf 1324087980348203042)) (node (lf 29140480991253) (lf 468429893160960036) (lf 29140480991253) (lf 29140480991253)))) (node (node (node (lf 1089541) (lf 105015777091735) (lf 9076870068535266164902) (lf 1089541)) (node (lf 86871620378770) (lf 4362469408) (lf 2023603) (lf 86871620378770)) (node (lf 106113677910173) (lf 53331750363153) (lf 3178785) (lf 106113677910173)) (node (lf 130303739125925) (lf 8523620447) (lf 139653278580836) (lf 130303739125925))) (node (node (lf 83572548509828) (lf 16845889691) (lf 16040943843) (lf 83572548509828)) (node (lf 10671595675) (lf 15369609413) (lf 8523833451) (lf 10671595675)) (node (lf 1335331) (lf 14765719748) (lf 3342663) (lf 1335331)) (node (lf 12819226795) (lf 123710025212113) (lf 12819226795) (lf 12819226795))) (node (node (lf 3288473609) (lf 106115557073053) (lf 15906480301) (lf 3288473609)) (node (lf 990895282853224602) (lf 119310502125765) (lf 69827176546398) (lf 990895282853224602)) (node (lf 10773348923200854310916) (lf 15101272265) (lf 3211631) (lf 10773348923200854310916)) (node (lf 3557187619) (lf 15504023779) (lf 3557187619) (lf 3557187619))) (node (node (lf 29138736029715) (lf 106115691372719) (lf 15638077617) (lf 29138736029715)) (node (lf 14966579351) (lf 7315529805) (lf 3195139) (lf 14966579351)) (node (lf 100067236438178) (lf 1810525) (lf 1277980) (lf 100067236438178)) (node (lf 3557064724) (lf 1062977070778040484) (lf 3557064724) (lf 3557064724)))) (node (node (node (lf 4630683653) (lf 9076653869361651925142) (lf 57731273498697) (lf 4630683653)) (node (lf 13745439023113) (lf 9445602264933595545776) (lf 1859795) (lf 13745439023113)) (node (lf 123708011454623) (lf 15101206729) (lf 3178801) (lf 123708011454623)) (node (lf 8707709976289488486540) (lf 12913288357932669026334) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 112710479126669) (lf 1126004373065187498) (lf 1941613) (lf 112710479126669)) (node (lf 14698127515) (lf 1630279) (lf 2089211) (lf 14698127515)) (node (lf 11476967587) (lf 51682952757270) (lf 3260747) (lf 11476967587)) (node (lf 1450033) (lf 141302345441489) (lf 1450033) (lf 1450033))) (node (node (lf 5436219409) (lf 35738356211743) (lf 69826438291503) (lf 5436219409)) (node (lf 2214846487) (lf 8560262138234951729288) (lf 140203773386943) (lf 2214846487)) (node (lf 99517413499013) (lf 123159866572952) (lf 3342703) (lf 99517413499013)) (node (lf 12148170915) (lf 15504007331) (lf 12148170915) (lf 12148170915))) (node (node (lf 29138736029701) (lf 140200686117023) (lf 1153052362061512880) (lf 29138736029701)) (node (lf 35736342749209) (lf 7315496973) (lf 3350935) (lf 35736342749209)) (node (lf 11611234467) (lf 6510321741) (lf 1474612) (lf 11611234467)) (node (lf 103366442524850) (lf 1892455) (lf 103366442524850) (lf 103366442524850)))) (node (node (node (lf 11074117765) (lf 101717107974297) (lf 128108608659657) (lf 11074117765)) (node (lf 396334361072533512) (lf 9445602263833815416992) (lf 17114783975) (lf 396334361072533512)) (node (lf 106113677893777) (lf 745555) (lf 3244351) (lf 106113677893777)) (node (lf 4228259887) (lf 139653010940122) (lf 4228259887) (lf 4228259887))) (node (node (lf 253969) (lf 12953559221) (lf 7315693613) (lf 253969)) (node (lf 51129505521685) (lf 1884359) (lf 8188166236) (lf 51129505521685)) (node (lf 1351717) (lf 794713) (lf 3211601) (lf 1351717)) (node (lf 106114751783085) (lf 9445746397716005191840) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 11879587985) (lf 69823216672815) (lf 17114718443) (lf 11879587985)) (node (lf 6375858207) (lf 181426532859980) (lf 9445881521099197104318) (lf 6375858207)) (node (lf 810742502000967812) (lf 14967087323) (lf 85772107743256) (lf 810742502000967812)) (node (lf 12282388627) (lf 59930162520101) (lf 12282388627) (lf 12282388627))) (node (node (lf 1677910035) (lf 17114325167) (lf 1007667) (lf 1677910035)) (node (lf 35736342732817) (lf 15906480325) (lf 3162383) (lf 35736342732817)) (node (lf 15772016811) (lf 15101305051) (lf 1835104) (lf 15772016811)) (node (lf 1499191) (lf 495453140528414790) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 1335429) (lf 34088551858198) (lf 9076870068535266394278) (lf 1335429)) (node (lf 100615582834835) (lf 1581121) (lf 2056439) (lf 100615582834835)) (node (lf 53330676293649) (lf 1712209) (lf 3326223) (lf 53330676293649)) (node (lf 97318390292645) (lf 14832738461) (lf 109963377180726) (lf 97318390292645))) (node (node (lf 1188963496839159812) (lf 105565532897432) (lf 7449976939) (lf 1188963496839159812)) (node (lf 972878685320454280) (lf 13758963909) (lf 1040507) (lf 972878685320454280)) (node (lf 123708011454617) (lf 14765719762) (lf 3195205) (lf 123708011454617)) (node (lf 11879702695) (lf 436900847076180000) (lf 11879702695) (lf 11879702695))) (node (node (lf 11678236816) (lf 12684992669) (lf 130307900350637) (lf 11678236816)) (node (lf 121508719763613) (lf 3837319124235667931144) (lf 2089087) (lf 121508719763613)) (node (lf 55528894341157) (lf 6510288969) (lf 3318163) (lf 55528894341157)) (node (lf 11879686289) (lf 6913040483) (lf 11879686289) (lf 11879686289))) (node (node (lf 10403111059) (lf 12953575599) (lf 16040960177) (lf 10403111059)) (node (lf 10671579287) (lf 1679437) (lf 141304358772929) (lf 10671579287)) (node (lf 1324114368627269666) (lf 14698569883) (lf 109961363914776) (lf 1324114368627269666)) (node (lf 3557179428) (lf 486445941139210276) (lf 3557179428) (lf 3557179428)))) (node (node (node (lf 1409359877) (lf 101717107859607) (lf 9076870067985174806694) (lf 1409359877)) (node (lf 100066162565266) (lf 106115691389089) (lf 2056419) (lf 100066162565266)) (node (lf 123705863954589) (lf 1513254010118275088) (lf 3178789) (lf 123705863954589)) (node (lf 130303739076749) (lf 6510338079) (lf 130303739076749) (lf 130303739076749))) (node (node (lf 109960827576452) (lf 12013887643) (lf 16040943787) (lf 109960827576452)) (node (lf 120407194837147) (lf 13758931077) (lf 8523833435) (lf 120407194837147)) (node (lf 2617548835) (lf 5570617367) (lf 3162443) (lf 2617548835)) (node (lf 16040452267) (lf 123710025179297) (lf 16040452267) (lf 16040452267))) (node (node (lf 5435957257) (lf 103915996946589) (lf 130307497500845) (lf 5435957257)) (node (lf 8117414157133615939724) (lf 128107668906181) (lf 69827176546366) (lf 8117414157133615939724)) (node (lf 99517413499043) (lf 15101272217) (lf 3244399) (lf 99517413499043)) (node (lf 3557187603) (lf 15772459235) (lf 3557187603) (lf 3557187603))) (node (node (lf 29139004465171) (lf 106115691372703) (lf 1153052362330144944) (lf 29139004465171)) (node (lf 8191210140627843104918) (lf 6241755205) (lf 3227907) (lf 8191210140627843104918)) (node (lf 126455515504802) (lf 6510321755) (lf 94568469331996) (lf 126455515504802)) (node (lf 101716973740197) (lf 1044961022799544484) (lf 101716973740197) (lf 101716973740197)))) (node (node (node (lf 4630814725) (lf 9076653869361651826838) (lf 7047274569) (lf 4630814725)) (node (lf 396334361072549908) (lf 9445602264933595545760) (lf 1859763) (lf 396334361072549908)) (node (lf 88521223381137) (lf 14027399313) (lf 3244337) (lf 88521223381137)) (node (lf 8707709976289488437388) (lf 140202833862875) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 95118293049477) (lf 1126004373065187482) (lf 7315742821) (lf 95118293049477)) (node (lf 10671579283) (lf 6912811079) (lf 2056427) (lf 10671579283)) (node (lf 15235063971) (lf 48384015122454) (lf 3293515) (lf 15235063971)) (node (lf 35737416622125) (lf 123709622460577) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 10805715085) (lf 69823350956087) (lf 1648378493627318318) (lf 10805715085)) (node (lf 4228128799) (lf 8560262142083443753096) (lf 9445881521099734106334) (lf 4228128799)) (node (lf 125906229502117) (lf 1794139) (lf 3252619) (lf 125906229502117)) (node (lf 12148170899) (lf 15772442787) (lf 12148170899) (lf 12148170899))) (node (node (lf 29139004465157) (lf 12819292335) (lf 1153051262549885104) (lf 29139004465157)) (node (lf 53330676293663) (lf 14832771277) (lf 3178761) (lf 53330676293663)) (node (lf 129204227498147) (lf 6510321693) (lf 1490998) (lf 129204227498147)) (node (lf 101167217918116) (lf 61029942616135) (lf 101167217918116) (lf 101167217918116)))) (node (node (node (lf 13221601413) (lf 106115288719513) (lf 15638257865) (lf 13221601413)) (node (lf 119309428072601) (lf 1613893) (lf 17114783927) (lf 119309428072601)) (node (lf 123705863938193) (lf 679955) (lf 3277119) (lf 123705863938193)) (node (lf 7449485359) (lf 123160269373598) (lf 7449485359) (lf 7449485359))) (node (node (lf 148437157003280) (lf 12953559213) (lf 7315497005) (lf 148437157003280)) (node (lf 414348759850500108) (lf 1646665) (lf 999532) (lf 414348759850500108)) (node (lf 29140078338083) (lf 6510288921) (lf 3178845) (lf 29140078338083)) (node (lf 11879702701) (lf 9445746397716005126304) (lf 11879702701) (lf 11879702701))) (node (node (lf 14027071633) (lf 69823216672799) (lf 17114718439) (lf 14027071633)) (node (lf 10805829787) (lf 1794253) (lf 9445881518900173848766) (lf 10805829787)) (node (lf 1026915284114751620) (lf 16846135515) (lf 1245208) (lf 1026915284114751620)) (node (lf 1466531) (lf 59930430971941) (lf 1466531) (lf 1466531))) (node (node (lf 3691192343) (lf 17114325151) (lf 811091) (lf 3691192343)) (node (lf 53330676293661) (lf 13758931085) (lf 3211535) (lf 53330676293661)) (node (lf 15771984035) (lf 14832853149) (lf 1867876) (lf 15771984035)) (node (lf 34638307680279) (lf 495453140528414758) (lf 34638307680279) (lf 34638307680279))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe9a2c7c2a90649 0x81a1b8c3710716 0x11a2c8c3350906 0x6522c9c11f021e) (w 0x1452115c2470456 0xfc0dd84fd0ab2 0x165621a84be8a2b 0xb7427785570a65)) (q (w 0x72c0f445978006 0xc27884ee8b33 0x13b42ad84fe89df 0xa2a278c003007e) (w 0x414145459b81fe 0x112c0ab83ec8b3b 0x16861b683268b3f 0xe9a2d1c14703cd))) (q (q (w 0x13d428345a586ee 0xcc0cb44f5807e 0x169e1b684c48a0f 0x9140fc45a9886a) (w 0x8e011809a8b57 0xa322d6c323064d 0xe341d345af81f2 0x16ce0eb81f48b63)) (q (w 0xb7427f855b0a61 0x3ac05c45b5807e 0x16e611085788b6f 0xf922ddc32300d1) (w 0xca22dec3c70826 0xc8419345bf892a 0x170e13582368b83 0x17160d480e3008d)))) (q (q (q (w 0x11a10bc48d042d 0x72c102426984d2 0x172624382368b8f 0x10f425f45cb842a) (w 0x53c0fc45cd894e 0x17460d680468b9f 0x13122e9c2650429 0x38c2e845d5887a)) (q (w 0x13422e8c2370476 0x99c13445d7871a 0x9a60ba823a84cf 0x176613e827f008d) (w 0x8da2edc2770469 0x14c416e45dd8486 0x178615483ea8bbf 0x8da2edc1730bb5))) (q (q (w 0x11c2f1c0ad04f2 0x13022edc5db0bcb 0x16f42bf45e788fa 0x17ae23e84d08bd3) (w 0x17b6163804f0585 0xf8a2f7c4a7097d 0x70402345f1878e 0xf3c1f545f38392)) (q (w 0xf4c20245f58886 0x10741f745f788b6 0xc9220ec3cd0552 0x15642844325855a) (w 0x1426001807909d6 0x147e28185510a3d 0x8da2fcc03f04c6 0x12fa2fdc1d904ca))))) (q (q (q (q (w 0x14d22fec3e308f2 0x13ce2a182dd09e6 0xa2a29ac2ad07e1 0x14cc16e45ff81f2) (w 0x180620d83ec8a67 0xa32301c15703f1 0x13fc01f460581fe 0x70c0de804689ff)) (q (w 0x181e15b8400837b 0x79a304c07f040d 0xf2c2cb460b8396 0x1264194460d8792) (w 0x12640fc460f83ee 0x72c10446118652 0x74c12181f88c27 0x14e629c82dc8c2b))) (q (q (w 0x101230bc3770981 0x13e230cc49d08be 0x1fc04c44f98aae 0x14a62ab85288133) (w 0x186e2ac84eb0005 0xcca30ec4a709a1 0x60230fc31d0716 0x179c0f44181885e)) (q (w 0x18861e68618885f 0x79a311c4a70981 0x121c26e46258bce 0x105c2c0448789be) (w 0x9b402344dd8af6 0xdb4311426d84de 0x189e09e860a89bf 0x18a620f845f08e9)))) (q (q (q (w 0x8fc315c26b0531 0x18be22684728c5b 0xd7e1af8361046d 0x8ce11c84930465) (w 0xcda11cc2250525 0x154428143618406 0x98428f803e8a07 0x13f42ac850c8a3f)) (q (w 0x42601f81090a1b 0x1362286c50d007d 0x8dc24681df0302 0x13942f980ad0466) (w 0x12d413582410382 0xe4c1c885b48aa3 0x18ce112829c8c63 0x18aa31ac48d0469))) (q (q (w 0xfca2a8c2410aa2 0x117426c462b8896 0x12dc0bc82348c6f 0x65231dc1d90c73) (w 0x1532181c3010606 0xb7422b85310ab6 0x153625b82348a63 0x11a31ec1750469)) (q (w 0x11020dfc1c7037e 0xb7429785590a92 0x13ac2ac850e8a5f 0x12f2275c003029a) (w 0x12041f1463f894e 0x171602e85c48c83 0xa0bbc1770325 0x12241f8400389da)))))) (q (q (q (q (q (w 0x18b6272862c89db 0x602281c503007d 0x104c2f84181835e 0x17c60e2862c835f) (w 0x176a2e5c1d90b95 0x17c42a845db83b2 0x1406280803e8aa3 0xfa27ec4fd007d)) (q (w 0x14dc16e403f8a0a 0x13f62ac84fc85bb 0xa282c55b0a4d 0x156c2ef40038ab6) (w 0x14ae2ab852a8a4f 0xb7201fc547007d 0x148c27d42dd8a8e 0x142e291850a89f7))) (q (q (w 0x148228dc5230a35 0x91c2ed45218a46 0x14de27285508a47 0x5322a3c44505c9) (w 0x13bc28785330876 0x77c005414d8c36 0x1024244840c8a1f 0x10360e582068813)) (q (w 0x8ea244c4990655 0x12a4299455183be 0x131425f837306f2 0x21405b80688aaf) (w 0x16ea042c1e10646 0x12342e4455983c2 0x170e25a85c28ab7 0x9ec2e4c4b50469)))) (q (q (q (w 0xbf419545db83b2 0xbfc19542fd8602 0x177e17e8303032a 0x17c60e681cf09dd) (w 0x159a287c1e10a1d 0x159a316c349068e 0x15a2321c341068a 0xb922b4c33d068a)) (q (w 0xb9231cc1e10c72 0x141a2a6c1750a9a 0x12441934507848e 0x39c033808e8c8b) (w 0x192609b849a8c8f 0x192e280852b0571 0x193612c825b0a01 0x89a327c26f0be5))) (q (q (w 0x19460fc81fb03a2 0x194e0e8821b03e9 0x7ca32ac0d9012d 0x13fa32bc1d10436) (w 0xa3232cc25f04ba 0x3ec04b465b820a 0x197e07a828a8cbb 0xa5a330c1010a01)) (q (w 0x193e10d829d0c9e 0x1632279c4f306f5 0x101a2c5c58b09c6 0x107c25083d502d2) (w 0x117425884d6880f 0x198e23f84008b1b 0x167a332c19f0a61 0x944243459f879a))))) (q (q (q (q (w 0x19a612781f88ccf 0xfba335c38d0999 0x18ba336c2a90b7e 0x2a189c1c70626) (w 0x133a317c1db03ba 0x7642e9466f88fa 0x72c12b82068ba7 0x78405882368ce3)) (q (w 0x18f60ef863c8ce7 0xa2a0f5c14b03d5 0x19de12a867581ee 0xc9a33cc2b10015) (w 0x75433c467b8932 0x183e0fb860f03ae 0xcd233cc2b707f9 0x1fc19f86090906))) (q (q (w 0x19fe15583288cfb 0x16d2340c3d30935 0xa842f84683895e 0x1a0e25686828d0b) (w 0x1302343c13d03f1 0x3ec2d2468988f2 0x1a2e14f832a8b4b 0x1a3612c825b0b69)) (q (w 0x14ca347c2a90659 0x19040f34691886e 0x17c403681e88c83 0x13fe27f85010006) (w 0x7b40f380750be1 0xe3c1c585b48d27 0x94c08385b48717 0xe3e144828d0cee)))) (q (q (q (w 0x12fc179836f0a65 0x12ac26046958982 0xcda34cc36f0d2f 0x120c104469b8906) (w 0x1fc1a182b7066e 0x1a7e2d084c08d3b 0xce2345c36d0d15 0x10e425f46a1856e)) (q (w 0x4bc0f346a38952 0x2be057836a8d4b 0x12e027804b0751 0x11a027c41b0c41) (w 0x167a310c11d021a 0x51c0dd459f8836 0x1aa60a184ee8d4f 0x1aae0f3848107c9))) (q (q (w 0xffa356c06f03d1 0x13ba357c19f0336 0x37428046b180de 0x6741d583a700aa) (w 0x29c07080a48d67 0x186c29282a28d6b 0x79c23e84be8a4b 0x1ade0a3843d0c37)) (q (w 0x12fc1b983790d21 0x11f40e685e709de 0x7b40f3806f00ee 0x1a5e1b986968d23) (w 0x1ae61bb8073085d 0x19022d1c1cb0b45 0x12fa35dc43d028e 0x184235ec4a9086e))))))) (q (q (q (q (q (q (w 0x6c409d46118556 0x85c108413b835a 0x8460e985dc8363 0x23210bc4a70c2d) (w 0x118c26c40e781ce 0x99414a45dd84e6 0x146e28d85388d7f 0x7d2125c24b0ca5)) (q (w 0x60427046c1848a 0x96422a84ce8d87 0x19e03380e688ab 0xeaa073c663066d) (w 0xaca331c0fb06ee 0xbee194832705f6 0x1b161c3837f05c9 0x1b1e25a827b09b1))) (q (q (w 0x1a52364c4a70999 0xf1c30346cb8d7a 0x2c40684415882a 0x41c1d54607848e) (w 0x31405c430d861a 0x63411b8061060a 0x8400c8189030e 0x2fa018c031000a)) (q (w 0xcfc32e406185ea 0xaa419440bf80fe 0x6260bc823a830f 0x23a0c6c059005d) (w 0x5440bb42f58d6a 0xc161e6860082ef 0x5da2eec4e50bb9 0x77c2a64177888e)))) (q (q (q (w 0xaa41a885be888f 0xfaa300c5e10a9b 0x116c219465d8b7e 0x8da35ac179088a) (w 0x1b1419346cd848e 0x42e286810a8d9f 0x1312286c21f0429 0x8da368c43b06ea)) (q (w 0xfb2369c4b9016a 0x12dc2a846d58886 0x18de25886368aa3 0x1b5e26881a50999) (w 0x17ba36cc15303f1 0x11342a346db886a 0x74c0fa4547832a 0x11d417c846e8dbb))) (q (q (w 0x1b7e25a85dc85f3 0x2722e4c26b0b91 0x143c13446e1809a 0x9a612380b50972) (w 0x10ca287c14f0cd1 0xa1409d81b3031e 0x154425b80e90a46 0xb9413385d907ae)) (q (w 0x91c0ef80390066 0x4ee0ba800704d2 0x33c2a8838705c9 0x5d40038269048e) (w 0x5442278534819f 0x9a40df8546831f 0x8ec074813b000e 0x77c0ba8247046a))))) (q (q (q (q (w 0x4ec2e285468367 0x91c003826902ea 0x33c11681b2850b 0x177a067c13b050a) (w 0x111c2488247037e 0x2b431e800704d2 0x5d412380cf0466 0x33e1778530800f)) (q (w 0x4ee0df844d0329 0x16d20cac1d303f1 0x1ac429941b38372 0x9a60b78218845b) (w 0x6ba142c32f0801 0x41c27a432f887a 0xf5e0ab8614820f 0x7d2223c0550b69))) (q (q (w 0x188a227c1d1043a 0x8740fb45358b42 0x1ec19c454783a2 0x1716191800a8aa3) (w 0x13122efc15302b6 0x4bc27846b186f2 0x1b8e15b833289e3 0xea2372c0210565)) (q (w 0x34a373c3a705d6 0x12dc35a46e9823e 0x50c0a646b587a6 0xabe157832c8dd7) (w 0xc0e01c830301a5 0x1bb61e6844b0bc1 0x8da377c36d0659 0x9440d846f180ce)))) (q (q (q (w 0x67427f46f382c2 0x1bbe14f86ee8deb 0x1bde25a81d90935 0xaba30cc41f0c31) (w 0xab417242af870e 0xb0a37cc3ef055b 0xb3419546fb85de 0x117c20442cd864e)) (q (w 0x199621386648dfb 0x102a37fc02b008d 0xac053440b82d2 0x48c08880468057) (w 0xac40ac83f0814f 0x1c0625a867287e3 0xb92381c1c908ed 0x17b2382c4b10966))) (q (q (w 0xd40694707853e 0xb1c2f68026806b 0x102e1ea840a8bdb 0x12840b582770431) (w 0x14c4266416b8bca 0x96c33a45e58dae 0x1ab60e786ac8ceb 0xcaa36bc4a7099d)) (q (w 0x6ac0b747098042 0x8d20d5c219046a 0x4e60d582190272 0x56c0d5c1530015) (w 0x134437984008e17 0x1346199847b08fe 0x1bce001851102c9 0xa2402881b70215)))))) (q (q (q (q (q (w 0x4bc200470d8516 0xc7c03183368e1f 0x1c4e099800a8e23 0xea209cc1d90271) (w 0x1084300471580aa 0xaa421082d08c03 0x1c6618d83328e2f 0x105c15b855109a1)) (q (w 0xbec010832889a3 0x121426483fe85f7 0x11440b084088aa3 0x1c5602887148e37) (w 0xcaa00fc01f0565 0x3dc083471d855a 0x41e0aa81f881ef 0x784058818905c9))) (q (q (w 0x1c860e986c08e3f 0x13d2074c0e90171 0x115c29885550616 0x1c2c19185348617) (w 0x8d4074823a8a6b 0xabc0bc82e481d3 0xc84191800b046a 0x1c12384990922)) (q (w 0x17c409f81e6855f 0x1440cd84f08aab 0x66e144828b0b8e 0xaa420e85df0651) (w 0x1034031819a89e3 0x6cc1c7419b8026 0x1c721c7c6770d46 0x171e24884b9096e)))) (q (q (q (w 0x71e29181c70a0d 0x6ca283c04b0135 0x6841ff41b38d46 0x1c8e21b84bc8e3b) (w 0x6ca215c42b0a61 0x53c00541b3836e 0x15b2298c57302aa 0x4dc0054725848a)) (q (w 0x22c0558068826f 0x22e06a819a80d3 0x2ae38f84b705c9 0x198238fc6150ae5) (w 0x55430a466181ea 0x1664045860a8c2b 0x7a2045c6710516 0xbfc00f4671839e))) (q (q (w 0xbfe0ea850e803f 0x63a205c4a10815 0x106c376418f87a2 0x143e24f86f687a3) (w 0x19fa055c2470155 0x7642f1467f86a2 0x1a60ee80688bc7 0xc20b5c1d902d5)) (q (w 0x7ea018c2df0082 0x19bc30441dd8a62 0x1bb60ad81f68cdf 0x1bde1c3837f0155) (w 0x102c393c0210015 0xf3420d830507d6 0x1cae158832c8e53 0x82a36ac3cf0da9))))) (q (q (q (q (w 0x82e03f866f0e36 0x19be1ac831d0665 0xc9a38dc31d0669 0x1a6c304448b8916) (w 0xf241fe469b80fe 0x12e424d472d884e 0x1cc622483ea8e5f 0x1cce21f84390a71)) (q (w 0x74c2d5473586de 0xbcc1ac86648b57 0x15ba332c5ef0c46 0x2322b7c2450486) (w 0x124419181390bc6 0xb400c866c8e6f 0xaa416a82d100b6 0x16e1c6867c8033))) (q (q (w 0x17ba168c33f0b61 0x155427742d587be 0xf7e0a281ec867f 0x2ae30380390155) (w 0x6ea0c4c4b70311 0x14c438f451b8a36 0x16c6370828c8aab 0x1312303c43b0989)) (q (w 0x56c0fc467d887e 0x11c1c280348dc3 0x5ec0bf82e50b26 0x5fe1b285b6806b) (w 0xe7a06bc0d70ca9 0x126a1c2c0eb06ca 0x89c0fa459387b2 0x8a611482148b6f)))) (q (q (q (w 0x33232ac45d05c9 0x2ba02bc0d100ae 0x52c35440af8736 0x1aa609f860a8737) (w 0x17c40f4806d067d 0x14cc25586948e73 0x1cc615687308e77 0x14c239ec0730b31)) (q (w 0x6dc144473f8b66 0x514349474184a6 0x95432f47398e72 0x1d0e17783e08cbf) (w 0x84e0e8821b0425 0x1d1615b84170801 0xe7c1b182e30b25 0xd8e259836a85c7))) (q (q (w 0x93c063870902bd 0x13821b5c1f503ee 0x834258849b085a 0x127c0e885bb05ca) (w 0x1a41718363041b 0xaac24f81d10016 0x8741938355054e 0x83400543638656)) (q (w 0x16ec10786fc885b 0xaac16783630016 0xc9c1958355059a 0xdac10e80c3018e) (w 0x12c434040c383a2 0x15c059800a818f 0x2be17280af0256 0xa9c057848f0c31)))))))) (q (q (q (q (q (q (q (w 0x31c19582cd0042 0xdac10e824b0d8a 0x127c06380c303f2 0xd54367420f83a2) (w 0x87424f80c7041e 0x176a063c1d106d6 0x74424d80af0862 0xa9c3828021093e)) (q (w 0xdac10e824b0656 0x2be0e880c303f2 0x10b2034c0690015 0x84034820f85c6) (w 0x30c0fc836b093e 0xdfc06280c703a2 0x10410742cf870e 0xdfc062849f018e))) (q (q (w 0x7441b580af070e 0xa0c0708268841f 0x15f2134c49f008a 0x141429e830f0756) (w 0xf941f182f10546 0x162c2ce858886c7 0x9441e283630ad6 0x12c42c682190936)) (q (w 0x34172808d0822 0xb3c107820d05a6 0xdb4062837f070e 0x3c426382bf015e) (w 0xaf42b481f9027a 0x12424f82e30186 0x10c0b7805f00b2 0x87412582690256)))) (q (q (q (w 0x3606381d106d6 0x7e4006835505f5 0x7441b5821d0186 0x10e385841c801b) (w 0x16627083870ca9 0x16202fc7050c91 0xe7c13d805986fe 0x23624f837f0706)) (q (w 0x16ec10c801d0e25 0x39407580ed0192 0x12d4046828300b2 0x9140e881f9093e) (w 0x4d41cf86c280b3 0x74413d82350bc6 0x2a046c1f1093e 0x7c404682ff020e))) (q (q (w 0x124419183210b56 0x62c2ed408d83a2 0x19a4127800d01a6 0x3602c81d105fe) (w 0x342d5805f02bd 0xc9c1aa82ab054e 0x127c0e8808d0656 0x4da006c21d00b2)) (q (w 0x16ac28786730042 0xcac122827b096a 0x10f42fe405f80b2 0x5ac00e86e8811b) (w 0x1cdc01a80670016 0x19cc2f186d300be 0x12d42d58235046e 0x744006824504f6))))) (q (q (q (q (w 0x3610e8059093e 0x16ac33986e10355 0x744122827b096a 0x360e886c1001a) (w 0x195a00ec2f50149 0x37422340358e7e 0x16941d582ed0952 0x67434b84c50982)) (q (w 0x4141a483770cb6 0x17e351869480b3 0xcd419980830c95 0x13141ba8532815f) (w 0x1cb429740c38d46 0x31e25f84c105e6 0x22a064c38d0671 0x1994144408b84ae))) (q (q (w 0x3b6253861d099e 0x1c8a095c31708e9 0x9142b841378952 0x5ae0ea85ce82bf) (w 0x8ca0c5c45f0d8d 0xa9c17240b98172 0x7c6091829c8357 0xa7414a812304cd)) (q (w 0x8361ad84848247 0x1782107c06d0ce1 0x1a2c31f42198842 0x134146424587ce) (w 0x9a61cd86928497 0xa0e2608735097d 0xaae221844905c9 0x166a167c03701a5)))) (q (q (q (w 0x74c2e4405980b2 0x13400886f485c7 0x274145828d01b2 0x7340f68105012e) (w 0xd44336401183d2 0xbfe03a83de85eb 0x99a02fc73900bd 0x70c13343638392)) (q (w 0x14ca1b5c29d052e 0x5fc11b43df8736 0x5fa1f3c00903be 0x60411a823303c2) (w 0x12d426c84db07ce 0x18e031833482ff 0x7aa1f3c4e509b5 0x40c28341eb80ea))) (q (q (w 0x1076154832a8207 0x26a0cac13d0329 0x35414540bd817a 0x10b6112829681ab) (w 0x10c60e9823d0b85 0x1602223c3f50945 0xfd415e441b8836 0xf361e68580857b)) (q (w 0xf621e9c3d30b01 0x117c2c043d987ea 0x101620285808893 0x1602204c4090b01) (w 0xfd40b7440f881e 0x107e20f858082df 0x108a22fc4a10b01 0x12742c0442387ea)))))) (q (q (q (q (q (w 0xf561ea8580893b 0x160222dc45b0b01 0x5a42c0446188c2 0x1286314858082d3) (w 0x1602251c3f509b9 0x13c2c04407880e 0xc161828580809f 0x160226ec59f0b01)) (q (w 0xf442c044e18d6a 0x102e205858087a3 0x160209cc3f50271 0x1ca42c043f589e2) (w 0x82e105858089e3 0x1602282c5f70b01 0x62c2c040438086 0x118c13984868317))) (q (q (w 0x17e253805e8a0f 0x79c0f584ab0dd5 0x1adc2f384c1098a 0x11a287c6bd041e) (w 0x5cc118822f0062 0x6f418181970456 0xc0401b80ad018a 0x1312018c24705ee)) (q (w 0x1bc19f419786ee 0x182c2cc8557028a 0x5b60d3816c8457 0x3a2117c31b0655) (w 0x3a60048175000e 0xdac09181110379 0x38402e804685ef 0x66a02ec297034e)))) (q (q (q (w 0x2240d840d581aa 0x6c6136829a8337 0x135a181c267046d 0x744376453d8892) (w 0x4442f94569843a 0x127422484d88223 0x16260d284588b03 0x19f22c5c6210a6d)) (q (w 0x162c0bf458d86f2 0x8620bfc4e50dbe 0x354103458b879a 0x3560e5860b03d2) (w 0x15e02b85d10199 0x37e07080df0b95 0xd60c182490069 0x1492070c23f05ed))) (q (q (w 0x7b400a81cd039e 0x186c21d86ab03ce 0xbde1ef852e840f 0xdbc1ba86750365) (w 0xabc19343df8c46 0x149605a86cc855f 0xeac1d380550715 0x100c198809a8717)) (q (w 0x6ec22c804d0e2a 0x1a4c28c8553025e 0xb742cb860d0e72 0x6741ba836f0e76) (w 0x1d4107828d0b3a 0xb7608283490022 0x12ac17687390a5d 0x13041d586b30a1e))))) (q (q (q (q (w 0xa342ce82dd098a 0x1b8a16ec349020a 0xe1418143318682 0x17742468241023a) (w 0x13943108507096a 0x15f21c2c5370242 0x4842be434d869a 0x100e273857c8243)) (q (w 0x15f21a7c34f0af9 0x47c2be44e789d2 0x46e08d857c823f 0x15f21c1c3830af9) (w 0xe042be44e389c6 0xc46188857c8703 0x15f21cbc3970af9 0xeb42be43998732))) (q (q (w 0xc5618a857c875b 0x15f21dac3b50af9 0xc642be43b18762 0xede1db857c8633) (w 0x15f21d9c3b30af9 0xee42be435386a6 0xebe1d7857c8773 0x15f2093c1270af9)) (q (w 0x4542be437d86fa 0x44e089857c822b 0x15f2087c10f0af9 0x4942be41298252) (w 0xf0e1e1857c824b 0x15f21dec3bd0af9 0xeec2be43bf877e 0xf061e0857c8777)))) (q (q (q (w 0xe7a1cec3a30739 0xe8c1aa439f8746 0x37e07180de86ab 0x5fa01ac21b0069) (w 0xb7c39840e384d6 0xb7e1a683f482ff 0x126a1d1c37d064d 0x10021b3c36706d2)) (q (w 0x572100c4810402 0xf0a004c0050012 0x4cc0b7415d8622 0xda61be82e48267) (w 0xe6433343f58702 0x138c0da81bf0512 0xa8c294853289d3 0x141e24e853c8547))) (q (q (w 0x143e09481c90531 0x14660e8845f0935 0x14de190837d0b1d 0x1c9a29ec6d50df1) (w 0x10cc2708009026a 0x1b542fa8443096e 0x11a09ac3cd08b6 0x2d402b41998332)) (q (w 0x109c29740578972 0x153c22b44b985e6 0x121403281e88afb 0x163e1cd83dd039e) (w 0xdac14a812904cd 0x12d4291436b847e 0xc641db81b08a47 0x90409082988363))))))) (q (q (q (q (q (q (w 0x45409480468b27 0x6fe0df84728b3f 0xf922d5c13d0bf9 0x38a150c1490542) (w 0xe5c28340e3847a 0x170e13382348a0f 0x193c35f80df0be5 0x11a06fc21b047a)) (q (w 0x105c33c45c9823e 0x5c00a81ec8b97 0x5e27381b0802b 0xc9c195834d0565) (w 0x12a41c54005800a 0x109c2e541b18982 0x2dc023438b8852 0x1cea214c1e10606))) (q (q (w 0x10dc0f386ab0d0a 0x49c14d45cf8c36 0x109c25f45db89ce 0x33e06782ca8bbb) (w 0xccc15c852b0af9 0x175c269847b095a 0xe92295c38d067a 0x12c067457d80a6)) (q (w 0xad420484110a56 0xc2c1d2816108a2 0x68c23d833307f6 0x164404185eb040a) (w 0x175c25784d3095a 0x59a025c38d067a 0xbbc16580270002 0x2bc34184f70a26)))) (q (q (q (w 0xe9402584fd007e 0xfec204830b0822 0xccc0b081a3056a 0x12bc2568451040a) (w 0x134c2f5808308f6 0xe3419e85910bae 0xfe4335400180b6 0xa142a8402788f2)) (q (w 0x11fc01383328097 0x12c1044027871a 0x120c0ff83348097 0x2be213845680b7) (w 0x157a067c57d074d 0x1fc08441678b72 0xc3c15c83a90192 0x16d429d852d08a6))) (q (q (w 0x3261c684fd09ea 0x12c10183fb0671 0x402d80270826 0x16d20ffc33d071a) (w 0x424184807f0e36 0xe9c06783a5084e 0x95c1c6833d0c7e 0x80e000825d04be)) (q (w 0x1b220afc23d02bd 0x1c842b64285871a 0x80c18d85a08573 0x15941aa807f066a) (w 0xcf42b887210b72 0xa1415f8257071a 0x10ac24242cb8002 0xdd4193831b0662))))) (q (q (q (q (w 0x974101836d06de 0xe34000805b0992 0xd541428309867a 0x1c8415f82cb0442) (w 0x12a165c2170ada 0x192c01383f707f6 0xe3402d825d04be 0xc3c176863e8097)) (q (w 0x13f429d83a50596 0xe342ba825d019e 0xddc000825f067a 0x40c025833880b7) (w 0x59c081c38d00fe 0x15d4165833d0d92 0xb2e1c6800104ae 0x95c165815f0db9))) (q (q (w 0x16e02d85750002 0x80c18d83550b41 0x1fc0818335057e 0xe3436482170002) (w 0x1b9c0644103867a 0xe3402581090c3e 0x12e12e825f04ae 0x8e2064c5dd0615)) (q (w 0x3340568047034e 0x102406483a901e2 0x326120845103c6 0x69e15a87190599) (w 0x97412f841f0191 0x69c1b78251094e 0x95c2b2855d0092 0x85c02580cf06da)))) (q (q (q (w 0x159c00081fd0d92 0xcf41c6805b0206 0x15ac18d841c8193 0x32401381ff090a) (w 0x159c02580cf06da 0xe3436484a70396 0xcf410b81030002 0xd54184402780b6)) (q (w 0xe343648027057e 0x4241d34027842e 0x194031404b819e 0x109c29c850b00f2) (w 0x79c0f485ef0026 0x85c025837506de 0x72c01380910d92 0x95c12f825d00b6))) (q (q (w 0x619e838d0002 0x9e1a683150785 0x12e0dc81b70a01 0x18e0928113008d) (w 0x7b435181450b2d 0xbc417682c280cb 0x3261a6868e80f3 0x10dc2e7858f0d29)) (q (w 0x130420c8375097e 0xadc20b80e6819f 0x11e41ff41038682 0x44e137819a8213) (w 0x1d1420a83cb09d5 0x66e0d186f2824b 0x10ca0d3c2bb081d 0xc8c29841ff87a6)))))) (q (q (q (q (q (w 0x160211cc2fb0407 0xaf438b425d89c6 0x97e18a834d05be 0x66e20a819b0b95) (w 0x83c37981cd0d49 0x10040d1816484df 0x67c14442b587fa 0x138c250419f834a)) (q (w 0x97625a825c8597 0xa520cfc19f08b1 0x17cc14c405d80ba 0x12a42558532859b) (w 0xbee1c4833085e3 0x7e2184c70b03f1 0xbf619582fd0dca 0xc2e242835b0981))) (q (q (w 0x4dc25e843b0a71 0xcce1a68536861f 0x163c1ee820d0a65 0x10dc21d81e70c46) (w 0xe7a1adc4a70bde 0x23a075c36501d6 0x9432c408f8646 0xe961aa832c86cb)) (q (w 0x5a422f8407034d 0x634052416987aa 0x43c2e440a38146 0x11f40a281e6814b) (w 0x30e06184bf067e 0x1c720c6c1a102c9 0x36c19841a5834a 0x144c18f803f066e)))) (q (q (q (w 0xff40d182b50de6 0x193422c40db856e 0x106415041a38a9e 0xcbc0a080da834f) (w 0xd0420c828d0372 0x69e1e381a7082a 0x20e27780830a01 0x9416480530135)) (q (w 0xa8611f857280a7 0x15ca15ac1c50ae5 0xdd433e42c98c56 0x1a643a0838f063f) (w 0x18e03183c0865f 0xa2c14682550365 0x11ec1b08744866f 0xd8615b834108f2))) (q (q (w 0x1a5c39986b10a71 0x6e4351870d09ea 0x3c0f6438f8512 0xc8418082e4801f) (w 0x15ca180c1870d1e 0xaec204415182a2 0x8fc14c43a788b6 0xc5403141c5838a)) (q (w 0x8fe225857280c7 0x129c22a825901d9 0xa0c07b828c84b3 0x3de12c84a707be) (w 0x15ca0abc1570ae5 0x75436c42838626 0xc4e1eb857283ab 0xabe2b98383055d))))) (q (q (q (q (w 0x15ca0c8c1910ae5 0x734032417382e6 0x10fc19f82f080cb 0x50427785568753) (w 0x9242b941418292 0x93e12785728493 0x15ca123c2470ae5 0x70c2b9424d849a)) (q (w 0x5660ac85728387 0x15ca0aac1550ae5 0x90c2b9414f829e 0xf4e22685728487) (w 0x15ca1eac4450ae5 0xe42b941938326 0x5d60ba85728073 0x15ca01bc0370ae5))) (q (q (w 0x5c42b9417982f2 0xce019857282e3 0x6021ebc63b0ae5 0x6f42b941818306) (w 0xf7e31c8572837b 0x15ca108c2110ae5 0x18f42b9418f831e 0x5de0bb857287ef)) (q (w 0x15ca1fcc6030ae5 0x4ec2b94007800e 0x71e0e385728277 0x15ca083c1070ae5) (w 0x1bdc2b941898312 0x5ae0b5857287f7 0x15ca018c0310ae5 0xf442b942cf859e)))) (q (q (q (w 0xff626e857287a3 0x22200c4e10ae5 0xd42b940098306 0x101e2928572806b) (w 0x15ca074c0e90ae5 0x3842b944098c2a 0x103e291857281c3 0x15ca071c18301c5)) (q (w 0x2ac2b9418389d2 0xfc61f885728157 0x15ca1b5c36b0ae5 0x7142b941bf837e) (w 0x15e02b80aa838b 0x2ae0d681a90321 0x2a0d4c1550b89 0x64a0d6c1d702aa))) (q (q (w 0x7e220ec46908ca 0x17120d4c16b0352 0x1244121840901d2 0x5560aa8610884f) (w 0x10ae24481a90655 0x7ce0e9824303e5 0xc6425885d909b1 0x11740c183d508e6)) (q (w 0x81c0cf85ca8867 0x79c00a85f10a9e 0x104c35e83c70b7a 0x16240c683fe833f) (w 0x1abc02886a6831b 0x14440c682890516 0x17c400185170a9e 0x52c1e38413039e))))))))) (q (q (q (q (q (q (q (q (w 0x44409140518286 0xf4c1724111852e 0x4441b18122831b 0x19721b1c23d0247) (w 0x2cc0654445847e 0x1b2c36882f08167 0x113627a87328897 0x112e10782690895)) (q (w 0x27406b80250a29 0x5cc0c9409d833a 0xcfc1d4869481af 0x2a061c0c30d46) (w 0x1024121814f0b66 0x25a0f9c22703e6 0x34a035c07d00d6 0xca204bc24f0072))) (q (q (w 0x115c266433f8406 0x1a3401f83590aa6 0x129c12c862304b6 0x115611f8304807f) (w 0xe3a22bc27b04b9 0x12e0db804b0e72 0x42c22cc7390a01 0x13cc17586fa8217)) (q (w 0x3d428a42eb8cde 0x18741ac84b888cb 0x120e2f784a7099e 0x81a242c6610b61) (w 0xc8421344a18b1e 0xa1c0af8652884f 0x83c17f80c2895b 0x3740d0826085ff)))) (q (q (q (w 0x182410483350a42 0x13142f3847b0e66 0xa1c0af42098982 0x139c2cf81c482bf) (w 0xc64224847484c3 0x15d2257c4110826 0x112225ec2870b72 0x1a241f244c98826)) (q (w 0xcfc193829f06da 0x80e38f813d0406 0x23a090c1210ad9 0x1942017c02f0082) (w 0x23e2b68157049e 0x15b2030c37900c1 0xe0c2b6415780e6 0x936126856c849f))) (q (q (w 0xcb405280210155 0xc9c2e28037059e 0xe0c0038247055e 0x2ae2e28326806f) (w 0x160a08dc11b0ad9 0x3cc1c742af8a0e 0xcfe3a0828b0bfe 0x160a165c3150595)) (q (w 0xa240da82cb0b9a 0xe3e20c857b0826 0x95c12ec25d0b05 0x15dc1c784cf84a2) (w 0x138c0c5438f8826 0xe3c22f85cd0b06 0x1c2c0fb418b8826 0xe3e2f985da83ef))))) (q (q (q (q (w 0x17fc2e6825104b9 0x16ac2a3425d80b2 0x134e20c8243087a 0x157c07c81a704b9) (w 0x7f4121872509a6 0x1a3421f85ee834f 0x37406c86a084bb 0x1a8c34b825d0bf2)) (q (w 0xa3414581b9036e 0x97607c857b0696 0xde41a5c25b0365 0x188c076828d06e6) (w 0x3e412e84570b06 0x28a12ec1fd00b2 0x8742b481f7010e 0x69c2bf825d0abe))) (q (q (w 0x15ec12181d30e4a 0x85c12b833e834f 0xcdc07e85b483ef 0x1a5c1b084bf087e) (w 0x954129804f0d46 0x160c15d832f067e 0x15ec121872503ee 0x17520d3c1a70aee)) (q (w 0x12fc23c83e10dde 0x69c2bf843d0832 0x6ca0d3c57b0486 0x95414686970b1a) (w 0xaf400c41b3867e 0x10440c5857f05be 0x10f40a0808c8033 0x97c1a2806b0afe)))) (q (q (q (w 0x157c02c80f90032 0x660d382430e4a 0x52423c82a307c1 0x175404684bf06f2) (w 0x1ae34b86a3087a 0x1c94035825f0afd 0x5060d382bf0486 0x61e0c385df05e9)) (q (w 0x504208818b0afe 0x50600c81a70486 0x10440c385d50afd 0x15fc210818683ef) (w 0x5041bb81f700d6 0x1c940d382bf0032 0x1642af40198486 0x15da035c34d06a2))) (q (q (w 0x16407c81b304ba 0x10fc0d8406b80d6 0xddc3028197036e 0x1ac2af834f01fe) (w 0x1c9412180190676 0x6411e85788033 0x1ae15b80e68033 0x164113800d0ad9)) (q (w 0x25a006c55f050e 0x1884172800b0062 0x12d40e984070e02 0x5d40bc843104d6) (w 0xc600c82e302e6 0x15b42d2838907cd 0xd2425a826b0062 0x342bc80e30abe)))))) (q (q (q (q (q (w 0x341c285788063 0xba416082a2812f 0x38e2bf85e9026e 0x4f407182090625) (w 0xdc404d807103f2 0x3ec3318377017e 0x127403f80970ada 0x86c2bb8031091a)) (q (w 0x64263800d0af2 0x16a006c55f0692 0x15e410d857703c6 0x15a018c58301ee) (w 0xe342d2405787f6 0x160c00c80570ada 0xc429881ef0692 0x74c00c81f88063))) (q (q (w 0x362af800d0062 0x8a2018c4130afd 0x1f4029405788be 0x105420c819b01b6) (w 0x108c230405b856e 0x2e2038c47708e6 0xf7c2c9817d022a 0xad415081c504c2)) (q (w 0x25e1e5870e80fb 0x190a05cc3810649 0xdfc2b640bf8122 0xc840ec872e81b7) (w 0x10fc21c803e81c7 0x1654182411581da 0x37e27380de826f 0x1c0a0a0c2bd05a5)))) (q (q (q (w 0x8841b1417d862e 0x34e069856c8337 0xe8a0d3c6d30ad9 0x6a20d8c321069e) (w 0x6a20dbc3270cf6 0x139c28741a98932 0x1984125809a83df 0x1b403a826909fe)) (q (w 0x79c0a1865f03d2 0x1fc20682530396 0x5cc31a84da83ef 0xb3c05283b9075e) (w 0xdc25a87010016 0xde1c18007048e 0x10ec1ee820d09e5 0x29635e84c1097e))) (q (q (w 0x12bc0fb840f0b0d 0x13240c184e30596 0xbbc1f084190826 0x160c37584c509e6) (w 0x29423c84a70956 0x83c05d81e703d6 0xb92052c6bd0d6e 0x10cc0c184730622)) (q (w 0x1440c1c49d0892 0x1af435b84c709c6 0x11f425f84350396 0x1874242864c80a3) (w 0xd64028858304b2 0x794134814d06ae 0x1af435b820f0296 0x11f425f85e7039a))))) (q (q (q (q (w 0x104c02d820680a3 0x83c134854f015e 0x133412c81ed00ea 0x138c0c1405b897e) (w 0xd6402d8583033e 0x7b403984f306ae 0x12fc21a843b00a2 0x12040e681cb0bce)) (q (w 0x14635e86b708fa 0x1440f480a502ad 0x2e2028c44b068a 0x17d4172817f092a) (w 0xccc1a682a90842 0x29622c851480b7 0x4f409781250609 0x1b403a869309de))) (q (q (w 0xfc400540af847e 0xcac24a8323000e 0x76402b4007847e 0x94414384cf0aee) (w 0x15ec15b82c480af 0x154003829f00ae 0x36404a80a50372 0x1cc2b6838300f6)) (q (w 0x16c321828d033a 0x15e145809103c6 0x120425f818503cd 0x12fa04ac3ff0212) (w 0x13ec23d831d0e66 0x25420b8029066a 0x1ce435181a304de 0x3742c1804f006e)))) (q (q (q (w 0x134052865f04b6 0x67412880570136 0x15b403a828d0516 0x16c32182bb00e6) (w 0xab411740298122 0x136c1c48397066a 0x161c271849f0c6e 0x42c32682530b06)) (q (w 0xe0c02d85c70e72 0x3d408080730ada 0x1aa01bc2510126 0x16c321810b0342) (w 0x105c07a81010122 0x16c3218093006e 0xa2201bc0730122 0xde07a80370096))) (q (q (w 0x13c2c181150bdd 0x40402d82bb006e 0x193407640378052 0x13c09e85830d26) (w 0xb6c220404b88aa 0x12fc179837b009b 0x11f42f385410a96 0x13e02881e70d26)) (q (w 0xcd2026c2d90099 0x15e17984c108f6 0x15c178837b0981 0x15142a0804d072a) (w 0xe5419a40578a96 0x15c25f847b0956 0x1442a2866104b2 0x15e07a80910c86))))))) (q (q (q (q (q (q (w 0x129405781c70b0d 0x1cc2b684bf00d7 0x130204ac05b047e 0x1cc2b682f300d6) (w 0x1a40cc406b847e 0xcc2a185870a06 0x1304059837b0206 0xbdc21284a9055a)) (q (w 0x4bc309856d0706 0x13bc09682b10b8a 0x1a4255830a80d3 0x184c005809500d6) (w 0x4b409781310562 0x79402b84ef000e 0xdc025804f027a 0x3c408080f50126))) (q (q (w 0x16c1c182bb0052 0x1cc2b6806d00ea 0xa62718582800f 0x42a01bc17903fd) (w 0xa2c24185ff01ea 0xdea025c4a70982 0x1524146804d01f2 0x13f405287390a7e)) (q (w 0xbcc025825b0c9a 0x12e25384bf0982 0x13625384830981 0x5fa027c2470ad9) (w 0x17410a405785c2 0x17610d81d10426 0x1452034c0770459 0x13612c804d04b6)))) (q (q (q (w 0x2fa028c0510afd 0x1ae028834900b6 0xdb41c18157085d 0x24c06480508127) (w 0x2561cb85828127 0xa2a049c0930af5 0x7b40c28093013a 0x1c0f4847d097e)) (q (w 0x119204ec06b00a2 0x614357809d0202 0x4dc20b84bf0902 0x7a423e81ed027a) (w 0x2760498051000e 0x3d40d2804b0bf1 0x27414682890202 0x120409e8137082e))) (q (q (w 0x7a40f6859908fa 0x1441ed8093000e 0xffc25485dc800f 0x13412a826f05ba) (w 0x16740ce83db014a 0x14409e84550cb6 0x1a6400880750186 0x12e003806b041e)) (q (w 0x132c25f84a905b9 0xeac09783ff0972 0x12c02a871509d6 0x115432d859d07b6) (w 0x1d40618051027a 0x83c08286990022 0x1a52025c00700d6 0x11e41e583c909de))))) (q (q (q (q (w 0x14409e84550096 0x1a6400880750186 0x12e003806b041e 0x182c0ce816507fd) (w 0x11f425f84b90902 0x167432d86930d66 0x1441ed86990186 0x79c0e680030a22)) (q (w 0x41400880750096 0xe035820f000e 0x5640a883550155 0xdb400183d108aa) (w 0x24402586930d66 0x1d4061865b0b3a 0x83c08286990022 0xe028800700d6))) (q (q (w 0xf425c828504c5 0x1acc23e81bb097e 0x182c0f385170a3a 0x67402883db0d26) (w 0x1d4061865b0b3a 0x83c08286990022 0x101a01ec00700d6 0xfb4156848f092e)) (q (w 0xf409e83f30daa 0x14411f80030822 0x167412886b90ada 0x1a6400880750186) (w 0xe003806b041e 0x109a003c21f0225 0x77c074401183a6 0x12e1a88186807b)))) (q (q (q (w 0x1201bc4b7006d 0x126418440058646 0x1461a98062809b 0x1f2031c41b0269) (w 0xd04268406b85c2 0x24e25a858280fb 0x160a04ec49f0b05 0x12cc2c140a58962)) (q (w 0x2ce24e8582815f 0x160a05cc4e50b05 0x13542c140c984f6 0x3a6224858281b3) (w 0x160a076c45d0b05 0x9c42c140f588c6 0x40e13585828203 0x160a082c2810b05))) (q (q (w 0x9d42c1410b84e6 0x45613f85828227 0x160a092c27d0b05 0xe642c1412f8806) (w 0x4d624385828263 0x160a09bc4d90b05 0x135c2c1414d89b6 0x55e26383a082a3)) (q (w 0x111a0acc4c70739 0x2c42b64165898e 0x306060856c8163 0x15b2056c0ad0ad9) (w 0x2d42b640c5818a 0x5e61c3856c816b 0x15b201cc0390ad9 0x4642b6417f8482)))))) (q (q (q (q (q (w 0x45e08b856c8233 0x15b208ec11d0ad9 0x4342b640338066 0x47e08f856c821b) (w 0x15b2087c10f0ad9 0x3442b640cd819a 0x32e065856c81a3 0x11a01dc0bb0075)) (q (w 0xf1c2e540bb81ea 0x4da0c1c45101d2 0xf540df418581ea 0x9e405680ee830f) (w 0x66605a80cc81df 0x2620c4c0b10311 0x2d411d40998686 0xf60278175007a))) (q (q (w 0x4da0cfc24f0659 0x36c2e041a18192 0xd3c12783268347 0x6e615d8404834b) (w 0x892095c41f0255 0x6ee14a8299014e 0x71e05780a505c9 0x73618a841f05ad)) (q (w 0x79604e81010299 0x5420f5c3cd0a31 0x11a0a8c029013a 0x183a085c1130216) (w 0x2740d041ed869e 0x27408281368343 0x11bc1d98470820b 0x1c1c741f78b52)))) (q (q (q (w 0x55c06c41ff843e 0x16a41e0847306ba 0x82605880cc82af 0x34a106c72503f1) (w 0x93c0db420f803e 0x124417e42158ade 0x83c0cf421b8926 0x8a60b98234843b)) (q (w 0x8b607480b9026d 0x8be0e480b90535 0x34a11dc0030ae9 0x3c607880f90ade) (w 0x8b2120c1d30475 0x8b6059810b038e 0x91e080809d026d 0x13d421d8743061d))) (q (q (w 0x92e1c983910c62 0x99a077c08901dd 0x18741c483bf0632 0x116c2e6803684af) (w 0xde2bf85ef086a 0x96602780ad046d 0x188c019836d01a5 0x9e40648277008e)) (q (w 0x4941144033809e 0x45412c42298126 0x4434f41158126 0x16d4054806084b3) (w 0x94412984a90422 0x19dc2cd84c50982 0x18634b80ff06ee 0x126c09b80ed07b1))))) (q (q (q (q (w 0x84608e80468153 0x176080809d00b9 0x11d417c83190459 0x2b4023425b81d2) (w 0xe4069425d8606 0x3ac09a403982f2 0x10ac1a6820e81d7 0x8a2107c215049e)) (q (w 0x484166421583a6 0x2e40cd425f815a 0xa7408985f28337 0x57c08c8263852e) (w 0xf0a134c0b90442 0x17cc0f8415782ae 0x9ae081814c83e3 0x4da137c451048d))) (q (q (w 0x77c01e42718206 0x93c1a7821c807b 0x12240108190843b 0x78406280c10016) (w 0xfdc0b982290466 0x5fc14b40218126 0x306090812f0206 0x142062c12f04b5)) (q (w 0x2242e940518262 0x1b5a119c21f071e 0x2e4070425b84a2 0x24c092818481c3) (w 0x28632380a0824b 0x11c05080ed0209 0x25418c801b05ca 0xef41e182b30262)))) (q (q (q (w 0x7c065802902ba 0x67c12786450236 0xa4013401b869e 0x6e08d824f0036) (w 0x68201ec0930079 0x13c10e40a18126 0x8601080468197 0x6b417e80bb037d)) (q (w 0xd341db810f023e 0x83c0d4816b0ca2 0xa4127856f036e 0x41611480468177) (w 0x157c00180bb0ae9 0x23205dc5790036 0x7e409e80bb0316 0xc12085750032))) (q (q (w 0x15fc00d85790abe 0x14602280508037 0x3b409883ad030d 0x2ee1bc8606811b) (w 0x4407483f70151 0x24c06480a10486 0x1a5c03440a9813a 0x1a5c35e8532821f)) (q (w 0x2ec305806f0736 0x1bfc0e641858b32 0x15ec09281ab00a2 0x106405982af0802) (w 0x146049834f0826 0x1440c282030ae9 0x1a43384051869e 0x52c34b86bd0b2e)))))))) (q (q (q (q (q (q (q (w 0x2ee05d86910286 0x2ec2ba8019089d 0x6c01480510aee 0x2a42db401b8afe) (w 0x90400185750032 0xa42bc801b0abe 0x640ca85fc8037 0x15e40c586b70aea)) (q (w 0x6e2bf801b087a 0x412014c56f03f5 0x6ca028c04f022a 0xad431940a981f2) (w 0x456049826a820b 0x1fc04c83430179 0x40404e82328133 0x42c18c8156817b))) (q (q (w 0x50e093812f0226 0x4da0a5c38102b9 0x29404680ed0916 0x4bc0a5809505ca) (w 0x3b41b4408d8036 0x52c0468135077a 0x49c1a782b50286 0x23600d812f0abe)) (q (w 0x50a0aec1030035 0x15d20a1c1130be6 0x6413141858b46 0x157c09381850442) (w 0x23400d812f0afe 0x6f41508298811b 0x616093812f0262 0x4d41de80ed07e9)))) (q (q (q (w 0x49c097834f030a 0x93414c41858206 0x76c286418b8242 0x1e044800702de) (w 0x15da044c34f0285 0x157c046801b017a 0xa641248224811b 0x61c17241438536)) (q (w 0x42c06c83190506 0x36604a8131025e 0x3d40df81870319 0x4c4097859f0762) (w 0x4bc06c81c5012a 0x3d413040d98036 0x4bc06c815d026a 0x640ca40d98036))) (q (q (w 0x168c23f857507c6 0x1fc1a2843d066a 0x104c062416f8712 0x17cc0b781878822) (w 0x12a4151416f8262 0x130c0c182e70956 0x3b40e9835f05ca 0x6bc0a483bf06da)) (q (w 0x6414c846b07c2 0x3d42cf85a30aea 0x4d407483c7087a 0x3a4018812f02de) (w 0x4bc0b7815d026a 0x172018c57f0036 0x61c32041498032 0x3a2098c1310be6))))) (q (q (q (q (w 0x51c0988135035e 0x15dc08081490aea 0x15fc06c843d0062 0x6e046801b025e) (w 0xaca018c11700a1 0x7d4083809f0072 0x6dc1a881a90656 0x27c014408d8ade)) (q (w 0x7c04680d3035a 0x6a40db832b06a2 0xb92014c56f02d6 0x7641eb80310072) (w 0x14201cc04f0192 0x16d414f80490912 0xdbc23c84a907c2 0x94c12a836d06ea))) (q (q (w 0x23606a84c5097e 0xae018802b00a1 0x12640f0867f0015 0xae01e83510056) (w 0x95421d830d0b69 0x12ac25484bb04a6 0x33c1a380d5011a 0x168c015857b0832)) (q (w 0xae2ba85770446 0x13c01c80b5046d 0x1adc04980c903b2 0x15d405d85750056) (w 0x15e400d857f0abe 0x74c0c485548057 0xa40bc80db05ca 0x6c19780298032)))) (q (q (q (w 0xc600c844f0aee 0x214023804900c1 0x7e404982150a62 0x64227857703a6) (w 0xac01883770baa 0x6c2bf85790abe 0x6400681f48057 0xc12085750063)) (q (w 0x6c01580910af2 0xe625d80ce8057 0x11a01ec43d032d 0x274053822f000e) (w 0x3d4003c21f0202 0x44c0f8810a8093 0x104c35d857480c3 0x18408840858afe))) (q (q (w 0x6c01e826880c3 0x236015857f010a 0xa640a680e50421 0x24c081817f024a) (w 0x5ec0c0409f8172 0x47411a80eb04ba 0x27c14c848d0ab6 0x2e4081809302fe)) (q (w 0xa7408e810a814f 0x3415c40b5852a 0x23400d803d0193 0xe7a01ec57f010a) (w 0x24c1384085815e 0x2cc05c80e9011b 0xf601e802b015f 0x1760af805d0aed)))))) (q (q (q (q (q (w 0x2e415a81030531 0x34e08c80cf849a 0xaa046c48d0119 0x14206cc03d01a6) (w 0x27c216848d023a 0x27e081824d0172 0x934086811d0041 0x3642af40218206)) (q (w 0x39605d84bc81b3 0x394075c0bb0ac1 0x39606c802b0afe 0x3ac015803d01c1) (w 0x3662bf80d901ca 0x11412380850269 0x2d2003c0070092 0x11612680b9056a))) (q (q (w 0x28415a8091013d 0x43408e804701ea 0x142023c0b9019e 0xa62024c1c303b2) (w 0x124080824d0172 0xaa010c0490042 0x11e06c803d008e 0x36402386b90035)) (q (w 0x2e403040478aea 0xad40b382948093 0x40c12482870172 0x146015803d008e) (w 0xa52030c5b303b9 0x92405c82b50206 0x11c00d8091001a 0x6e028802b007a)))) (q (q (q (w 0xa6411b80ad0be5 0xf62f7801a8057 0x15da023c57f087a 0x1462af8019089e) (w 0x139c128825f0199 0x93c01340858242 0x6a04fc4e70242 0xb5434840ad8c46)) (q (w 0x33605d857e816b 0x15fc05d811b0195 0x9940c540cb808e 0x15fc01a85750176) (w 0xd62738047056a 0x33e023822506d5 0xce40b184530495 0xadc20a85cb00a6))) (q (q (w 0x6c20c84a7078e 0x1c7a06cc07f0afe 0x1c2070c0470472 0xedc0b985c30436) (w 0xad40a1826103de 0x74c023824909ce 0x944147825680e3 0x139c1b5801b00e2)) (q (w 0x3841fa8047056a 0x15dc06780d90802 0x11c15a84e7006a 0xd62af857b017e) (w 0x15d400c8047036d 0xed423840718006 0x1b6c00d40cf88de 0x188c2d782ea81b3))))) (q (q (q (q (w 0x1c406c80cf036a 0xadc2e5845108a6 0x2fc20c83c70846 0x6c01a857909be) (w 0x1c62af857b0afe 0x102c0b481750839 0x9401f40cf829e 0x34403d85ff0136)) (q (w 0x8c409d40258ab2 0xf1428c8025016e 0x9141f280f1086e 0x4f414f801f05ce) (w 0x2c328842b000a 0xaec0088409019e 0x15d400c85b700e2 0x15e4001824109be))) (q (q (w 0x11c2af80bf006a 0x15fc2bd84190036 0x6da008c0cb000b 0x137c00885750032) (w 0x6c0238005069e 0x46066809e800b 0x6440c983d30075 0x167c094814f02e2)) (q (w 0x139c15a80270156 0x9241a68155013e 0x11c12d806a803f 0xb9422884e70036) (w 0x16a41be838108e6 0x139c0088575003e 0x1418a8047056a 0x129c02382588023)))) (q (q (q (w 0x15e400185750036 0x141a6855f0022 0x460088578803f 0xcc1ab83d705c9) (w 0x15dc17b82a7009e 0x46c21b843b039e 0xd6c0458207033e 0x15fc02380bb0bde)) (q (w 0x141a682bf0036 0x460088575003e 0x962bf80b50035 0x46c02781990355) (w 0xd340238025033e 0x104c01b83f5003e 0x6c2ba857f0022 0x1a1c2de4011800a))) (q (q (w 0xfd414f81d70802 0x6a40db83290016 0x4400c815502d6 0x11c2bf8005069a) (w 0x46058800a800b 0x71200fc0810105 0x442e8402584ce 0x141c6801a8023)) (q (w 0x129c2bf84370bca 0x141ba836f0036 0xe42508532804f 0x6c253857f086e) (w 0xce002837506de 0xa602380290ae9 0x182019c0330c45 0x11c2ba856f001a))))))) (q (q (q (q (q (q (w 0x188a006c029000a 0x6a013c01b004e 0x104c013401b8066 0xf42bf800d0036) (w 0x141bb80ac801b 0x361ed8005801a 0x6e002800100b5 0x9e00283fd0ae9)) (q (w 0xa604880c90ae9 0x15d40af80850415 0x6c014824f0576 0x15dc05780050836) (w 0x2641b2820a8037 0x149c15d85770af6 0x13041bc83730d46 0x106c253821700b6))) (q (q (w 0x198a014c005004e 0x31423a80bf060e 0x2e411681c90256 0x15c00d802901d2) (w 0x6e00283cd0836 0x12014c3130009 0x89c15c4033811e 0x2440f940358122)) (q (w 0xe602c8578806f 0xe42bc80a90aed 0x6c2ba8035006e 0xaec19180428037) (w 0x15c0e384050936 0x2cc1e6841b01d2 0x42bb4035800a 0x7b41a785348003)))) (q (q (q (w 0x6c2af82210002 0xde05780050aea 0x7da01cc0f70af1 0xfd41d3845b02da) (w 0x14f40ad81530156 0xb7c1a783cd0836 0x9c01c80050362 0x15d400d80370abe)) (q (w 0x3a402581b8804f 0x1405983cd0836 0x6c2ba855f004e 0x16ec1b382e48037) (w 0x13c43178505010e 0xf4411f82bb07e2 0x117c1e6841b00ae 0x18c1724027800a))) (q (q (w 0xf3420d805701c6 0xc0201bc00508be 0xaa42c583510bea 0x101415d80050836) (w 0xee15480048073 0x1201ec23f0009 0xfa4002403f879e 0x11e1f980048087)) (q (w 0x12025c3ed0009 0xac4002404f87d6 0x18600682a480af 0x12031c4210009) (w 0x56c002406b82a6 0x1ee1f7800480e3 0x12040c4430009 0xb24002408389da))))) (q (q (q (q (w 0x21e006852e810b 0x12045c18f0009 0xab4002408f82ee 0x26e30080048133) (w 0x31a04fc72b0009 0x171c002400d801a 0x2b627880048153 0x12058c2ab0009)) (q (w 0x106c00240b5860a 0x2ee1e68004816f 0x1205fc2190009 0x14f400240c58bea) (w 0x3262c58004818f 0x12026c04d0009 0xfc400240cb8602 0x33e1fc8004819b))) (q (q (w 0x12068c54d0009 0x75400240d9888a 0x16e02d800481c3 0x1ea002c1eb0009) (w 0x2a203dc05700e2 0x1ec2e2800509be 0x31a002c0bb016e 0x117c05d806b01c6)) (q (w 0x74401a8005016e 0x2d2002c01b0aea 0x15dc31385ef086a 0xc2bc401b800a) (w 0x1a6417f40038abe 0xc00d80ae806b 0x68c1724003800a 0x2be02b83a480f7)))) (q (q (q (w 0x140f180370005 0x2d400480ac8007 0x1b6c0f180c90576 0xc640e481568013) (w 0xa01bc04109ce 0x12013c01b004e 0x1600d80270012 0x2604a837d0779)) (q (w 0x2ec07480b70071 0xe00280b30006 0xc9c00e802f0145 0x85c1264005813e) (w 0x9401b81c48037 0x139c082401d89ce 0x9940bf81a6804b 0xd42af402783b2))) (q (q (w 0x2c405f402f8aea 0xde24a8321006b 0x36c172803f0069 0xec01b832b02f2) (w 0x17ec0338138806b 0xea201bc00302fe 0x13042af806d00ea 0x2fa01cc42f098a)) (q (w 0x24c01b403f886a 0x106191804c806f 0x40c04982910055 0x32a015c0a70172) (w 0xec1a8809b018a 0x3bc2f9404d80c6 0x99401381590526 0x9e10f80490232)))))) (q (q (q (q (q (w 0x12405c808d0055 0x1c9c027404982fe 0x10a424b81df0096 0xac07a84670392) (w 0x5fc02480a70126 0x1fc01181408057 0x1ae43318585060e 0x8e001803b01f6)) (q (w 0x131409e8435008d 0x158c2b081cb03ce 0xcf401d83770046 0x2e40f2402380c6) (w 0x16941c4838d0126 0x4f403180848097 0x12c2b080390c4a 0xec1bb833d0046))) (q (q (w 0x1c40164023806a 0x65c21a817d008e 0xec03180b90282 0xeac18382d10006) (w 0xd407d833d06ee 0x362011c0230abe 0xfc262402d80c6 0x8c01a80d106ee)) (q (w 0xd4401d802c8047 0x8e011805a805b 0xd6356806503d1 0x2ac045808f00f5) (w 0xd5400d82b5015e 0x6e10b84df0046 0x15d400d805f0abd 0x85c0bf80268037)))) (q (q (q (w 0x15ea000c0010036 0x894022401b8046 0x1ae42af40278002 0x9e01385750073) (w 0x452010c0010042 0x158405c85a50712 0x18b4013809d0072 0xbc01180210002)) (q (w 0x10bc03b80c28043 0x9e1bb86990d5a 0x5fc09184690055 0x34c05c8049014e) (w 0xa8406b81ba8057 0x179c0f3813d0206 0xf415a800106ee 0x842ba802b0172))) (q (q (w 0xac2ba80270002 0x1a013c0210002 0x9c00181010172 0x92000c0010042) (w 0x4840c5824d04ca 0x1e15a800109ce 0xe2c1b98379010d 0x1c2bd86230bde)) (q (w 0x13ca003c0030046 0x182c2cc813f00d2 0x17bc21f86a30c46 0x13cc03980348043) (w 0x130421c843f0cde 0x157c25385ef056e 0x190c00085750af6 0x1e00180070046))))) (q (q (q (q (w 0x76093834f0039 0xa7c0ff8133008d 0xb0c13681c108da 0xefc1838319002e) (w 0x87c03e8389077a 0x17bc21a80210aee 0xadc311836d0cde 0x8c251857b0682)) (q (w 0x15d4273801d024e 0x1e00080070006 0x15dc112873d0181 0x15d42af8001000e) (w 0x2740808036802f 0x28422885ca803b 0x7403981e90902 0x15d42bd855f002e))) (q (q (w 0x8c0008007025e 0xbec09a40178006 0x8143a2825108fe 0xadc1a080e70402) (w 0x7a00ec003082e 0x58c04183390e0e 0x4f40a2813f0712 0x182c09a801d026e)) (q (w 0xd0404080ed014a 0x52c00482e5056e 0x15ec093812f069e 0x22400180230946) (w 0x1c2bb8575030a 0x5c05e8001002e 0x126a000c001000e 0x2a419581650086)))) (q (q (q (w 0x13041b6804103f2 0x129c00081d3047a 0x1c9c19540078006 0x824070804103f2) (w 0x147a004c1d3049e 0xce4029816301ba 0xadc03f869d0d36 0x105c2af8003050e)) (q (w 0x1c01186430036 0x66a00bc5770006 0x1e0008017000e 0x129c30b8001095a) (w 0x12941378108802f 0x2e402e84a30c2e 0x84c0b081fd0046 0x1c00b809d0202))) (q (q (w 0x1a00bc0030002 0x600b800101be 0x157c11d80078af2 0x16407b8032802f) (w 0x42af8017000e 0x7600081f28037 0x740e88243019d 0xd2c146401d802e)) (q (w 0x1c408f8010803f 0x2a4392800900d6 0x137c004c241041a 0x1a5c00f40118abe) (w 0x10fc00880f90bfe 0x6c00b801d0bde 0x542008c0070abe 0xea200dc0ed014a)))))))))) (q (q (w 0x130421784c500ee 0x904018401f8d5a 0x862af8017000e 0x5c010824f0011) (w 0xd840064009800e 0x1bc409c4023856e 0xc008809d0126 0x94400c81b30aee)) (w 0x90401080170bfe 0x1c004801d01f2 0x98abe 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193),(1,102),(2,66498889973065539894059154),(3,64),(4,152),(6,4501473984977266327596),(7,29139474128901),(10,4630945797),(12,1548469),(13,1058467970504704096),(15,50581092016157),(17,31435871744623645576060972),(20,1482796),(22,13490135084),(26,3320756235979477721108),(30,1941548),(32,14161510581),(38,1646745),(40,12147146776),(43,1613957),(45,1646688),(48,178125984538628),(52,32039854976023651869237269),(60,4021858630813608386630),(75,468430990793285667),(76,15705260229),(79,14765719685),(102,129757539770412),(106,35738289102901),(135,3911052046337445175317),(141,88520954478620),(203,7248551965),(210,115458989359132),(216,14698094688),(217,3542067626367602917405),(277,486418999882915869),(295,14831845404),(379,269902968419188923580549472274),(399,6510190637),(407,53330676473901),(408,56631157735497),(423,14563876960),(453,59930565206089),(477,8191345279406278180960),(535,6174449684),(550,4021795557326933180432),(593,13422633063),(636,3252489),(644,1254504710997364850692),(653,32039854976021453651410960),(660,3252549),(716,3691421716),(717,53330676531229),(723,1810540),(726,14765719699),(735,15235481796),(755,753715),(758,653663776060946523738429652996),(779,8188076061),(783,53332421574726),(785,1040476),(843,745501),(844,794715),(849,876589),(852,30240126902307),(904,48383209414675),(925,217710416633932),(928,35737819275309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2470953,get4 s2470953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2470953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x4602b85bf0199 0x15ea00bc0910011 0x142200ec009005a 0x79c0098711012e) (w 0x15d4006847d03d2 0x7420b82b70c3e 0x146a009c0170006 0x1540ce819705da)) (q (w 0x166c14683ab0952 0xddc07f86990c2e 0x3a009c0070026 0x5c16385ed028a) (w 0x3c00a8060801f 0x1cec15b852909f2 0x15d4251857b063e 0x24001804d0d46))) (q (q (w 0xa2007c33d0026 0x3c0038051065e 0x1aa4087400f802e 0x8ac2cc8439087e) (w 0x93c19180048027 0x24007834f034a 0x340348034800b 0x188c1c8811b06f2)) (q (w 0xe2400d83bb094e 0xb0c2128331060e 0xc9c14f80990636 0x3c0d8834f065a) (w 0x2400182b70682 0x4c34b8022801b 0x7f406a8223000a 0x16c251857b0aea)))) (q (q (q (w 0x40018007001e 0x34096800a800b 0x24007834f0b5a 0x1e417b81e6800f) (w 0x179c34b806f0716 0xdb412785a7085e 0xd3c01e8011000e 0xc15b8341001e)) (q (w 0x27c003400b8012 0x1e004800f069e 0x1c1b6801f049d 0x15ec00285770016) (w 0x3c02d85750946 0x3f422640038006 0x1d042d3869701e6 0xa40d283270366))) (q (w 0x15e402880190082 0x24001800f069e 0x1002e 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h3 h20 h28 h30 h33 h56 h58 h60 h62 h64 h74 h84 h93 h106 h107 h120 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u67 := (R (R Z3900 u20 20) u84 84)
  have u97 := (R (R Z3986 u20 20) u84 84)
  have u39 := (R (R Z3988 u20 20) u84 84)
  have u103 := (R (R Z3989 u20 20) u84 84)
  have u43 := (R (R (R Z3991 u20 20) u84 84) u107 107)
  have u59 := (R u60 (R u57 (R u43 Z3002 43) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470953 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1355,(R (R Z2618 u59 59) u179 179),(R u1 Z6 1)⟩,⟨(R u43 Z509 43),Z1597,(R u57 Z2927 57),(R u43 Z509 43)⟩,⟨Z775,(R u101 Z1939 101),Z3385,Z775⟩,⟨(R Z1072 u69 69),(R u106 Z2366 106),(R (R Z3994 u20 20) u84 84),(R Z1072 u69 69)⟩⟩,⟨⟨(R u65 Z71 65),Z1432,(R u120 Z2685 120),(R u65 Z71 65)⟩,⟨(R Z594 u74 74),Z1728,(R u121 Z3040 121),(R Z594 u74 74)⟩,⟨Z800,(R u121 (R u106 Z2096 106) 121),Z3612,Z800⟩,⟨(R u7 Z1146 7),(R (R Z2434 u103 103) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u93 Z1529 93),(R Z2776 u56 56),(R u71 Z320 71)⟩,⟨Z680,Z1831,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z680⟩,⟨Z871,(R u60 (R u43 Z2231 43) 60),Z3745,Z871⟩,⟨(R u120 Z1217 120),Z2486,(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨Z386,(R Z1577 u29 29),(R u120 Z2839 120),Z386⟩,⟨(R u71 Z736 71),(R u101 Z1892 101),Z3263,(R u71 Z736 71)⟩,⟨Z917,(R u101 Z2311 101),Z3942,Z917⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z2562 u58 58) u178 178),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2643,(R u65 Z31 65)⟩,⟨Z525,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2936 121),Z525⟩,⟨Z779,Z2022,Z3412,Z779⟩,⟨Z1107,Z2382,Z4073,Z1107⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z1446 u84 84) u124 124),(R u37 Z2706 37),(R (R Z164 u3 3) u20 20)⟩,⟨Z599,(R u106 Z1752 106),(R u62 (R u57 Z3110 57) 62),Z599⟩,⟨Z804,(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3635,Z804⟩,⟨(R u71 Z1163 71),(R (R Z2460 u64 64) u176 176),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z334,Z1537,(R u120 Z2791 120),Z334⟩,⟨(R Z699 u74 74),(R Z1843 u164 164),Z3226,(R Z699 u74 74)⟩,⟨Z883,(R u60 Z2242 60),Z3810,Z883⟩,⟨(R u120 Z1228 120),(R u57 Z2499 57),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R Z436 u74 74),(R u93 Z1582 93),(R u120 Z2892 120),(R Z436 u74 74)⟩,⟨(R u71 Z745 71),(R u37 Z1906 37),(R u120 Z3310 120),(R u71 Z745 71)⟩,⟨Z958,(R u101 Z2322 101),Z3953,Z958⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2577,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1388,Z2647,(R u1 Z38 1)⟩,⟨Z546,Z1649,(R u121 Z2940 121),Z546⟩,⟨Z790,(R u120 Z2051 120),Z3500,Z790⟩,⟨Z1123,(R u43 Z2394 43),Z1123,Z1123⟩⟩,⟨⟨Z285,(R u93 Z1493 93),(R u101 Z2745 101),Z285⟩,⟨(R u93 Z631 93),(R u106 Z1758 106),(R u121 Z3142 121),(R u93 Z631 93)⟩,⟨(R u1 Z821 1),(R u43 Z2188 43),Z3663,(R u1 Z821 1)⟩,⟨(R u71 Z1172 71),Z2470,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1553,Z2806,(R u7 Z342 7)⟩,⟨(R Z703 u74 74),Z1865,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z703 u74 74)⟩,⟨Z897,(R u106 Z2264 106),Z3823,Z897⟩,⟨(R u121 Z1265 121),(R u121 Z2523 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z451,Z1586,(R u120 Z2908 120),Z451⟩,⟨Z758,(R u37 Z1911 37),Z3322,Z758⟩,⟨Z1050,Z2333,Z3965,Z1050⟩,⟨Z1325,(R Z2592 u122 122),Z1325,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1393,(R u60 Z2661 60),(R u65 Z64 65)⟩,⟨(R (R Z570 u28 28) u140 140),Z1656,(R u121 Z2944 121),(R (R Z570 u28 28) u140 140)⟩,⟨Z796,(R u120 Z2057 120),Z3550,Z796⟩,⟨Z1129,Z2418,Z1129,Z1129⟩⟩,⟨⟨Z293,(R u93 Z1497 93),(R u62 Z2762 62),Z293⟩,⟨(R Z647 u69 69),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u121 (R u93 Z3150 93) 121),(R Z647 u69 69)⟩,⟨(R u65 Z849 65),(R (R (R u43 Z2195 43) u59 59) u171 171),Z3670,(R u65 Z849 65)⟩,⟨Z1196,Z2480,Z1196,Z1196⟩⟩,⟨⟨(R u71 Z365 71),Z1562,(R (R Z2830 u39 39) u56 56),(R u71 Z365 71)⟩,⟨(R u7 Z722 7),(R u37 Z1875 37),Z3259,(R u7 Z722 7)⟩,⟨Z909,(R u37 Z2278 37),Z3866,Z909⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z2537 u97 97),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩⟩,⟨⟨(R Z462 u42 42),(R u93 Z1591 93),(R u57 Z2923 57),(R Z462 u42 42)⟩,⟨Z770,(R u101 Z1934 101),Z3353,Z770⟩,⟨(R u93 Z1058 93),(R u62 Z2349 62),(R (R Z3984 u20 20) u84 84),(R u93 Z1058 93)⟩,⟨(R (R Z1339 u74 74) u122 122),Z2606,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1358,(R (R Z2620 u59 59) u179 179),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u43 Z512 43),Z1598,(R u57 Z2928 57),(R u43 Z512 43)⟩,⟨Z776,(R u101 Z1940 101),Z3386,Z776⟩,⟨Z1076,(R u106 Z2368 106),(R (R Z3998 u20 20) u84 84),Z1076⟩⟩,⟨⟨Z141,(R (R Z1442 u84 84) u124 124),(R (R Z2697 u84 84) u124 124),Z141⟩,⟨(R Z595 u74 74),(R (R Z1734 u33 33) u42 42),(R (R Z3050 u107 107) u124 124),(R Z595 u74 74)⟩,⟨Z801,(R u121 (R u106 Z2100 106) 121),Z3613,Z801⟩,⟨(R u7 Z1148 7),Z2435,(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z321 71),(R u93 Z1531 93),(R u120 Z2780 120),(R u71 Z321 71)⟩,⟨Z681,(R Z1839 u164 164),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z681⟩,⟨Z873,(R u43 Z2232 43),Z3746,Z873⟩,⟨Z1222,Z2487,Z1222,Z1222⟩⟩,⟨⟨(R u1 Z389 1),(R Z1579 u29 29),(R u120 Z2841 120),(R u1 Z389 1)⟩,⟨(R u71 Z739 71),(R u101 Z1901 101),(R u120 Z3298 120),(R u71 Z739 71)⟩,⟨Z935,(R u101 Z2316 101),Z3943,Z935⟩,⟨Z1288,(R (R Z2563 u58 58) u178 178),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2644,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z531,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2937 121),Z531⟩,⟨Z780,Z2026,Z3420,Z780⟩,⟨Z1108,(R u43 Z2383 43),Z4147,Z1108⟩⟩,⟨⟨Z185,(R u93 Z1487 93),(R u37 Z2712 37),Z185⟩,⟨Z626,(R u106 Z1753 106),(R u62 (R u57 Z3111 57) 62),Z626⟩,⟨Z809,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3645,Z809⟩,⟨(R u71 Z1167 71),(R (R Z2461 u64 64) u176 176),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1538,(R u120 Z2792 120),(R u7 Z339 7)⟩,⟨(R Z700 u74 74),(R Z1844 u164 164),Z3231,(R Z700 u74 74)⟩,⟨Z884,(R u60 Z2243 60),Z3813,Z884⟩,⟨(R u57 Z1239 57),(R u57 Z2503 57),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z441,(R u93 Z1583 93),(R u120 Z2895 120),Z441⟩,⟨(R u71 Z746 71),(R u37 Z1907 37),Z3317,(R u71 Z746 71)⟩,⟨Z961,Z2325,Z3954,Z961⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2588 u122 122),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1389,(R u60 Z2649 60),(R u1 Z43 1)⟩,⟨Z547,Z1653,(R u121 Z2941 121),Z547⟩,⟨Z791,(R u120 Z2053 120),Z3505,Z791⟩,⟨Z1124,(R u43 Z2401 43),Z1124,Z1124⟩⟩,⟨⟨Z287,(R u93 Z1494 93),Z2748,Z287⟩,⟨Z632,(R Z1761 u97 97),(R u121 Z3143 121),Z632⟩,⟨(R u65 Z840 65),(R (R (R u43 Z2191 43) u59 59) u171 171),Z3665,(R u65 Z840 65)⟩,⟨(R u71 Z1175 71),Z2475,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1558,Z2817,(R u7 Z343 7)⟩,⟨(R Z704 u74 74),Z1867,(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z704 u74 74)⟩,⟨Z899,Z2267,Z3824,Z899⟩,⟨(R u121 (R u93 Z1268 93) 121),(R u121 Z2525 121),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩⟩,⟨⟨Z452,Z1588,(R u120 Z2909 120),Z452⟩,⟨Z761,(R u37 Z1913 37),Z3324,Z761⟩,⟨(R u93 Z1051 93),(R u62 Z2339 62),(R (R Z3980 u20 20) u84 84),(R u93 Z1051 93)⟩,⟨(R Z1336 u122 122),(R Z2593 u122 122),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1421,(R u120 Z2674 120),(R u65 Z65 65)⟩,⟨(R (R Z571 u28 28) u140 140),Z1657,(R (R u121 Z2945 121) u122 122),(R (R Z571 u28 28) u140 140)⟩,⟨Z797,Z2064,Z3551,Z797⟩,⟨(R u7 Z1135 7),Z2424,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R Z295 u69 69),(R u93 Z1498 93),(R u62 Z2770 62),(R Z295 u69 69)⟩,⟨Z652,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R u62 Z3166 62),Z652⟩,⟨Z859,Z2223,Z3689,Z859⟩,⟨(R (R Z1205 u20 20) u56 56),Z2483,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z367 71),Z1563,(R u120 Z2833 120),(R u71 Z367 71)⟩,⟨(R u7 Z723 7),(R u37 Z1885 37),Z3260,(R u7 Z723 7)⟩,⟨Z910,(R u37 Z2281 37),Z3868,Z910⟩,⟨(R u121 Z1276 121),Z2541,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨Z493,(R u93 Z1592 93),(R u57 Z2924 57),Z493⟩,⟨Z771,(R u101 Z1936 101),Z3359,Z771⟩,⟨(R u93 Z1060 93),(R Z2351 u42 42),(R (R Z3987 u20 20) u84 84),(R u93 Z1060 93)⟩,⟨(R (R Z1340 u74 74) u122 122),Z2613,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2641,(R u65 Z21 65)⟩,⟨Z520,Z1604,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z520⟩,⟨Z777,Z1957,Z3388,Z777⟩,⟨Z1089,Z2370,Z4017,Z1089⟩⟩,⟨⟨Z159,(R (R Z1444 u84 84) u124 124),Z2700,Z159⟩,⟨(R Z596 u74 74),(R (R Z1737 u33 33) u42 42),Z3105,(R Z596 u74 74)⟩,⟨Z802,(R (R u106 Z2164 106) u122 122),Z3632,Z802⟩,⟨(R u7 Z1149 7),(R (R Z2456 u64 64) u176 176),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z330 71),(R u93 Z1532 93),(R u120 Z2783 120),(R u71 Z330 71)⟩,⟨Z682,(R Z1840 u164 164),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z682⟩,⟨Z881,(R u60 (R u43 Z2233 43) 60),Z3753,Z881⟩,⟨(R u120 Z1223 120),Z2488,(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨(R u1 Z396 1),(R u93 Z1580 93),(R u120 Z2886 120),(R u1 Z396 1)⟩,⟨(R u71 Z740 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z3299 120),(R u71 Z740 71)⟩,⟨(R (R Z938 u3 3) u20 20),(R u101 Z2317 101),Z3945,(R (R Z938 u3 3) u20 20)⟩,⟨Z1296,(R (R Z2565 u58 58) u178 178),Z1296,Z1296⟩⟩⟩,⟨⟨⟨Z35,Z1373,Z2645,Z35⟩,⟨(R (R Z541 u67 67) u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2938 121),(R (R Z541 u67 67) u107 107)⟩,⟨Z787,Z2029,Z3469,Z787⟩,⟨Z1109,(R u43 Z2388 43),Z4157,Z1109⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R u93 Z1489 93),(R u101 Z2738 101),(R (R Z188 u67 67) u84 84)⟩,⟨(R u93 Z628 93),(R u106 Z1755 106),(R u57 Z3116 57),(R u93 Z628 93)⟩,⟨Z811,(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3651,Z811⟩,⟨(R u71 Z1169 71),Z2463,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1540,(R u120 Z2795 120),(R u7 Z340 7)⟩,⟨(R Z701 u74 74),Z1846,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z701 u74 74)⟩,⟨(R Z887 u20 20),(R u106 Z2260 106),Z3820,(R Z887 u20 20)⟩,⟨(R u57 Z1244 57),(R u121 Z2516 121),(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩,⟨⟨Z443,Z1584,(R u120 Z2904 120),Z443⟩,⟨(R u71 Z749 71),(R u37 Z1908 37),Z3319,(R u71 Z749 71)⟩,⟨(R (R Z964 u67 67) u84 84),Z2329,(R (R Z3960 u20 20) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2589 u122 122),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1390,Z2650,(R u1 Z44 1)⟩,⟨Z548,Z1654,(R u121 Z2942 121),Z548⟩,⟨Z794,(R u120 Z2054 120),Z3545,Z794⟩,⟨Z1126,(R Z2406 u39 39),Z1126,Z1126⟩⟩,⟨⟨Z288,(R u93 Z1495 93),Z2753,Z288⟩,⟨(R u93 Z635 93),Z1765,(R u121 (R u93 Z3144 93) 121),(R u93 Z635 93)⟩,⟨(R u65 Z843 65),(R (R (R u43 Z2193 43) u59 59) u171 171),Z3666,(R u65 Z843 65)⟩,⟨Z1182,Z2478,Z1182,Z1182⟩⟩,⟨⟨(R u7 Z344 7),Z1559,Z2824,(R u7 Z344 7)⟩,⟨(R u7 Z710 7),Z1868,Z3257,(R u7 Z710 7)⟩,⟨Z907,(R (R Z2274 u107 107) u124 124),Z3825,Z907⟩,⟨(R u121 Z1270 121),(R u121 Z2529 121),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨Z454,Z1589,(R u120 Z2910 120),Z454⟩,⟨Z764,(R u37 Z1915 37),Z3328,Z764⟩,⟨(R u93 Z1054 93),(R u62 Z2343 62),(R (R Z3981 u20 20) u84 84),(R u93 Z1054 93)⟩,⟨(R (R Z1337 u74 74) u122 122),Z2594,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1423,Z2676,(R u65 Z67 65)⟩,⟨(R (R Z572 u28 28) u140 140),Z1658,(R u121 Z3036 121),(R (R Z572 u28 28) u140 140)⟩,⟨Z798,(R u57 (R u43 Z2076 43) 57),Z3609,Z798⟩,⟨(R u7 Z1137 7),(R (R Z2429 u103 103) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z304 7),(R u93 Z1527 93),(R u62 Z2771 62),(R u7 Z304 7)⟩,⟨Z665,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z665⟩,⟨Z864,(R u60 (R u43 Z2229 43) 60),Z3690,Z864⟩,⟨Z1210,Z2484,Z1210,Z1210⟩⟩,⟨⟨(R u71 Z368 71),Z1571,(R u120 Z2834 120),(R u71 Z368 71)⟩,⟨(R u7 Z725 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3261,(R u7 Z725 7)⟩,⟨(R Z911 u84 84),(R u101 Z2304 101),Z3939,(R Z911 u84 84)⟩,⟨(R u121 Z1277 121),Z2548,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u43 Z497 43),(R u93 Z1594 93),(R u57 Z2925 57),(R u43 Z497 43)⟩,⟨Z772,(R u101 Z1937 101),Z3382,Z772⟩,⟨(R u93 Z1064 93),(R u106 Z2356 106),(R (R Z3992 u20 20) u84 84),(R u93 Z1064 93)⟩,⟨Z1341,(R (R Z2615 u59 59) u179 179),Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2642,(R u65 Z22 65)⟩,⟨Z522,Z1606,(R u121 Z2935 121),Z522⟩,⟨Z778,Z2011,Z3390,Z778⟩,⟨Z1103,(R u106 Z2373 106),Z4038,Z1103⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z1445 u84 84) u124 124),(R u37 Z2703 37),(R (R Z162 u3 3) u20 20)⟩,⟨(R Z598 u74 74),(R u106 Z1749 106),(R u62 (R u57 Z3106 57) 62),(R Z598 u74 74)⟩,⟨Z803,(R (R u106 (R Z2166 u74 74) 106) u122 122),Z3633,Z803⟩,⟨(R u71 Z1161 71),(R (R Z2458 u64 64) u176 176),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u93 Z1534 93),Z2786,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z694,(R Z1842 u164 164),Z3211,Z694⟩,⟨Z882,(R u60 Z2240 60),Z3756,Z882⟩,⟨(R u120 Z1224 120),(R u57 Z2490 57),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨(R u65 Z424 65),(R u93 Z1581 93),(R u120 Z2889 120),(R u65 Z424 65)⟩,⟨(R u71 Z742 71),Z1905,Z3300,(R u71 Z742 71)⟩,⟨(R (R Z940 u3 3) u20 20),(R u101 Z2320 101),Z3948,(R (R Z940 u3 3) u20 20)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z2567 u58 58) u178 178),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1375,Z2646,(R u1 Z37 1)⟩,⟨(R (R Z545 u67 67) u107 107),Z1638,(R u121 Z2939 121),(R (R Z545 u67 67) u107 107)⟩,⟨Z788,(R (R Z2034 u39 39) u56 56),Z3488,Z788⟩,⟨Z1121,(R u43 Z2389 43),Z1121,Z1121⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u93 Z1490 93),(R u101 Z2742 101),(R (R Z190 u67 67) u84 84)⟩,⟨Z629,(R u106 Z1756 106),(R u57 Z3117 57),Z629⟩,⟨(R u1 Z814 1),(R u43 Z2185 43),Z3661,(R u1 Z814 1)⟩,⟨(R u71 Z1171 71),Z2468,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1543,Z2798,(R u7 Z341 7)⟩,⟨Z702,Z1858,(R (R (R Z3233 u59 59) u64 64) u191 191),Z702⟩,⟨Z895,(R u106 Z2262 106),Z3821,Z895⟩,⟨(R u57 Z1245 57),(R u121 Z2519 121),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z446,Z1585,(R u120 Z2907 120),Z446⟩,⟨Z754,(R u37 Z1910 37),Z3321,Z754⟩,⟨(R (R Z966 u67 67) u84 84),(R u62 Z2332 62),Z3961,(R (R Z966 u67 67) u84 84)⟩,⟨Z1316,(R Z2591 u122 122),Z1316,Z1316⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1392,(R u60 Z2655 60),(R u1 Z45 1)⟩,⟨(R (R Z569 u28 28) u140 140),Z1655,(R u121 Z2943 121),(R (R Z569 u28 28) u140 140)⟩,⟨Z795,(R u120 Z2056 120),Z3547,Z795⟩,⟨Z1128,Z2411,Z1128,Z1128⟩⟩,⟨⟨Z290,(R u93 Z1496 93),(R u62 Z2758 62),Z290⟩,⟨(R u93 Z637 93),(R u43 Z1773 43),(R u121 (R u93 Z3149 93) 121),(R u93 Z637 93)⟩,⟨(R u65 Z847 65),(R (R (R u43 Z2194 43) u59 59) u171 171),Z3668,(R u65 Z847 65)⟩,⟨Z1184,Z2479,Z1184,Z1184⟩⟩,⟨⟨(R u71 Z362 71),Z1560,(R (R Z2829 u39 39) u56 56),(R u71 Z362 71)⟩,⟨(R u7 Z713 7),Z1870,Z3258,(R u7 Z713 7)⟩,⟨Z908,Z2276,Z3854,Z908⟩,⟨(R u121 Z1271 121),(R u121 Z2532 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z457,(R u93 Z1590 93),(R u120 Z2911 120),Z457⟩,⟨Z768,(R u101 Z1933 101),Z3351,Z768⟩,⟨Z1056,(R u62 Z2345 62),(R (R Z3982 u20 20) u84 84),Z1056⟩,⟨(R (R Z1338 u74 74) u122 122),Z2600,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1426,(R u120 Z2679 120),(R u65 Z68 65)⟩,⟨Z591,Z1712,(R u121 Z3038 121),Z591⟩,⟨Z799,(R u57 (R u43 Z2080 43) 57),Z3610,Z799⟩,⟨(R u7 Z1139 7),(R (R Z2430 u103 103) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u93 Z1528 93),(R u62 Z2773 62),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R Z676 u30 30) u142 142),Z1818,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),(R (R Z676 u30 30) u142 142)⟩,⟨Z869,(R u43 Z2230 43),Z3742,Z869⟩,⟨(R u120 Z1212 120),Z2485,(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨(R u71 Z369 71),Z1572,(R u120 Z2837 120),(R u71 Z369 71)⟩,⟨(R u71 Z733 71),(R u101 Z1891 101),Z3262,(R u71 Z733 71)⟩,⟨(R Z913 u84 84),(R u101 Z2310 101),(R (R Z3940 u20 20) u84 84),(R Z913 u84 84)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z2554,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩⟩,⟨⟨(R u43 Z503 43),(R u93 Z1595 93),(R u57 Z2926 57),(R u43 Z503 43)⟩,⟨Z774,(R u101 Z1938 101),Z3384,Z774⟩,⟨(R u93 Z1067 93),(R u106 Z2362 106),(R (R Z3993 u20 20) u84 84),(R u93 Z1067 93)⟩,⟨Z1353,(R (R Z2616 u59 59) u179 179),Z1353,Z1353⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
